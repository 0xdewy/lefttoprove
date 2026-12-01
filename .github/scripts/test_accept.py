import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest


accept = runpy.run_path(str(Path(__file__).with_name("accept.py")))
Rejected = accept["Rejected"]
REPO = Path(__file__).resolve().parents[2]
ALLOWLIST = [
    "Stdlib.Reals.ClassicalDedekindReals.*",
    "Stdlib.Logic.Classical_Prop.classic",
    "Wasm.simd_execute.SIMD_ops.*_str",
]


class OutputTests(unittest.TestCase):
    def test_markers_and_blocks(self):
        report = accept["parse_output"](
            "@@ stage build\n@@ wasm-tools wasm-tools 1.252.0 (x)\n@@ sha256 cat_bytes abc\n"
            "@@ milestone cat.copy\n"
            "@@ assumptions-begin\nAxioms:\nclassic : forall P, P\n@@ assumptions-end\n"
            "@@ context-begin\n* Axioms:\n    Stdlib.Logic.Classical_Prop.classic\n@@ context-end\n"
            "@@ milestone cat.files\n@@ open cat.files\n"
            "@@ stage done\n"
        )
        self.assertEqual(report["stage"], "done")
        self.assertEqual(report["sha256"], [("cat_bytes", "abc")])
        self.assertEqual(list(report["milestones"]), ["cat.copy", "cat.files"])
        copy, files = report["milestones"]["cat.copy"], report["milestones"]["cat.files"]
        self.assertEqual(copy["assumptions"], ["Axioms:", "classic : forall P, P"])
        self.assertFalse(copy["open"])
        self.assertTrue(files["open"])
        self.assertIsNone(files["assumptions"])

    def test_printed_assumptions_reads_names_and_skips_types(self):
        names = accept["printed_assumptions"]([
            "Axioms:",
            "ClassicalDedekindReals.sig_forall_dec :",
            "  forall P : nat -> Prop,",
            "Classical_Prop.classic : forall P : Prop, P \\/ ~ P",
        ])
        self.assertEqual(names, ["ClassicalDedekindReals.sig_forall_dec", "Classical_Prop.classic"])
        self.assertEqual(accept["printed_assumptions"](["Closed under the global context"]), [])

    def test_printed_assumptions_rejects_other_sections(self):
        for header in ("Section Variables:", "Constants/Inductives relying on type-in-type:"):
            with self.subTest(header=header), self.assertRaises(Rejected):
                accept["printed_assumptions"]([header, "x : nat"])

    def test_checker_context_must_be_safe(self):
        safe = [
            "", "CONTEXT SUMMARY", "===============",
            "* Theory: Set is predicative", "  ",
            "* Axioms:", "    Stdlib.Logic.Classical_Prop.classic",
            "* Constants/Inductives relying on type-in-type: <none>",
        ]
        self.assertEqual(accept["checked_axioms"](safe), ["Stdlib.Logic.Classical_Prop.classic"])
        for unsafe in (
            ["* Constants/Inductives relying on type-in-type:", "    RootIO.Root.bad"],
            ["* Theory: Set is impredicative"],
            ["* Inductives whose positivity is assumed:", "    RootIO.Root.Bad"],
        ):
            with self.subTest(unsafe=unsafe), self.assertRaises(Rejected):
                accept["checked_axioms"](unsafe)

    def test_assumptions_resolve_to_allowlisted_full_names(self):
        checked = ["Stdlib.Logic.Classical_Prop.classic", "Wasm.simd_execute.SIMD_ops.app_vunop_str"]
        self.assertEqual(
            accept["check_assumptions"](["Classical_Prop.classic", "SIMD_ops.app_vunop_str"], checked, ALLOWLIST),
            sorted(checked),
        )

    def test_local_axiom_cannot_hide_behind_an_allowlisted_short_name(self):
        checked = ["Stdlib.Logic.Classical_Prop.classic", "RootIO.Cheat.Classical_Prop.classic"]
        with self.assertRaisesRegex(Rejected, "RootIO.Cheat"):
            accept["check_assumptions"](["Classical_Prop.classic"], checked, ALLOWLIST)

    def test_unknown_or_unresolved_axioms_are_rejected(self):
        with self.assertRaisesRegex(Rejected, "not in"):
            accept["check_assumptions"](["cheat"], ["RootIO.Root.cheat"], ALLOWLIST)
        with self.assertRaisesRegex(Rejected, "resolve"):
            accept["check_assumptions"](["cheat"], [], ALLOWLIST)


class BundleTests(unittest.TestCase):
    def setUp(self):
        self.wasm = b"\x00asm\x01\x00\x00\x00"
        self.digest = hashlib.sha256(self.wasm).hexdigest()
        self.target = {
            "proof": "Sample",
            "statement": "Specs.SampleContract.accepted",
            "contracts": [{"module": "SampleContract", "path": "targets/sample/Contract.v"}],
            "artifacts": [{"name": "bytes", "wat": "targets/sample/sample.wat"}],
            "milestones": [{"id": "sample.all", "statement": "all", "theorem": "all_accepted",
                            "requires": []}],
        }
        self.report = accept["parse_output"](
            f"@@ wasm-tools wasm-tools 1.252.0\n@@ sha256 bytes {self.digest}\n"
            f"@@ wasm bytes {self.wasm.hex()}\n@@ stage done\n"
        )
        self.report["axioms"] = []
        self.report.update(proved=["sample.all"], open=[], all_milestones_proved=True,
                           milestones={"sample.all": {"open": False, "axioms": []}})

    def test_bundle_contains_the_checked_bytes_for_a_registered_target(self):
        self.report["checked_wasm"] = accept["bundle_target"](self.target, self.report)
        config = {"namespace": "RootIO", "targets": {"sample": self.target}}
        with tempfile.TemporaryDirectory() as directory:
            bundle = Path(directory) / "bundle"
            accept["write_bundle"](bundle, "revision", "image", config, {"sample": self.report})
            manifest = json.loads((bundle / "manifest.json").read_text())
            self.assertEqual(manifest["revision"], "revision")
            self.assertEqual(manifest["checker_image_id"], "image")
            entry = manifest["targets"]["sample"]
            self.assertTrue(entry["accepted"])
            self.assertEqual(entry["milestones"][0]["theorem"], "RootIO.Sample.all_accepted")
            self.assertEqual(entry["milestones"][0]["status"], "proved")
            artifact = entry["artifacts"][0]
            self.assertEqual(artifact["sha256"], self.digest)
            self.assertEqual((bundle / artifact["file"]).read_bytes(), self.wasm)

    def test_bundle_rejects_missing_duplicate_or_changed_bytes(self):
        for wasm in ([], self.report["wasm"] * 2, [("bytes", "ff")], [("bytes", "invalid")]):
            with self.subTest(wasm=wasm), self.assertRaises(Rejected):
                accept["bundle_target"](self.target, {**self.report, "wasm": wasm})


def milestone(target, statement):
    return {"id": f"{target}.{statement}", "statement": statement,
            "theorem": f"{statement}_accepted", "requires": []}


class GenerationTests(unittest.TestCase):
    # The targets' build settings come from targets.json, but their
    # milestones are fixed here. Contributors add and retire milestones
    # through scope pull requests, which can't change these tests, so the
    # tests mustn't depend on the current milestones.json files. Recheck
    # proofs checks every real target against its own files.
    def setUp(self):
        self.config = accept["load_config"](REPO)
        self.cat = self.config["targets"]["cat"]
        self.cat["milestones"] = [milestone("cat", "copy")]
        self.root = self.config["targets"]["root"]
        self.root["milestones"] = [milestone("root", "io"), milestone("root", "exit")]

    def test_accept_requires_the_exact_type(self):
        text = accept["accept_file"](self.config, self.cat, self.cat["milestones"][0])
        self.assertIn("let found := type of RootIO.Cat.copy_accepted in", text)
        self.assertIn(
            "constr_eq found (Specs.CatContract.copy "
            "RootIO.ArtifactBytes.root_bytes RootIO.ArtifactBytes.cat_bytes)", text)
        self.assertIn("Print Assumptions accepted_proof.", text)

    def test_proofs_cannot_mention_a_headline(self):
        found = lambda text: bool(accept["HEADLINE"].search(accept["rocq_code"](text)))
        for text in ("Theorem x : CatContract.accepted a b.", "apply accepted.",
                     "exact RootContract.accepted.", 'Definition q := "a""b" ++ accepted.'):
            with self.subTest(text=text):
                self.assertTrue(found(text))
        for text in ("Theorem copy_accepted : CatContract.copy a b.", "Lemma accepted_ok : True.",
                     "(* accepted (* nested accepted *) *) Definition y := 1.",
                     'Definition s := "accepted".', '(* "*)" accepted *) Definition z := 1.'):
            with self.subTest(text=text):
                self.assertFalse(found(text))

    def test_current_proofs_mention_no_headline(self):
        for path in sorted((REPO / "targets").glob("*/*.v")):
            if path.name != "Contract.v":
                with self.subTest(path=path):
                    self.assertIsNone(accept["HEADLINE"].search(accept["rocq_code"](path.read_text())))

    def test_a_milestone_cannot_use_the_headline_as_its_statement(self):
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory) / "targets" / "sample"
            folder.mkdir(parents=True)
            entry = {"id": "sample.all", "statement": "accepted", "theorem": "all_accepted"}
            (folder / "milestones.json").write_text(json.dumps({"milestones": [entry]}))
            with self.assertRaisesRegex(Rejected, "its own statement"):
                accept["load_milestones"](Path(directory), "sample")
            entry["statement"] = "all"
            (folder / "milestones.json").write_text(json.dumps({"milestones": [entry]}))
            self.assertEqual(accept["load_milestones"](Path(directory), "sample")[0]["statement"], "all")

    def test_root_milestone_names_its_own_statement_and_theorem(self):
        text = accept["accept_file"](self.config, self.root, self.root["milestones"][0])
        self.assertIn("type of RootIO.Root.io_accepted", text)
        self.assertIn("constr_eq found (Specs.RootContract.io RootIO.ArtifactBytes.root_bytes)", text)

    def test_headline_must_be_the_conjunction_in_order(self):
        target = {
            "statement": "Specs.RootContract.accepted",
            "contracts": [{"module": "RootContract", "path": "targets/root/Contract.v"}],
            "artifacts": [{"name": "root_bytes", "wat": "targets/root/root.wat"}],
            "milestones": [{"statement": "io"}, {"statement": "exit"}],
        }
        text = accept["headline_file"](target)
        self.assertIn("forall (b0 : list Byte.byte), Specs.RootContract.accepted b0 <-> "
                      "(Specs.RootContract.io b0 /\\ Specs.RootContract.exit b0)", text)
        self.assertIn("fun b0 => iff_refl _", text)
        self.assertIn("forall (b0 : list Byte.byte) (b1 : list Byte.byte), "
                      "Specs.CatContract.accepted b0 b1 <-> (Specs.CatContract.copy b0 b1)",
                      accept["headline_file"](self.cat))
        two = {**self.cat, "milestones": [milestone("cat", "copy"), milestone("cat", "files")]}
        self.assertIn("Specs.CatContract.accepted b0 b1 <-> "
                      "(Specs.CatContract.copy b0 b1 /\\ Specs.CatContract.files b0 b1)",
                      accept["headline_file"](two))

    def test_probe_output_is_discarded(self):
        script = accept["driver"](self.config, self.root)
        self.assertIn('rocq compile -q "$@" trusted/Has0.v >/dev/null 2>&1', script)
        self.assertIn("printf '@@ milestone %s\\n' root.io", script)
        self.assertIn("printf '@@ open %s\\n' root.io", script)

    def test_submission_output_goes_to_stderr(self):
        script = accept["driver"](self.config, self.cat)
        for line in script.splitlines():
            if "rocq compile" in line and "trusted/Accept" not in line and "trusted/Has" not in line:
                self.assertTrue(line.rstrip().endswith(">&2"), line)

    def test_sources_skip_contract_and_artifact_bytes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            folder = root / "targets" / "root"
            folder.mkdir(parents=True)
            for name in ("Contract.v", "ArtifactBytes.v", "Root.v", "Steps.v", "notes.md"):
                (folder / name).write_text("")
            target = {"sources": ["targets/root"]}
            self.assertEqual(sorted(accept["proof_sources"](root, target)), ["Root.v", "Steps.v"])
            (folder / "Link.v").symlink_to(folder / "Root.v")
            with self.assertRaisesRegex(Rejected, "regular file"):
                accept["proof_sources"](root, target)

    def test_duplicate_file_names_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for folder in ("a", "b"):
                (root / folder).mkdir()
                (root / folder / "Root.v").write_text("")
            with self.assertRaisesRegex(Rejected, "another source folder"):
                accept["proof_sources"](root, {"sources": ["a", "b"]})


ROOT_HEADER = """From Stdlib Require Import List.
From RootIO Require Import ArtifactBytes.
From Specs Require Import RootContract.
"""

CHEATS = {
    "weaker type": {
        "targets/root/Root.v": ROOT_HEADER + """From Wasm Require Import binary_format_parser.
Theorem io_accepted : exists m, run_parse_module root_bytes = Some m.
Proof. eexists. vm_compute. reflexivity. Qed.
""",
    },
    "axiom in a separate file": {
        "targets/root/Cheat.v": ROOT_HEADER + "Axiom cheat : RootContract.io root_bytes.\n",
        "targets/root/Root.v": ROOT_HEADER + """From RootIO Require Import Cheat.
Theorem io_accepted : RootContract.io root_bytes.
Proof. exact cheat. Qed.
""",
    },
    "axiom named like an allowlisted one": {
        "targets/root/Cheat.v": ROOT_HEADER + """Module Classical_Prop.
Axiom classic : RootContract.io root_bytes.
End Classical_Prop.
""",
        "targets/root/Root.v": ROOT_HEADER + """From RootIO Require Import Cheat.
Theorem io_accepted : RootContract.io root_bytes.
Proof. exact Classical_Prop.classic. Qed.
""",
    },
    "milestone theorem missing": {
        "targets/root/Root.v": ROOT_HEADER + "Definition unrelated := 0.\n",
    },
    "admitted proof": {
        "targets/root/Root.v": ROOT_HEADER + """Theorem io_accepted : RootContract.io root_bytes.
Proof. Admitted.
""",
    },
    "weakened Contract.v in the submission": {
        "targets/root/Contract.v": """From Stdlib Require Import List Strings.Byte.
Definition io (root_bytes : list Byte.byte) : Prop := True.
Definition accepted (root_bytes : list Byte.byte) : Prop := io root_bytes.
""",
        "targets/root/Root.v": ROOT_HEADER + """Theorem io_accepted : RootContract.io root_bytes.
Proof. exact I. Qed.
""",
    },
}


FAKE_WASM_TOOLS = """#!/bin/sh
case "$1" in
    --version) echo "wasm-tools 1.252.0 (fake)" ;;
    parse) cp "$2" "$4" ;;
esac
"""

# Stands in for Rocq. `rocq dep` lists the proof files it's given. A Has<n>.v
# probe compiles when the theorem it checks is in FAKE_THEOREMS. An
# Accept<n>.v fails for a theorem in FAKE_WRONG and otherwise prints one
# allowlisted axiom, as Print Assumptions would.
FAKE_ROCQ = r"""#!/bin/sh
command=$1; shift
for last; do :; done
if [ "$command" = dep ]; then
    for arg; do case "$arg" in proof/*.v) printf '%s ' "$arg" ;; esac; done
    echo; exit 0
fi
case "$last" in
    trusted/Has*.v)
        theorem=$(sed -n 's/^Check .*\.\([A-Za-z_0-9]*\)\.$/\1/p' "$last")
        case ",$FAKE_THEOREMS," in *",$theorem,"*) exit 0 ;; *) echo "not found" >&2; exit 1 ;; esac ;;
    trusted/Accept*.v)
        theorem=$(sed -n 's/^Definition accepted_proof : .* := .*\.\([A-Za-z_0-9]*\)\.$/\1/p' "$last")
        case ",$FAKE_WRONG," in *",$theorem,"*) echo "type mismatch" >&2; exit 1 ;; esac
        printf '%s\n' 'Axioms:' 'Classical_Prop.classic : forall P : Prop, P \\/ ~ P' ;;
esac
"""

FAKE_ROCQCHK = """#!/bin/sh
printf '%s\\n' 'CONTEXT SUMMARY' '===============' '' '* Theory: Set is predicative' '' \\
    '* Axioms:' '    Stdlib.Logic.Classical_Prop.classic'
"""


class FakeToolchainTests(unittest.TestCase):
    """Run the generated driver with stand-ins for Rocq and wasm-tools, to
    check the milestone markers end to end without the checker image."""

    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        root = Path(self.directory.name)
        self.tree = root / "tree"
        folder = self.tree / "targets" / "sample"
        folder.mkdir(parents=True)
        (self.tree / ".github").mkdir()
        (self.tree / ".github" / "targets.json").write_text(json.dumps({
            "wasm_tools": "1.252.0", "namespace": "RootIO",
            "targets": {"sample": {
                "contracts": [{"module": "SampleContract", "path": "targets/sample/Contract.v"}],
                "sources": ["targets/sample"], "proof": "Sample",
                "statement": "Specs.SampleContract.accepted",
                "artifacts": [{"name": "sample_bytes", "wat": "targets/sample/sample.wat"}],
            }},
        }))
        (folder / "milestones.json").write_text(json.dumps({"milestones": [
            {"id": "sample.first", "title": "", "summary": "", "statement": "first",
             "theorem": "first_accepted", "requires": []},
            {"id": "sample.second", "title": "", "summary": "", "statement": "second",
             "theorem": "second_accepted", "requires": ["sample.first"]},
        ]}))
        (folder / "Contract.v").write_text("")
        (folder / "Sample.v").write_text("")
        (folder / "sample.wat").write_text("(module)")
        bin_dir = root / "bin"
        bin_dir.mkdir()
        for name, text in (("wasm-tools", FAKE_WASM_TOOLS), ("rocq", FAKE_ROCQ), ("rocqchk", FAKE_ROCQCHK)):
            (bin_dir / name).write_text(text)
            (bin_dir / name).chmod(0o755)
        self.environment = {"PATH": f"{bin_dir}:{os.environ['PATH']}", "WASMCERT": str(root),
                            "FAKE_THEOREMS": "", "FAKE_WRONG": ""}
        self.saved = {key: os.environ.get(key) for key in self.environment}
        self.config = accept["load_config"](self.tree)

    def tearDown(self):
        for key, value in self.saved.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value
        self.directory.cleanup()

    def check(self, theorems, wrong=""):
        os.environ.update({**self.environment, "FAKE_THEOREMS": theorems, "FAKE_WRONG": wrong})
        return accept["check_target"](self.config, "sample", self.tree, self.tree, None, False, ALLOWLIST)

    def test_every_milestone_proved_accepts_the_target(self):
        report = self.check("first_accepted,second_accepted")
        self.assertEqual(report["proved"], ["sample.first", "sample.second"])
        self.assertEqual(report["open"], [])
        self.assertTrue(report["all_milestones_proved"])
        self.assertEqual(report["axioms"], ["Stdlib.Logic.Classical_Prop.classic"])

    def test_a_milestone_without_its_theorem_is_open(self):
        report = self.check("first_accepted")
        self.assertEqual(report["proved"], ["sample.first"])
        self.assertEqual(report["open"], ["sample.second"])
        self.assertFalse(report["all_milestones_proved"])
        self.assertEqual(self.check("")["open"], ["sample.first", "sample.second"])

    def test_a_defined_theorem_that_does_not_check_is_rejected(self):
        with self.assertRaisesRegex(Rejected, "exactly the contract's type for sample.second"):
            self.check("first_accepted,second_accepted", wrong="second_accepted")

    def test_claimed_and_base_milestones_are_required(self):
        target = self.config["targets"]["sample"]
        required = accept["required_milestones"]
        self.assertEqual(required(target, "sample.second", []), ["sample.second"])
        self.assertEqual(required(target, "sample.second", ["sample.first"]), ["sample.first", "sample.second"])
        self.assertEqual(required(target, "", []), [])
        self.assertEqual(required(target, "", ["sample.first"]), ["sample.first"])
        accept["check_required"]({"proved": ["sample.second"]}, [], claim=True)
        with self.assertRaisesRegex(Rejected, "at least one milestone"):
            accept["check_required"]({"proved": []}, [], claim=True)
        with self.assertRaisesRegex(Rejected, "Land its scope first"):
            required(target, "sample.third", [])
        report = self.check("second_accepted")
        accept["check_required"](report, required(target, "sample.second", []))
        with self.assertRaisesRegex(Rejected, "Not proved: sample.first"):
            accept["check_required"](report, required(target, "sample.second", ["sample.first"]))


class MilestoneCreditTests(unittest.TestCase):
    def test_credit_requires_an_active_proof_and_survives_retirement(self):
        record = {"milestone": "sample.first", "pull": 1, "revision": "a" * 40,
                  "acceptedAt": "2026-12-01", "contributors": [{"handle": "example", "seeds": 50}]}
        validate = accept["validate_milestone_credits"]
        config = {"targets": {"sample": {"milestones": [{"id": "sample.first"}]}}}
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".github").mkdir()
            path = root / ".github" / "milestone-credits.json"
            path.write_text(json.dumps({"credits": [record]}))
            validate(root, config, {"sample": {"proved": ["sample.first"]}})
            with self.assertRaisesRegex(Rejected, "proof does not replay"):
                validate(root, config, {"sample": {"proved": []}})
            validate(root, {"targets": {}}, {})
            path.write_text(json.dumps({"credits": [record, record]}))
            with self.assertRaisesRegex(Rejected, "duplicate milestone"):
                validate(root, config, {"sample": {"proved": ["sample.first"]}})


class MilestoneRegistryTests(unittest.TestCase):
    def registry(self, milestones):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        folder = Path(directory.name) / "targets" / "root"
        folder.mkdir(parents=True)
        (folder / "milestones.json").write_text(json.dumps({"milestones": milestones}))
        return Path(directory.name)

    def test_every_registered_target_lists_its_milestones(self):
        config = accept["load_config"](REPO)
        for name, target in config["targets"].items():
            with self.subTest(target=name):
                self.assertTrue(all(entry["id"].startswith(name + ".") for entry in target["milestones"]))
        # Scope pull requests add milestones and can't edit these tests, so
        # check only the milestone every root proof builds on.
        self.assertEqual(config["targets"]["root"]["milestones"][0]["id"], "root.io")

    def test_bad_milestones_are_rejected(self):
        good = {"id": "root.io", "statement": "io", "theorem": "io_accepted", "requires": []}
        for milestones in (
            [],
            [{**good, "id": "cat.copy"}],
            [{**good, "id": "root.IO"}],
            [{**good, "statement": "io b"}],
            [{**good, "theorem": "Root.io_accepted"}],
            [good, {**good, "id": "root.exit"}],
            [{**good, "requires": "root.args"}],
        ):
            with self.subTest(milestones=milestones), self.assertRaises(Rejected):
                accept["load_milestones"](self.registry(milestones), "root")
        self.assertEqual(accept["load_milestones"](self.registry([good]), "root"), [good])


def toolchain_ready():
    return bool(os.environ.get("WASMCERT")) and all(
        shutil.which(tool) for tool in ("rocq", "rocqchk", "wasm-tools"))


@unittest.skipUnless(toolchain_ready(), "needs WASMCERT, Rocq and wasm-tools")
class ReplayTests(unittest.TestCase):
    """Run the checker on the real proofs and on cheating submissions. The
    base tree is this checkout; each submission is a modified copy."""

    def check(self, target, changes=None):
        config = accept["load_config"](REPO)
        allowlist = accept["load_allowlist"](REPO)
        with tempfile.TemporaryDirectory() as directory:
            submission = Path(directory)
            subprocess.run(f"git -C {REPO} archive HEAD targets | tar -x -C {submission}",
                           shell=True, check=True)
            for path, text in (changes or {}).items():
                (submission / path).write_text(text)
            report = accept["check_target"](config, target, REPO, submission, None, True, allowlist)
            accept["check_required"](report, [entry["id"] for entry in config["targets"][target]["milestones"]])
            return report

    def test_real_proofs_are_accepted(self):
        for target in ("root", "cat"):
            with self.subTest(target=target):
                report = self.check(target)
                self.assertIn("Stdlib.Logic.Classical_Prop.classic", report["axioms"])
                self.assertTrue(all(len(digest) == 64 for _, digest in report["sha256"]))

    def test_cheating_proofs_are_rejected(self):
        for name, changes in CHEATS.items():
            with self.subTest(cheat=name), self.assertRaises(Rejected) as caught:
                self.check("root", changes)
            print(f"\n{name}: {caught.exception.args[0]}")


if __name__ == "__main__":
    unittest.main()
