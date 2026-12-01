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
            "@@ assumptions-begin\nAxioms:\nclassic : forall P, P\n@@ assumptions-end\n"
            "@@ context-begin\n* Axioms:\n    Stdlib.Logic.Classical_Prop.classic\n@@ context-end\n"
            "@@ stage done\n"
        )
        self.assertEqual(report["stage"], "done")
        self.assertEqual(report["sha256"], [("cat_bytes", "abc")])
        self.assertEqual(report["assumptions"], ["Axioms:", "classic : forall P, P"])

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
            "scope": {"summary": "Checks a milestone.", "specification": "targets/sample/SPEC.md"},
            "artifacts": [{"name": "bytes", "wat": "targets/sample/sample.wat"}],
        }
        self.report = accept["parse_output"](
            f"@@ wasm-tools wasm-tools 1.252.0\n@@ sha256 bytes {self.digest}\n"
            f"@@ wasm bytes {self.wasm.hex()}\n@@ stage done\n"
        )
        self.report["axioms"] = []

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
            self.assertEqual(entry["theorem"], "RootIO.Sample.artifact_accepted")
            self.assertEqual(entry["scope"], self.target["scope"])
            artifact = entry["artifacts"][0]
            self.assertEqual(artifact["sha256"], self.digest)
            self.assertEqual((bundle / artifact["file"]).read_bytes(), self.wasm)

    def test_bundle_rejects_missing_duplicate_or_changed_bytes(self):
        for wasm in ([], self.report["wasm"] * 2, [("bytes", "ff")], [("bytes", "invalid")]):
            with self.subTest(wasm=wasm), self.assertRaises(Rejected):
                accept["bundle_target"](self.target, {**self.report, "wasm": wasm})


class GenerationTests(unittest.TestCase):
    def setUp(self):
        self.config = accept["load_config"](REPO)
        self.cat = self.config["targets"]["cat"]

    def test_accept_requires_the_exact_type(self):
        text = accept["accept_file"](self.config, self.cat)
        self.assertIn(
            "constr_eq found (Specs.CatContract.accepted "
            "RootIO.ArtifactBytes.artifact_bytes RootIO.ArtifactBytes.cat_bytes)", text)
        self.assertIn("Print Assumptions accepted_proof.", text)

    def test_submission_output_goes_to_stderr(self):
        script = accept["driver"](self.config, self.cat)
        for line in script.splitlines():
            if "rocq compile" in line and "trusted/Accept.v" not in line:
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
Theorem artifact_accepted : exists m, run_parse_module artifact_bytes = Some m.
Proof. eexists. vm_compute. reflexivity. Qed.
""",
    },
    "axiom in a separate file": {
        "targets/root/Cheat.v": ROOT_HEADER + "Axiom cheat : RootContract.accepted artifact_bytes.\n",
        "targets/root/Root.v": ROOT_HEADER + """From RootIO Require Import Cheat.
Theorem artifact_accepted : RootContract.accepted artifact_bytes.
Proof. exact cheat. Qed.
""",
    },
    "axiom named like an allowlisted one": {
        "targets/root/Cheat.v": ROOT_HEADER + """Module Classical_Prop.
Axiom classic : RootContract.accepted artifact_bytes.
End Classical_Prop.
""",
        "targets/root/Root.v": ROOT_HEADER + """From RootIO Require Import Cheat.
Theorem artifact_accepted : RootContract.accepted artifact_bytes.
Proof. exact Classical_Prop.classic. Qed.
""",
    },
    "admitted proof": {
        "targets/root/Root.v": ROOT_HEADER + """Theorem artifact_accepted : RootContract.accepted artifact_bytes.
Proof. Admitted.
""",
    },
    "weakened Contract.v in the submission": {
        "targets/root/Contract.v": """From Stdlib Require Import List Strings.Byte.
Definition accepted (root_bytes : list Byte.byte) : Prop := True.
""",
        "targets/root/Root.v": ROOT_HEADER + """Theorem artifact_accepted : RootContract.accepted artifact_bytes.
Proof. exact I. Qed.
""",
    },
}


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
            return accept["check_target"](config, target, REPO, submission, None, True, allowlist)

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
