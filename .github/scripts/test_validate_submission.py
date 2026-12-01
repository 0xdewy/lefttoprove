from pathlib import Path
import runpy
import unittest


validator = runpy.run_path(str(Path(__file__).with_name("validate-submission.py")))
first_unproven_token = validator["first_unproven_token"]
validate_scope = validator["validate_scope"]
validate_maintenance = validator["validate_maintenance"]
validate_obligation = validator["validate_obligation"]
validate_proof_changes = validator["validate_proof_changes"]


class RocqTokenTests(unittest.TestCase):
    def test_comments_and_strings_are_ignored(self):
        source = '''
        (* Outer (* inner *) Parameter names, with "*)" inside the comment. *)
        Definition message := "The word ""Admitted"" is quoted, as is (*.".
        Definition my'Conjecture := 0.
        '''
        self.assertIsNone(first_unproven_token(source))

    def test_forbidden_tokens_after_comments_and_strings(self):
        for token in ("Admitted", "admit", "give_up", "Axiom", "Parameters", "Conjecture"):
            with self.subTest(token=token):
                source = f'(* Outer (* inner *) comment. *) Definition msg := "(*".\n{token}.'
                self.assertEqual(first_unproven_token(source), token)


class ObligationTests(unittest.TestCase):
    def test_optional_milestone_of_the_target(self):
        validate_obligation("Target: root\nContribution: scope\n", "root")
        self.assertEqual(validate_obligation("Target: root\nObligation: root.preopens\r\n", "root"), "root.preopens")
        self.assertEqual(validate_obligation("Target: root\n", "root"), "")

    def test_rejects_other_targets_malformed_ids_and_duplicates(self):
        for body in ("Obligation: cat.copy", "Obligation: root", "Obligation: root.",
                     "Obligation: root.Preopens", "Obligation: root.preopens\nObligation: root.exit"):
            with self.subTest(body=body), self.assertRaises(SystemExit):
                validate_obligation(body, "root")


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.target = Path("targets/cat")
        self.spec = str(self.target / "SPEC.md")

    def test_only_scope_files_are_allowed(self):
        validate_scope(self.target, [self.spec, str(self.target / "Contract.v"), str(self.target / "fixtures.json"),
                                     str(self.target / "milestones.json")])
        for name in ("cat.wat", "cat.wasm", "verify.sh"):
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, "only change"):
                validate_scope(self.target, [self.spec, str(self.target / name)])

    def test_proofs_change_only_with_the_contract(self):
        proof = str(self.target / "Cat.v")
        with self.assertRaisesRegex(SystemExit, "only together with"):
            validate_scope(self.target, [self.spec, proof])
        validate_scope(self.target, [self.spec, str(self.target / "Contract.v"), proof])
        with self.assertRaisesRegex(SystemExit, "only change"):
            validate_scope(self.target, [self.spec, str(self.target / "Contract.v"), proof,
                                         str(self.target / "cat.wat")])

    def test_spec_change_is_required(self):
        with self.assertRaisesRegex(SystemExit, "must change"):
            validate_scope(self.target, [str(self.target / "Contract.v")])


class ProofTests(unittest.TestCase):
    def test_proofs_cannot_change_what_they_are_checked_against(self):
        folder = Path("targets/root")
        validate_proof_changes(folder, ["targets/root/Root.v", "targets/root/root.wat"])
        for name in ("Contract.v", "milestones.json"):
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, "scope submission"):
                validate_proof_changes(folder, ["targets/root/Root.v", f"targets/root/{name}"])


class MaintenanceTests(unittest.TestCase):
    def setUp(self):
        self.pull = {
            "head": {"repo": {"id": 1}},
            "base": {"repo": {"id": 1}},
        }
        self.changes = ["targets/wc/Contract.v", "targets/uniq/Uniq.v"]

    def test_accepts_same_repository_branch_with_full_recheck(self):
        validate_maintenance(self.pull, "repository", self.changes)

    def test_rejects_forks_and_detached_repository_references(self):
        for repository in ({"id": 2}, None):
            with self.subTest(repository=repository), self.assertRaisesRegex(SystemExit, "base repository"):
                pull = dict(self.pull, head={"repo": repository})
                validate_maintenance(pull, "repository", self.changes)

    def test_requires_reserved_target_and_full_recheck_path(self):
        with self.assertRaisesRegex(SystemExit, "Target: repository"):
            validate_maintenance(self.pull, "wc", self.changes)
        with self.assertRaisesRegex(SystemExit, "covered by Recheck proofs"):
            validate_maintenance(self.pull, "repository", ["targets/wc/Wc.v"])

    def test_milestone_registries_trigger_full_recheck(self):
        validate_maintenance(self.pull, "repository", ["targets/wc/milestones.json"])

    def test_shared_root_proofs_trigger_full_recheck(self):
        validate_maintenance(self.pull, "repository", ["targets/root/Root.v", "targets/cat/Cat.v"])


if __name__ == "__main__":
    unittest.main()
