from pathlib import Path
import runpy
import unittest


validator = runpy.run_path(str(Path(__file__).with_name("validate-submission.py")))
first_unproven_token = validator["first_unproven_token"]
validate_scope = validator["validate_scope"]
validate_maintenance = validator["validate_maintenance"]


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


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.target = Path("targets/cat")
        self.spec = str(self.target / "SPEC.md")

    def test_only_scope_files_are_allowed(self):
        validate_scope(self.target, [self.spec, str(self.target / "Contract.v"), str(self.target / "fixtures.json")])
        for name in ("Proof.v", "cat.wat", "cat.wasm", "verify.sh"):
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, "only change"):
                validate_scope(self.target, [self.spec, str(self.target / name)])

    def test_spec_change_is_required(self):
        with self.assertRaisesRegex(SystemExit, "must change"):
            validate_scope(self.target, [str(self.target / "Contract.v")])


class MaintenanceTests(unittest.TestCase):
    def setUp(self):
        self.pull = {
            "head": {"repo": {"id": 1}},
            "base": {"repo": {"id": 1}},
            "author_association": "MEMBER",
        }
        self.changes = ["targets/wc/Contract.v", "targets/uniq/Uniq.v"]

    def test_accepts_same_repository_member_with_full_recheck(self):
        validate_maintenance(self.pull, "repository", self.changes)

    def test_rejects_forks_and_non_members(self):
        for changes in ({"head": {"repo": {"id": 2}}}, {"author_association": "CONTRIBUTOR"}):
            with self.subTest(changes=changes), self.assertRaisesRegex(SystemExit, "organization member"):
                validate_maintenance(dict(self.pull, **changes), "repository", self.changes)

    def test_requires_reserved_target_and_full_recheck_path(self):
        with self.assertRaisesRegex(SystemExit, "Target: repository"):
            validate_maintenance(self.pull, "wc", self.changes)
        with self.assertRaisesRegex(SystemExit, "covered by Recheck proofs"):
            validate_maintenance(self.pull, "repository", ["targets/wc/Wc.v"])


if __name__ == "__main__":
    unittest.main()
