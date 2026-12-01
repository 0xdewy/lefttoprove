from pathlib import Path
import runpy
import unittest


merge = runpy.run_path(str(Path(__file__).with_name("auto_merge.py")))
Skip = merge["Skip"]
WORKFLOWS = Path(__file__).resolve().parents[1] / "workflows"
SHA = "a" * 40
TARGETS = {"root": {}, "cat": {}}


def pull(**changes):
    base = {
        "number": 7, "state": "open", "merged": False, "draft": False,
        "base": {"ref": "main"}, "head": {"sha": SHA},
        "body": "Target: cat\nContribution: proof\n\n## Scope\n",
    }
    base.update(changes)
    return base


def files(*names):
    return [{"filename": name} for name in names]


class RunTests(unittest.TestCase):
    def test_only_successful_pull_request_runs_of_verify(self):
        good = {"event": "pull_request", "conclusion": "success", "path": ".github/workflows/verify.yml"}
        merge["check_run"](good)
        for change in ({"event": "push"}, {"conclusion": "failure"}, {"path": ".github/workflows/recheck.yml"}):
            with self.subTest(change=change), self.assertRaises(Skip):
                merge["check_run"]({**good, **change})

    def test_exactly_one_pull_request_has_the_head(self):
        self.assertEqual(merge["find_pull"]([pull(), pull(number=8, head={"sha": "b" * 40})], SHA), 7)
        for pulls in ([], [pull(), pull(number=8)]):
            with self.subTest(count=len(pulls)), self.assertRaises(Skip):
                merge["find_pull"](pulls, SHA)


class PullTests(unittest.TestCase):
    def test_proof_pull_request_is_accepted(self):
        self.assertEqual(merge["check_pull"](pull(), SHA, TARGETS), "cat")

    def test_scope_pull_requests_are_never_merged(self):
        with self.assertRaisesRegex(Skip, "not a proof"):
            merge["check_pull"](pull(body="Target: cat\nContribution: scope\n"), SHA, TARGETS)
        with self.assertRaisesRegex(Skip, "not a proof"):
            merge["check_pull"](pull(body="Target: cat\nContribution: proof\nContribution: scope\n"), SHA, TARGETS)

    def test_other_pull_request_states_are_skipped(self):
        for change, reason in (
            ({"head": {"sha": "b" * 40}}, "head changed"),
            ({"draft": True}, "draft"),
            ({"state": "closed"}, "not open"),
            ({"base": {"ref": "closed-contracts"}}, "not into main"),
            ({"body": "Target: cat\nTarget: root\nContribution: proof\n"}, "exactly one target"),
            ({"body": "Target: wc\nContribution: proof\n"}, "no closed contract"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(Skip, reason):
                merge["check_pull"](pull(**change), SHA, TARGETS)


class FileTests(unittest.TestCase):
    def test_proof_files_inside_the_target(self):
        merge["check_files"](files("targets/cat/Cat.v", "targets/cat/cat.wat", "targets/cat/lib/More.v"), "cat")

    def test_files_that_need_a_maintainer(self):
        for name in (
            "targets/cat/Contract.v", "targets/cat/SPEC.md", "targets/cat/lib/Contract.v",
            "targets/root/Steps.v", ".github/targets.json", ".github/workflows/verify.yml",
            "targets/cat/../root/Root.v", "targets/catalogue/Cat.v", "README.md",
        ):
            with self.subTest(name=name), self.assertRaises(Skip):
                merge["check_files"](files("targets/cat/Cat.v", name), "cat")
        with self.assertRaises(Skip):
            merge["check_files"]([], "cat")

    def test_renames_are_checked_on_both_sides(self):
        with self.assertRaisesRegex(Skip, "Contract.v"):
            merge["check_files"]([{"filename": "targets/cat/Old.v", "previous_filename": "targets/cat/Contract.v"}], "cat")


class JobTests(unittest.TestCase):
    def jobs(self, name, conclusion="success"):
        return [{"steps": [{"name": "Replay the target proof", "conclusion": "success"},
                           {"name": name, "conclusion": conclusion}]}]

    def test_acceptance_step_must_succeed_for_the_target(self):
        merge["check_jobs"](self.jobs("Check the cat proof against its contract"), "cat")
        for jobs in (
            self.jobs("Check the cat proof against its contract", "skipped"),
            self.jobs("Check the root proof against its contract"),
            self.jobs("Replay the target proof"),
        ):
            with self.subTest(jobs=jobs), self.assertRaises(Skip):
                merge["check_jobs"](jobs, "cat")

    def test_step_name_matches_verify_workflow(self):
        verify = (WORKFLOWS / "verify.yml").read_text()
        name = merge["acceptance_step"]("${{ steps.submission.outputs.target }}")
        self.assertIn(f"- name: {name}\n", verify)


if __name__ == "__main__":
    unittest.main()
