from datetime import datetime, timezone
import json
from pathlib import Path
import runpy
import unittest


class IdleClaimTests(unittest.TestCase):
    def test_only_idle_unlabelled_proof_and_scope_drafts_expire(self):
        old, recent = "2026-11-01T00:00:00Z", "2026-11-28T00:00:00Z"
        proof, scope = "Target: cat\nContribution: proof\n", "Target: cat\nContribution: scope\n"
        maintenance = "Target: repository\nContribution: maintenance\n"
        pulls = [
            {"number": 1, "body": proof, "createdAt": old, "labels": []},
            {"number": 2, "body": proof, "createdAt": old, "labels": []},
            {"number": 3, "body": proof, "createdAt": old, "labels": []},
            {"number": 4, "body": scope, "createdAt": old, "labels": []},
            {"number": 5, "body": proof, "createdAt": old, "labels": [{"name": "claim-expired"}]},
            {"number": 6, "body": proof, "createdAt": old, "labels": []},
            {"number": 7, "body": maintenance, "createdAt": old, "labels": []},
        ]
        details = {
            "1": {"commits": [{"committedDate": old}], "comments": []},
            "2": {"commits": [{"committedDate": old}],
                  "comments": [{"createdAt": recent, "author": {"login": "someone"}}]},
            "3": {"commits": [{"committedDate": old}],
                  "comments": [{"createdAt": recent, "author": {"login": "github-actions"}}]},
            "6": {"commits": [{"committedDate": recent}], "comments": []},
        }

        def fake_gh(*args):
            if args[:2] == ("pr", "list"):
                return json.dumps(pulls)
            if args[:2] == ("pr", "view"):
                pull = pulls[int(args[2]) - 1]
                activity = details.get(args[2], {"commits": [], "comments": []})
                return json.dumps(dict(pull, state="OPEN", isDraft=True, **activity))
            raise AssertionError(args)

        module = runpy.run_path(str(Path(__file__).with_name("expire-claims.py")))
        module["expire_claims"].__globals__["gh"] = fake_gh
        now = datetime(2026, 11, 30, tzinfo=timezone.utc)
        self.assertEqual(list(module["expire_claims"](now, dry=True)), [1, 3, 4])


    def test_activity_after_label_removes_expiry_without_posting(self):
        old = "2026-11-01T00:00:00Z"
        recent = "2026-11-30T00:00:00Z"
        pull = {"number": 1, "createdAt": old, "labels": [], "state": "OPEN",
                "isDraft": True, "body": "Target: cat\nContribution: proof", "commits": [],
                "comments": []}
        edits = []

        def fake_gh(*args):
            if args[:2] == ("pr", "list"):
                return json.dumps([pull])
            if args[:2] == ("pr", "view"):
                return json.dumps(pull)
            if args[:2] == ("pr", "edit"):
                edits.append(args[3])
                pull["labels"] = [{"name": "claim-expired"}] if args[3] == "--add-label" else []
                pull["comments"] = [{"createdAt": recent, "author": {"login": "someone"}}]
                return ""
            raise AssertionError(args)

        module = runpy.run_path(str(Path(__file__).with_name("expire-claims.py")))
        module["expire_claims"].__globals__["gh"] = fake_gh
        now = datetime(2026, 11, 30, tzinfo=timezone.utc)
        self.assertEqual(list(module["expire_claims"](now, dry=False)), [])
        self.assertEqual(edits, ["--add-label", "--remove-label"])


if __name__ == "__main__":
    unittest.main()
