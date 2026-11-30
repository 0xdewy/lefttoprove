from datetime import datetime, timezone
import json
from pathlib import Path
import runpy
import unittest


class IdleClaimTests(unittest.TestCase):
    def test_only_idle_unlabelled_proof_drafts_expire(self):
        old, recent = "2026-11-01T00:00:00Z", "2026-11-28T00:00:00Z"
        proof, scope = "Target: cat\nContribution: proof\n", "Target: cat\nContribution: scope\n"
        pulls = [
            {"number": 1, "body": proof, "createdAt": old, "labels": []},
            {"number": 2, "body": proof, "createdAt": old, "labels": []},
            {"number": 3, "body": proof, "createdAt": old, "labels": []},
            {"number": 4, "body": scope, "createdAt": old, "labels": []},
            {"number": 5, "body": proof, "createdAt": old, "labels": [{"name": "claim-expired"}]},
            {"number": 6, "body": proof, "createdAt": old, "labels": []},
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
                return json.dumps(details[args[2]])
            raise AssertionError(args)

        module = runpy.run_path(str(Path(__file__).with_name("expire-claims.py")))
        module["idle_claims"].__globals__["gh"] = fake_gh
        now = datetime(2026, 11, 30, tzinfo=timezone.utc)
        self.assertEqual(list(module["idle_claims"](now)), [1, 3])


if __name__ == "__main__":
    unittest.main()
