"""Label draft proof claims that have been idle for LEASE_DAYS days.

A claim is a draft pull request with a Contribution: proof line. Activity is
the newest of: the pull request's creation, any commit's committer date, and
any comment not written by a bot. Prints the numbers it labels. With
--dry-run it only prints them.
"""

import json
import os
import re
import subprocess
import sys
from datetime import datetime, timedelta, timezone

LABEL = os.environ.get("LABEL", "claim-expired")
DAYS = int(os.environ.get("LEASE_DAYS", "7"))
REPO = os.environ.get("GH_REPO", "bloom-directory/lefttoprove")
MESSAGE = (
    f"This draft has had no commits or comments for {DAYS} days, so its claim "
    f"on the target has expired (label `{LABEL}`). Anyone may now claim the "
    "target with `./ltp claim`. Push a commit or leave a comment to renew the "
    "claim. If you are stepping away, leave a handoff note saying what is "
    "done and what remains."
)


def gh(*args):
    return subprocess.run(["gh", *args, "--repo", REPO], check=True,
                          capture_output=True, text=True).stdout


def when(stamp):
    return datetime.fromisoformat(stamp.replace("Z", "+00:00"))


def human(comment):
    author = comment.get("author") or {}
    login = author.get("login", "")
    return not (login.endswith("[bot]") or login == "github-actions")


def idle_claims(now):
    cutoff = now - timedelta(days=DAYS)
    pulls = json.loads(gh("pr", "list", "--state", "open", "--draft", "--limit", "500",
                          "--json", "number,body,createdAt,labels"))
    for pull in pulls:
        if not re.search(r"^Contribution:[ \t]*proof[ \t]*\r?$", pull.get("body") or "", re.M):
            continue
        if any(label["name"] == LABEL for label in pull["labels"]):
            continue
        detail = json.loads(gh("pr", "view", str(pull["number"]), "--json", "commits,comments"))
        stamps = [when(pull["createdAt"])]
        stamps += [when(c["committedDate"]) for c in detail["commits"]]
        stamps += [when(c["createdAt"]) for c in detail["comments"] if human(c)]
        if max(stamps) < cutoff:
            yield pull["number"]


def main():
    dry = "--dry-run" in sys.argv[1:]
    for number in idle_claims(datetime.now(timezone.utc)):
        print(number)
        if not dry:
            gh("pr", "comment", str(number), "--body", MESSAGE)
            gh("pr", "edit", str(number), "--add-label", LABEL)


if __name__ == "__main__":
    main()
