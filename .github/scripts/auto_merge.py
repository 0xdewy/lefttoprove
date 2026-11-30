"""Label, and if possible merge, a proof pull request that passed its check.

The auto-merge workflow runs this after "Verify contribution" succeeds. It
runs from the default branch and never checks out pull request code. It reads
the pull request, its files and the verify run through the GitHub API, and
acts only when all of these hold:

- the verify run was for a pull request event, ran verify.yml, and succeeded;
- exactly one open, non-draft pull request into main has the run's head SHA,
  and that is still its head now;
- the body says `Contribution: proof` and names exactly one target that has
  a closed contract in .github/targets.json;
- every changed file is under targets/<target>/, and none is a Contract.v or
  SPEC.md (so nothing under .github changes either);
- the run's acceptance step for that target succeeded.

Then it adds the `proof-accepted` label. With LTP_MERGE_TOKEN it squash-merges,
pinned to the checked head SHA. Without the token it comments once instead.
"""

import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

LABEL = "proof-accepted"
MARKER = "<!-- proof-accepted -->"
VERIFY_PATH = ".github/workflows/verify.yml"
PROTECTED = {"Contract.v", "SPEC.md"}


class Skip(Exception):
    pass


def acceptance_step(target):
    """The name of the acceptance step in verify.yml for this target."""
    return f"Check the {target} proof against its contract"


def body_fields(body):
    targets = re.findall(r"^Target:[ \t]*([^\r\n]*)", body or "", re.MULTILINE)
    kinds = re.findall(r"^Contribution:[ \t]*([^\r\n]*)", body or "", re.MULTILINE)
    return [t.strip() for t in targets], [k.strip() for k in kinds]


def check_run(run):
    if run.get("event") != "pull_request":
        raise Skip("the verify run was not for a pull request")
    if run.get("conclusion") != "success":
        raise Skip("the verify run did not succeed")
    if run.get("path") != VERIFY_PATH:
        raise Skip(f"the run is not from {VERIFY_PATH}")


def find_pull(open_pulls, head_sha):
    matches = [pull for pull in open_pulls if pull["head"]["sha"] == head_sha]
    if len(matches) != 1:
        raise Skip(f"{len(matches)} open pull requests have head {head_sha}")
    return matches[0]["number"]


def check_pull(pull, head_sha, targets):
    """Return the pull request's target, or raise Skip."""
    if pull["state"] != "open" or pull.get("merged"):
        raise Skip("the pull request is not open")
    if pull.get("draft"):
        raise Skip("the pull request is a draft")
    if pull["base"]["ref"] != "main":
        raise Skip("the pull request is not into main")
    if pull["head"]["sha"] != head_sha:
        raise Skip("the pull request's head changed after the verify run")
    names, kinds = body_fields(pull.get("body"))
    if kinds != ["proof"]:
        raise Skip("the pull request is not a proof contribution")
    if len(names) != 1:
        raise Skip("the pull request must name exactly one target")
    target = names[0]
    if target not in targets:
        raise Skip(f"{target} has no closed contract in .github/targets.json")
    return target


def check_files(files, target):
    if not files:
        raise Skip("the pull request changes no files")
    folder = PurePosixPath("targets") / target
    for item in files:
        for name in filter(None, (item.get("filename"), item.get("previous_filename"))):
            path = PurePosixPath(name)
            if ".." in path.parts or folder not in path.parents:
                raise Skip(f"{name} is outside {folder}/")
            if path.name in PROTECTED:
                raise Skip(f"{name} needs a maintainer review")


def check_jobs(jobs, target):
    wanted = acceptance_step(target)
    found = [step for job in jobs for step in job.get("steps", []) if step.get("name") == wanted]
    if len(found) != 1 or found[0].get("conclusion") != "success":
        raise Skip(f"the run has no successful step named '{wanted}'")


def gh(args, token=None, data=None):
    env = dict(os.environ)
    if token:
        env["GH_TOKEN"] = token
    result = subprocess.run(["gh", *args], env=env, input=data, text=True,
                            stdout=subprocess.PIPE, check=True)
    return result.stdout


def api(path):
    return json.loads(gh(["api", path]))


def api_list(path, key=None):
    """Every item of a paginated list. --slurp gives one array of pages."""
    pages = json.loads(gh(["api", "--paginate", "--slurp", path]))
    return [item for page in pages for item in (page[key] if key else page)]


def ensure_label(repo):
    names = gh(["label", "list", "--repo", repo, "--limit", "500", "--json", "name", "--jq", ".[].name"])
    if LABEL not in names.split():
        gh(["label", "create", LABEL, "--repo", repo, "--color", "0e8a16",
            "--description", "Checked mechanically against its contract"])


def main():
    repo = os.environ["GITHUB_REPOSITORY"]
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    run = event["workflow_run"]
    head_sha = run["head_sha"]
    targets = json.loads(Path(".github/targets.json").read_text())["targets"]
    try:
        check_run(run)
        number = find_pull(api_list(f"repos/{repo}/pulls?state=open&base=main&per_page=100"), head_sha)
        pull = api(f"repos/{repo}/pulls/{number}")
        target = check_pull(pull, head_sha, targets)
        check_files(api_list(f"repos/{repo}/pulls/{number}/files?per_page=100"), target)
        check_jobs(api_list(f"repos/{repo}/actions/runs/{run['id']}/jobs?per_page=100", "jobs"), target)
    except Skip as reason:
        print(f"Not auto-merging: {reason}.")
        return 0

    print(f"Pull request #{number} proves {target} against its contract.")
    ensure_label(repo)
    gh(["pr", "edit", str(number), "--repo", repo, "--add-label", LABEL])

    token = os.environ.get("LTP_MERGE_TOKEN")
    if token:
        # Re-check the head in the same call that merges.
        gh(["pr", "merge", str(number), "--repo", repo, "--squash",
            "--match-head-commit", head_sha], token=token)
        print(f"Merged #{number}.")
        return 0

    comments = gh(["api", "--paginate", f"repos/{repo}/issues/{number}/comments", "--jq", ".[].body"])
    if MARKER not in comments:
        gh(["pr", "comment", str(number), "--repo", repo, "--body-file", "-"], data=(
            f"{MARKER}\nThis proof passed the mechanical check against the `{target}` contract "
            f"at {head_sha}. Auto-merge is not configured (no `LTP_MERGE_TOKEN`), "
            "so it needs a maintainer merge.\n"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
