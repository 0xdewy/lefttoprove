"""Route pull requests to a target replay or the full repository recheck."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys

UNPROVEN = {
    "Admitted", "admit", "give_up", "Axiom", "Axioms",
    "Parameter", "Parameters", "Conjecture", "Conjectures",
}
ROCQ_TOKENS = re.compile(r'''\(\*|\*\)|"(?:[^"]|"")*"|[\w']+''')


def first_unproven_token(source):
    comment_depth = 0
    for match in ROCQ_TOKENS.finditer(source):
        token = match.group()
        if token == "(*":
            comment_depth += 1
        elif token == "*)" and comment_depth:
            comment_depth -= 1
        elif comment_depth == 0 and token in UNPROVEN:
            return token
    return None


def validate_scope(folder, changes):
    spec = str(folder / "SPEC.md")
    if spec not in changes:
        sys.exit(f"A scope submission must change {spec}.")
    contract = str(folder / "Contract.v")
    allowed = {spec, contract, str(folder / "fixtures.json"), str(folder / "milestones.json")}
    # A contract change can rename or restate a milestone the target already
    # proves. The same submission may then update the target's Rocq proofs so
    # those milestones stay proved, which Recheck proofs replays. It can't
    # change the artifact, so it can't prove anything new about it.
    proofs = {path for path in changes if path.endswith(".v") and path != contract}
    if proofs and contract not in changes:
        sys.exit(f"A scope submission may change Rocq proofs in {folder} only together with {contract}.")
    for path in changes:
        if path not in allowed and path not in proofs:
            sys.exit("A scope submission may only change SPEC.md, Contract.v, fixtures.json, "
                     f"milestones.json, and, with Contract.v, Rocq proofs in {folder}: {path}")
    for path in proofs:
        source = Path(path)
        if source.is_file():
            found = first_unproven_token(source.read_text())
            if found:
                sys.exit(f"{source} uses {found}. Proofs must be complete and add no axioms.")
    validate_milestone_statements(folder)


def validate_milestone_statements(folder):
    # Mirrors accept.py, so a scope submission learns about it before merge.
    path = folder / "milestones.json"
    if not path.is_file():
        return
    try:
        milestones = json.loads(path.read_text())["milestones"]
    except (ValueError, KeyError, TypeError):
        sys.exit(f"Can't read {path}.")
    for entry in milestones:
        if isinstance(entry, dict) and entry.get("statement") == "accepted":
            sys.exit(f"{path}: give {entry.get('id')} its own statement; "
                     "`accepted` is the conjunction of the milestones.")


def validate_proof_changes(folder, changes):
    # The acceptance check reads these from the base branch, so a proof
    # can't change what it's checked against.
    for protected in ("Contract.v", "milestones.json"):
        if str(folder / protected) in changes:
            sys.exit(f"A proof submission must not change {folder}/{protected}. Use a scope submission.")


def validate_maintenance(pull, target, changes):
    if target != "repository":
        sys.exit("Maintenance requires Target: repository.")
    # Pushing a branch in the base repository requires repository write access.
    head_repository = pull["head"]["repo"]
    if not head_repository or head_repository["id"] != pull["base"]["repo"]["id"]:
        sys.exit("Maintenance requires a branch in the base repository.")
    # These paths also trigger .github/workflows/recheck.yml. Every command
    # compiles root's shared proofs, so any change under targets/root counts.
    if not any(
        path.startswith(".github/")
        or path == "ltp"
        or path.startswith("targets/root/")
        or (path.startswith("targets/") and Path(path).name in {"Contract.v", "milestones.json", "verify.sh"})
        for path in changes
    ):
        sys.exit("Maintenance must touch a path covered by Recheck proofs.")


def validate_obligation(body, target):
    # Optional. A draft with this line claims one milestone of the target
    # rather than the whole target. A proof then only has to prove that
    # milestone, and keep the milestones main already proves.
    lines = re.findall(r"^Obligation:[ \t]*([^\r\n]*)", body, re.MULTILINE)
    if len(lines) > 1:
        sys.exit("Include at most one Obligation: <target>.<milestone> line.")
    if lines and not re.fullmatch(re.escape(target) + r"(?:\.[a-z0-9]+(?:-[a-z0-9]+)*)+", lines[0].strip()):
        sys.exit(f"Obligation: must name a milestone of {target}, such as {target}.<milestone>.")
    return lines[0].strip() if lines else ""


def main():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    pull = event["pull_request"]
    body = pull["body"] or ""
    targets = re.findall(r"^Target:[ \t]*([^\r\n]*)", body, re.MULTILINE)
    kinds = re.findall(r"^Contribution:[ \t]*([^\r\n]*)", body, re.MULTILINE)
    if len(targets) != 1 or not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", targets[0].strip()):
        sys.exit("Include exactly one Target: <catalogue-id> line.")
    if len(kinds) != 1 or kinds[0].strip() not in {"proof", "scope", "maintenance"}:
        sys.exit("Include exactly one Contribution: proof, scope, or maintenance line.")

    target, kind = targets[0].strip(), kinds[0].strip()
    obligation = validate_obligation(body, target)
    folder = Path("targets") / target
    changes = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", pull["base"]["sha"], "HEAD"],
        text=True,
    ).split("\0")[:-1]
    if kind == "maintenance":
        validate_maintenance(pull, target, changes)
        print("Validated repository maintenance. See the Recheck proofs workflow for full replay.")
        return
    if not changes or not all(path.startswith(f"{folder}/") for path in changes):
        sys.exit(f"Only changes under {folder}/ belong in this target submission.")
    spec = folder / "SPEC.md"
    if not spec.is_file():
        sys.exit(f"Missing {spec}.")
    if kind == "scope":
        validate_scope(folder, changes)
    else:
        if not (folder / "verify.sh").is_file():
            sys.exit(f"Missing {folder}/verify.sh.")
        if not any(folder.rglob("*.v")) or not any(
            path.suffix in {".wat", ".wasm"} for path in folder.rglob("*") if path.is_file()
        ):
            sys.exit("A proof submission must include Rocq and WAT or Wasm sources.")
        if not any(Path(path).suffix in {".v", ".wat", ".wasm"} for path in changes):
            sys.exit("A proof submission must change a Rocq, WAT, or Wasm file.")
        validate_proof_changes(folder, changes)
        for source in sorted(folder.rglob("*.v")):
            found = first_unproven_token(source.read_text())
            if found:
                sys.exit(f"{source} uses {found}. Proofs must be complete and add no axioms.")

    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        print(f"target={target}\nkind={kind}\nobligation={obligation}", file=output)
    print(f"Validated {kind} submission for {target}.")


if __name__ == "__main__":
    main()
