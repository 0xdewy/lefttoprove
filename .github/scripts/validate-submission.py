"""Validate the one-target pull request format before running its replay."""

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
    allowed = {spec, str(folder / "Contract.v"), str(folder / "fixtures.json")}
    for path in changes:
        if path not in allowed:
            sys.exit(f"A scope submission may only change SPEC.md, Contract.v, and fixtures.json in {folder}: {path}")


def main():
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    pull = event["pull_request"]
    body = pull["body"] or ""
    targets = re.findall(r"^Target:[ \t]*([^\r\n]*)", body, re.MULTILINE)
    kinds = re.findall(r"^Contribution:[ \t]*([^\r\n]*)", body, re.MULTILINE)
    if len(targets) != 1 or not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", targets[0].strip()):
        sys.exit("Include exactly one Target: <catalogue-id> line.")
    if len(kinds) != 1 or kinds[0].strip() not in {"proof", "scope"}:
        sys.exit("Include exactly one Contribution: proof or Contribution: scope line.")

    target, kind = targets[0].strip(), kinds[0].strip()
    folder = Path("targets") / target
    changes = subprocess.check_output(
        ["git", "diff", "--no-renames", "--name-only", "-z", pull["base"]["sha"], "HEAD"],
        text=True,
    ).split("\0")[:-1]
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
        if str(folder / "Contract.v") in changes:
            sys.exit(f"A proof submission must not change {folder}/Contract.v. Use a scope submission.")
        for source in sorted(folder.rglob("*.v")):
            found = first_unproven_token(source.read_text())
            if found:
                sys.exit(f"{source} uses {found}. Proofs must be complete and add no axioms.")

    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        print(f"target={target}\nkind={kind}", file=output)
    print(f"Validated {kind} submission for {target}.")


if __name__ == "__main__":
    main()
