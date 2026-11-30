"""Validate the one-target pull request format before running its replay."""

import json
import os
from pathlib import Path
import re
import subprocess
import sys

UNPROVEN = re.compile(r"\b(?:Admitted|admit|give_up|Axioms?|Parameters?|Conjectures?)\b")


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
        ["git", "diff", "--no-renames", "--name-only", "-z", pull["base"]["sha"], "HEAD", "--", "targets/"],
        text=True,
    ).rstrip("\0").split("\0")
    if not all(path.startswith(f"{folder}/") for path in changes):
        sys.exit(f"Only changes under {folder}/ belong in this target submission.")
    spec = folder / "SPEC.md"
    if not spec.is_file():
        sys.exit(f"Missing {spec}.")
    if kind == "scope" and str(spec) not in changes:
        sys.exit(f"A scope submission must change {spec}.")
    if kind == "proof":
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
            code = re.sub(r"\(\*.*?\*\)", " ", source.read_text(), flags=re.DOTALL)
            found = UNPROVEN.search(code)
            if found:
                sys.exit(f"{source} uses {found.group(0)}. Proofs must be complete and add no axioms.")

    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        print(f"target={target}\nkind={kind}", file=output)
    print(f"Validated {kind} submission for {target}.")


if __name__ == "__main__":
    main()
