"""Check a target's proof against its closed contract.

This is the trusted acceptance step. CI runs the copy of this script from the
base branch, with the base branch's targets.json, allowlist and Contract.v
files. Only the proof sources and the .wat files come from the submission.

For each target the script:

1. assembles the submission's .wat files with the pinned wasm-tools and
   records their SHA-256,
2. writes ArtifactBytes.v from those bytes itself,
3. compiles the base Contract.v files and the submission's .v files,
4. compiles a generated Accept.v that requires `artifact_accepted` to have
   exactly the type `<statement> <artifact bytes...>`, and prints its
   assumptions,
5. checks every assumption against the allowlist, using the Rocq checker's
   fully qualified names.

The submission's own compiler output goes to stderr, so it can't forge the
markers this script reads from stdout. Only the generated Accept.v and the
Rocq checker write to stdout.
"""

import argparse
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
QUALIFIED = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
SAFE_CONTEXT = {
    "* Theory: Set is predicative",
    "* Theory: Rewrite rules are not allowed",
    "* Constants/Inductives relying on type-in-type: <none>",
    "* Constants/Inductives relying on unsafe (co)fixpoints: <none>",
    "* Inductives whose positivity is assumed: <none>",
}
STAGES = {
    "build": "assembling the artifacts",
    "contracts": "compiling the base contracts",
    "proof": "compiling the submitted proof",
    "accept": "checking that artifact_accepted has exactly the contract's type",
    "check": "running the Rocq checker",
}


class Rejected(Exception):
    pass


def load_config(trusted):
    config = json.loads((trusted / ".github" / "targets.json").read_text())
    if not IDENT.fullmatch(config["namespace"]):
        raise Rejected("targets.json: bad namespace")
    for name, target in config["targets"].items():
        if not QUALIFIED.fullmatch(target["statement"]) or not IDENT.fullmatch(target["proof"]):
            raise Rejected(f"targets.json: bad statement or proof for {name}")
        for item in target["contracts"]:
            if not IDENT.fullmatch(item["module"]):
                raise Rejected(f"targets.json: bad contract module for {name}")
        for item in target["artifacts"]:
            if not IDENT.fullmatch(item["name"]):
                raise Rejected(f"targets.json: bad artifact name for {name}")
    return config


def load_allowlist(trusted):
    lines = (trusted / ".github" / "assumptions-allowlist.txt").read_text().splitlines()
    return [line.strip() for line in lines if line.strip() and not line.startswith("#")]


def regular_file(path):
    if path.is_symlink() or not path.is_file():
        raise Rejected(f"{path} must be a regular file")
    return path


def proof_sources(submission, target):
    """The submission's .v files, by file name. Contract.v comes from the
    base branch and ArtifactBytes.v is written by this script."""
    sources = {}
    for folder in target["sources"]:
        directory = submission / folder
        for path in sorted(directory.iterdir()):
            if path.suffix != ".v" or path.name in {"Contract.v", "ArtifactBytes.v"}:
                continue
            if not IDENT.fullmatch(path.stem):
                raise Rejected(f"{path}: Rocq file names must be identifiers")
            if path.name in sources:
                raise Rejected(f"{path}: another source folder has a file with this name")
            sources[path.name] = regular_file(path)
    return sources


def accept_file(config, target):
    namespace = config["namespace"]
    contracts = " ".join(item["module"] for item in target["contracts"])
    proof = f"{namespace}.{target['proof']}"
    arguments = " ".join(f"{namespace}.ArtifactBytes.{item['name']}" for item in target["artifacts"])
    statement = f"{target['statement']} {arguments}"
    return f"""From Specs Require {contracts}.
From {namespace} Require ArtifactBytes {target['proof']}.

Goal True.
  let found := type of {proof}.artifact_accepted in
  constr_eq found ({statement}).
  exact I.
Qed.

Definition accepted_proof : {statement} := {proof}.artifact_accepted.
Print Assumptions accepted_proof.
"""


def driver(config, target, capture_wasm=False):
    namespace = config["namespace"]
    contracts = "\n".join(
        f'rocq compile -q "$@" spec/{item["module"]}.v >&2' for item in target["contracts"]
    )
    artifacts = "\n".join(
        f'wasm-tools parse wat/{item["name"]}.wat -o wasm/{item["name"]}.wasm\n'
        f'printf "@@ sha256 %s %s\\n" {item["name"]} "$(digest wasm/{item["name"]}.wasm)"\n'
        f'embed wasm/{item["name"]}.wasm {item["name"]} >> proof/ArtifactBytes.v'
        for item in target["artifacts"]
    )
    export_wasm = "\n".join(
        f'printf "@@ wasm %s %s\\n" {item["name"]} "$(od -An -v -tx1 wasm/{item["name"]}.wasm | tr -d \'[:space:]\')"'
        for item in target["artifacts"]
    ) if capture_wasm else ""
    return f"""set -eu
cd "$(dirname "$0")"
: "${{WASMCERT:?Set WASMCERT to the built WasmCert-Rocq checkout}}"
theories="$WASMCERT/_build/default/theories"

digest() {{
    if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"; else shasum -a 256 "$1"; fi |
        cut -d' ' -f1
}}

embed() {{
    od -An -v -tx1 "$1" | awk -v name="$2" '
        BEGIN {{ printf "Definition %s : list byte := [\\n", name }}
        {{
            for (i = 1; i <= NF; i++) {{
                if (seen++) printf "; "
                printf "Byte.x%s", $i
            }}
            printf "\\n"
        }}
        END {{ print "]." }}
    '
}}

printf '@@ stage build\\n'
printf '@@ wasm-tools %s\\n' "$(wasm-tools --version)"
mkdir wasm
printf '%s\\n' 'From Stdlib Require Import List Strings.Byte.' 'Import ListNotations.' \\
    > proof/ArtifactBytes.v
{artifacts}

set -- -R "$theories" Wasm -Q spec Specs -Q proof {namespace} -Q trusted Trusted
printf '@@ stage contracts\\n'
{contracts}

printf '@@ stage proof\\n'
rocq compile -q "$@" proof/ArtifactBytes.v >&2
for file in $(rocq dep -sort "$@" proof/*.v | tr ' ' '\\n' | grep '^proof/'); do
    if [ "$file" != proof/ArtifactBytes.v ]; then
        rocq compile -q "$@" "$file" >&2
    fi
done

printf '@@ stage accept\\n'
printf '@@ assumptions-begin\\n'
rocq compile -q "$@" trusted/Accept.v
printf '@@ assumptions-end\\n'

printf '@@ stage check\\n'
printf '@@ context-begin\\n'
rocqchk -silent -o "$@" Trusted.Accept 2>&1
printf '@@ context-end\\n'
{export_wasm}
printf '@@ stage done\\n'
"""


def prepare(work, config, name, trusted, submission, capture_wasm=False):
    target = config["targets"][name]
    for folder in ("spec", "proof", "trusted", "wat"):
        (work / folder).mkdir()
    for item in target["contracts"]:
        shutil.copyfile(regular_file(trusted / item["path"]), work / "spec" / f"{item['module']}.v")
    for file_name, path in proof_sources(submission, target).items():
        shutil.copyfile(path, work / "proof" / file_name)
    for item in target["artifacts"]:
        shutil.copyfile(regular_file(submission / item["wat"]), work / "wat" / f"{item['name']}.wat")
    (work / "trusted" / "Accept.v").write_text(accept_file(config, target))
    (work / "run.sh").write_text(driver(config, target, capture_wasm))


def run(work, image):
    if image:
        archive = subprocess.run(["tar", "-C", str(work), "-cf", "-", "."], check=True, stdout=subprocess.PIPE)
        command = [
            "docker", "run", "--rm", "-i", "--network", "none", "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges", image, "sh", "-ec",
            'work=$(mktemp -d); tar -xf - -C "$work"; exec opam exec -- sh "$work/run.sh"',
        ]
        return subprocess.run(command, input=archive.stdout, stdout=subprocess.PIPE)
    return subprocess.run(["sh", str(work / "run.sh")], stdout=subprocess.PIPE)


def parse_output(text):
    """Split the driver's stdout into its marked parts."""
    result = {"stage": None, "wasm_tools": None, "sha256": [], "wasm": [], "assumptions": None, "context": None}
    block = None
    lines = []
    for line in text.splitlines():
        if line.startswith("@@ "):
            marker = line[3:]
            if marker in ("assumptions-begin", "context-begin"):
                block, lines = marker.split("-")[0], []
            elif marker in ("assumptions-end", "context-end"):
                result[block] = lines
                block = None
            elif marker.startswith("stage "):
                result["stage"] = marker[6:]
            elif marker.startswith("wasm-tools "):
                result["wasm_tools"] = marker[11:]
            elif marker.startswith("sha256 "):
                result["sha256"].append(tuple(marker[7:].split(" ", 1)))
            elif marker.startswith("wasm "):
                result["wasm"].append(tuple(marker[5:].split(" ", 1)))
        elif block:
            lines.append(line)
    return result


def printed_assumptions(lines):
    """Names from Print Assumptions. Only axioms are acceptable."""
    names = []
    for line in lines:
        if not line or line[0].isspace() or line == "Closed under the global context":
            continue
        entry = re.match(r"([^\s:]+) :(?: |$)", line)
        if entry:
            names.append(entry.group(1))
        elif line != "Axioms:":
            raise Rejected(f"Print Assumptions reports more than axioms: {line}")
    return names


def checked_axioms(lines):
    """Fully qualified axioms from rocqchk -o. Every unsafe section must be empty."""
    axioms = []
    section = None
    for line in lines:
        stripped = line.strip()
        if not stripped or stripped in ("CONTEXT SUMMARY", "==============="):
            continue
        if line.startswith("* "):
            if line in ("* Axioms:", "* Axioms: <none>"):
                section = "axioms"
            elif line in SAFE_CONTEXT:
                section = None
            else:
                raise Rejected(f"The Rocq checker reports an unsafe context: {line}")
        elif section == "axioms" and QUALIFIED.fullmatch(stripped):
            axioms.append(stripped)
        else:
            raise Rejected(f"Unexpected Rocq checker output: {line}")
    return axioms


def check_assumptions(printed, checked, allowlist):
    """Resolve each printed name to the checker's full names. Every candidate
    must be allowlisted, so a local axiom can't hide behind a short name."""
    resolved = []
    for name in printed:
        candidates = [full for full in checked if full == name or full.endswith("." + name)]
        if not candidates:
            raise Rejected(f"Can't resolve assumption {name} to a checked axiom")
        for full in candidates:
            if not any(fnmatch.fnmatchcase(full, pattern) for pattern in allowlist):
                raise Rejected(f"Assumption {full} is not in .github/assumptions-allowlist.txt")
            resolved.append(full)
    return sorted(set(resolved))


def check_target(config, name, trusted, submission, image, any_wasm_tools, allowlist, capture_wasm=False):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        prepare(work, config, name, trusted, submission, capture_wasm)
        process = run(work, image)
    report = parse_output(process.stdout.decode(errors="replace"))
    expected = config["wasm_tools"]
    if report["wasm_tools"] and not any_wasm_tools and report["wasm_tools"].split(" ")[:2] != ["wasm-tools", expected]:
        raise Rejected(f"Expected wasm-tools {expected}, found {report['wasm_tools']}")
    if process.returncode != 0 or report["stage"] != "done":
        stage = STAGES.get(report["stage"], report["stage"] or "starting")
        raise Rejected(f"Failed while {stage}", report)
    try:
        printed = printed_assumptions(report["assumptions"])
        report["axioms"] = check_assumptions(printed, checked_axioms(report["context"]), allowlist)
    except Rejected as error:
        raise Rejected(error.args[0], report)
    return report


def bundle_target(target, report):
    names = [item["name"] for item in target["artifacts"]]
    if (not names or len(set(names)) != len(names)
            or [name for name, _ in report["sha256"]] != names
            or [name for name, _ in report["wasm"]] != names):
        raise Rejected("Incomplete or duplicate Wasm artifacts in replay output")
    artifacts = {}
    for (name, encoded), (_, digest) in zip(report["wasm"], report["sha256"]):
        try:
            wasm = bytes.fromhex(encoded)
        except ValueError as error:
            raise Rejected(f"Invalid Wasm encoding for {name}") from error
        if hashlib.sha256(wasm).hexdigest() != digest:
            raise Rejected(f"Checked bytes do not match the SHA-256 for {name}")
        artifacts[name] = wasm
    return artifacts


def write_bundle(destination, revision, image_id, config, reports):
    if not reports:
        raise Rejected("No checked targets to publish")
    destination.mkdir()
    manifest = {"schema_version": 1, "revision": revision, "checker_image_id": image_id, "targets": {}}
    for name, report in reports.items():
        target = config["targets"][name]
        folder = destination / name
        folder.mkdir()
        for artifact, wasm in report["checked_wasm"].items():
            (folder / f"{artifact}.wasm").write_bytes(wasm)
        manifest["targets"][name] = {
            "statement": target["statement"],
            "theorem": f"{config['namespace']}.{target['proof']}.artifact_accepted",
            "contracts": target["contracts"],
            "scope": target.get("scope"),
            "wasm_tools": report["wasm_tools"],
            "assumptions": report["axioms"],
            "artifacts": [
                {"name": item["name"], "source": item["wat"],
                 "file": f"{name}/{item['name']}.wasm", "sha256": digest}
                for item, (_, digest) in zip(target["artifacts"], report["sha256"])
            ],
        }
    (destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")


def summary(name, statement, report, error=None):
    lines = [f"### Acceptance: {name}", ""]
    lines.append(f"Statement: `{statement}`")
    if report and report.get("wasm_tools"):
        lines.append(f"Assembler: `{report['wasm_tools']}`")
    lines.append("")
    if report and report.get("sha256"):
        lines += ["| Artifact | SHA-256 |", "| --- | --- |"]
        lines += [f"| `{artifact}` | `{digest}` |" for artifact, digest in report["sha256"]]
        lines.append("")
    if error:
        lines.append(f"**Rejected.** {error}")
    else:
        lines.append("**Accepted.** Assumptions: " + ", ".join(f"`{axiom}`" for axiom in report["axioms"]))
    return "\n".join(lines) + "\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--trusted", type=Path, required=True, help="base-branch tree")
    parser.add_argument("--submission", type=Path, required=True, help="submission tree")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--target")
    group.add_argument("--all", action="store_true")
    parser.add_argument("--image", help="replay image; without it, run with local tools")
    parser.add_argument("--any-wasm-tools", action="store_true",
                        help="accept any wasm-tools version, for local tests")
    parser.add_argument("--replay-bundle", type=Path,
                        help="export checked Wasm and a manifest to a new directory")
    args = parser.parse_args(argv)

    trusted, submission = args.trusted.resolve(), args.submission.resolve()
    config = load_config(trusted)
    allowlist = load_allowlist(trusted)
    names = sorted(config["targets"]) if args.all else [args.target]
    reports = {}
    image = args.image
    if args.replay_bundle:
        if not args.all or trusted != submission or not args.image or args.any_wasm_tools:
            parser.error("--replay-bundle requires --all, one checkout and a pinned checker image")
        if any(not re.fullmatch(r"[a-z0-9][a-z0-9-]*", name) for name in names):
            parser.error("targets.json contains an invalid target ID for a replay bundle")
        if subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=all"], cwd=trusted):
            parser.error("--replay-bundle requires a clean checkout")
        revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=trusted, text=True).strip()
        image = subprocess.check_output(
            ["docker", "image", "inspect", "--format", "{{.Id}}", image], text=True).strip()
    status = 0
    for name in names:
        if name not in config["targets"]:
            message = f"{name} has no closed contract in .github/targets.json, so it can't be checked mechanically."
            print(f"::error::{message}")
            write_summary(f"### Acceptance: {name}\n\n**Rejected.** {message}\n")
            status = 1
            continue
        statement = f"{config['targets'][name]['statement']} ..."
        try:
            report = check_target(config, name, trusted, submission, image, args.any_wasm_tools, allowlist,
                                  capture_wasm=bool(args.replay_bundle))
            if args.replay_bundle:
                report["checked_wasm"] = bundle_target(config["targets"][name], report)
                reports[name] = report
        except Rejected as error:
            report = error.args[1] if len(error.args) > 1 else None
            print(f"::error::{name}: {error.args[0]}")
            write_summary(summary(name, statement, report, error.args[0]))
            status = 1
            continue
        for artifact, digest in report["sha256"]:
            print(f"{name}: {artifact} sha256 {digest}")
        print(f"{name}: accepted with " + ", ".join(report["axioms"]))
        write_summary(summary(name, statement, report))
    if args.replay_bundle and not status:
        write_bundle(args.replay_bundle, revision, image, config, reports)
    return status


def write_summary(text):
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    if path:
        with open(path, "a") as handle:
            handle.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    sys.exit(main())
