"""Check a target's proof against its closed contract.

This is the trusted acceptance step. CI runs the copy of this script from the
base branch, with the base branch's targets.json, allowlist and Contract.v
files. Only the proof sources and the .wat files come from the submission.

A target's milestones are listed in the base branch's
targets/<target>/milestones.json. Each names a closed statement in the
target's contract and the theorem a proof gives for it. The target's
headline statement, `accepted`, must be the conjunction of the milestone
statements in that order.

For each target the script:

1. assembles the submission's .wat files with the pinned wasm-tools and
   records their SHA-256,
2. writes ArtifactBytes.v from those bytes itself,
3. compiles the base Contract.v files, and a generated Headline.v that
   requires the headline to be the conjunction of the milestones,
4. compiles the submission's .v files,
5. for each milestone whose theorem the proof defines, compiles a generated
   Accept<n>.v that requires the theorem to have exactly the type
   `<statement> <artifact bytes...>`, and prints its assumptions. A
   milestone without its theorem is open,
6. checks every assumption against the allowlist, using the Rocq checker's
   fully qualified names.

A checked milestone can be accepted independently. A defined theorem that
doesn't check rejects the submission.

The submission's own compiler output goes to stderr, so it can't forge the
markers this script reads from stdout. Only the generated Accept.v and the
Rocq checker write to stdout.
"""

import argparse
from datetime import date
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
MILESTONE_ID = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*(?:\.[a-z0-9]+(?:-[a-z0-9]+)*)+")
STAGES = {
    "build": "assembling the artifacts",
    "contracts": "compiling the base contracts",
    "headline": "checking that the headline statement is the conjunction of the milestones",
    "proof": "compiling the submitted proof",
    "accept": "checking that the milestone theorem has exactly the contract's type",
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
        target["milestones"] = load_milestones(trusted, name)
    known = {entry["id"] for target in config["targets"].values() for entry in target["milestones"]}
    for name, target in config["targets"].items():
        for entry in target["milestones"]:
            for required in entry["requires"]:
                if required not in known or required == entry["id"]:
                    raise Rejected(f"{name}/milestones.json: {entry['id']} requires unknown milestone {required}")
    return config


def load_milestones(trusted, name):
    """The target's milestones from the base branch, in conjunction order."""
    path = trusted / "targets" / name / "milestones.json"
    where = f"targets/{name}/milestones.json"
    try:
        milestones = json.loads(regular_file(path).read_text())["milestones"]
    except (OSError, ValueError, KeyError, TypeError) as error:
        raise Rejected(f"{where}: can't read the milestones: {error}")
    if not isinstance(milestones, list) or not milestones:
        raise Rejected(f"{where}: list at least one milestone")
    seen = set()
    for entry in milestones:
        if not isinstance(entry, dict):
            raise Rejected(f"{where}: each milestone must be an object")
        identifier = entry.get("id")
        if not isinstance(identifier, str) or not MILESTONE_ID.fullmatch(identifier) \
                or not identifier.startswith(name + "."):
            raise Rejected(f"{where}: bad milestone id {identifier!r}")
        for field in ("statement", "theorem"):
            if not isinstance(entry.get(field), str) or not IDENT.fullmatch(entry[field]):
                raise Rejected(f"{where}: bad {field} for {identifier}")
        # The headline is the conjunction of the milestones. A milestone that
        # used `accepted` itself would have to be renamed, along with its
        # proof, before a scope pull request could add a second one.
        if entry["statement"] == "accepted":
            raise Rejected(f"{where}: give {identifier} its own statement; "
                           "`accepted` is the conjunction of the milestones")
        requires = entry.setdefault("requires", [])
        if not isinstance(requires, list) or not all(isinstance(item, str) for item in requires):
            raise Rejected(f"{where}: requires must be a list of milestone ids for {identifier}")
        for key in ("id", "statement", "theorem"):
            if (key, entry[key]) in seen:
                raise Rejected(f"{where}: duplicate {key} {entry[key]}")
            seen.add((key, entry[key]))
    return milestones


def contract_module(target):
    """The module that defines the headline statement, such as Specs.RootContract."""
    return target["statement"].rsplit(".", 1)[0]


def milestone_statement(target, entry):
    return f"{contract_module(target)}.{entry['statement']}"


def load_allowlist(trusted):
    lines = (trusted / ".github" / "assumptions-allowlist.txt").read_text().splitlines()
    return [line.strip() for line in lines if line.strip() and not line.startswith("#")]


def regular_file(path):
    if path.is_symlink() or not path.is_file():
        raise Rejected(f"{path} must be a regular file")
    return path


def rocq_code(text):
    """The text with Rocq comments, which nest, and string literals blanked.
    As in Rocq, a string inside a comment can't end the comment."""
    out, depth, i, in_string = [], 0, 0, False
    while i < len(text):
        if in_string:
            if text[i] == '"':
                if text[i + 1:i + 2] == '"':  # "" is an escaped quote
                    i += 2
                    continue
                in_string = False
            i += 1
        elif text[i] == '"':
            in_string = True
            i += 1
        elif text.startswith("(*", i):
            depth += 1
            i += 2
        elif depth and text.startswith("*)", i):
            depth -= 1
            i += 2
        else:
            if not depth:
                out.append(text[i])
            i += 1
    return "".join(out)


# A proof states only milestone theorems. A theorem about a headline,
# `accepted`, would break when a scope pull request adds a milestone, and
# only a change to the proof could fix it.
HEADLINE = re.compile(r"(?<![\w'.])(?:[A-Za-z_][\w']*\.)*accepted(?![\w'])")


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
            found = HEADLINE.search(rocq_code(path.read_text()))
            if found:
                raise Rejected(f"{path}: mentions the headline {found.group(0)}; "
                               "prove each milestone's statement instead")
    return sources


def artifact_arguments(config, target):
    return " ".join(f"{config['namespace']}.ArtifactBytes.{item['name']}" for item in target["artifacts"])


def headline_file(target):
    """Requires the headline to be the conjunction of the milestone
    statements, in order, for all artifact bytes."""
    contracts = " ".join(item["module"] for item in target["contracts"])
    names = [f"b{index}" for index in range(len(target["artifacts"]))]
    binders = " ".join(f"({name} : list Byte.byte)" for name in names)
    applied = " ".join(names)
    conjunction = " /\\ ".join(f"{milestone_statement(target, entry)} {applied}" for entry in target["milestones"])
    return f"""From Stdlib Require Import List Strings.Byte.
From Specs Require {contracts}.

Definition headline_is_conjunction :
  forall {binders}, {target['statement']} {applied} <-> ({conjunction}) :=
  fun {applied} => iff_refl _.
"""


def probe_file(config, target, entry):
    """Compiles only when the proof defines the milestone's theorem."""
    return f"""From {config['namespace']} Require {target['proof']}.
Check {config['namespace']}.{target['proof']}.{entry['theorem']}.
"""


def accept_file(config, target, entry):
    namespace = config["namespace"]
    contracts = " ".join(item["module"] for item in target["contracts"])
    theorem = f"{namespace}.{target['proof']}.{entry['theorem']}"
    statement = f"{milestone_statement(target, entry)} {artifact_arguments(config, target)}"
    return f"""From Specs Require {contracts}.
From {namespace} Require ArtifactBytes {target['proof']}.

Goal True.
  let found := type of {theorem} in
  constr_eq found ({statement}).
  exact I.
Qed.

Definition accepted_proof : {statement} := {theorem}.
Print Assumptions accepted_proof.
"""


def milestone_driver(index, entry):
    """Check one milestone, or report it open when the proof doesn't define
    its theorem. The probe's output is discarded, so only the generated
    Accept<n>.v and the Rocq checker write to stdout."""
    return f"""
printf '@@ milestone %s\\n' {entry['id']}
if rocq compile -q "$@" trusted/Has{index}.v >/dev/null 2>&1; then
    printf '@@ stage accept\\n'
    printf '@@ assumptions-begin\\n'
    rocq compile -q "$@" trusted/Accept{index}.v
    printf '@@ assumptions-end\\n'
    printf '@@ stage check\\n'
    printf '@@ context-begin\\n'
    rocqchk -silent -o "$@" Trusted.Accept{index} 2>&1
    printf '@@ context-end\\n'
else
    printf '@@ open %s\\n' {entry['id']}
fi"""


def driver(config, target, capture_wasm=False):
    namespace = config["namespace"]
    milestones = "".join(milestone_driver(index, entry) for index, entry in enumerate(target["milestones"]))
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

printf '@@ stage headline\\n'
rocq compile -q "$@" trusted/Headline.v >&2

printf '@@ stage proof\\n'
rocq compile -q "$@" proof/ArtifactBytes.v >&2
for file in $(rocq dep -sort "$@" proof/*.v | tr ' ' '\\n' | grep '^proof/'); do
    if [ "$file" != proof/ArtifactBytes.v ]; then
        rocq compile -q "$@" "$file" >&2
    fi
done
{milestones}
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
    (work / "trusted" / "Headline.v").write_text(headline_file(target))
    for index, entry in enumerate(target["milestones"]):
        (work / "trusted" / f"Has{index}.v").write_text(probe_file(config, target, entry))
        (work / "trusted" / f"Accept{index}.v").write_text(accept_file(config, target, entry))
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
    """Split the driver's stdout into its marked parts. Assumption and
    checker blocks belong to the milestone named before them."""
    result = {"stage": None, "wasm_tools": None, "sha256": [], "wasm": [], "milestones": {}}
    block = None
    current = None
    lines = []
    for line in text.splitlines():
        if line.startswith("@@ "):
            marker = line[3:]
            if marker.startswith("milestone "):
                current = {"open": False, "assumptions": None, "context": None}
                result["milestones"][marker[10:]] = current
            elif marker.startswith("open ") and current is not None:
                current["open"] = True
            elif marker in ("assumptions-begin", "context-begin"):
                block, lines = marker.split("-")[0], []
            elif marker in ("assumptions-end", "context-end"):
                if current is not None:
                    current[block] = lines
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
        current = list(report["milestones"])[-1:] if report["stage"] in ("accept", "check") else []
        raise Rejected(f"Failed while {stage}" + "".join(f" for {item}" for item in current), report)
    target = config["targets"][name]
    if list(report["milestones"]) != [entry["id"] for entry in target["milestones"]]:
        raise Rejected("Incomplete milestone output in replay", report)
    report["proved"], report["open"], axioms = [], [], set()
    for identifier, result in report["milestones"].items():
        if result["open"]:
            report["open"].append(identifier)
            continue
        try:
            printed = printed_assumptions(result["assumptions"])
            result["axioms"] = check_assumptions(printed, checked_axioms(result["context"]), allowlist)
        except Rejected as error:
            raise Rejected(f"{identifier}: {error.args[0]}", report)
        report["proved"].append(identifier)
        axioms.update(result["axioms"])
    report["axioms"] = sorted(axioms)
    report["all_milestones_proved"] = not report["open"]
    return report


def required_milestones(target, obligation, base_proved):
    """Preserve existing proofs and require the named milestone when given."""
    ids = [entry["id"] for entry in target["milestones"]]
    if obligation and obligation not in ids:
        raise Rejected(f"{obligation} is not a milestone in the base branch's milestones.json. "
                       "Land its scope first.")
    return [identifier for identifier in ids if identifier == obligation or identifier in base_proved]


def check_required(report, required, *, claim=False):
    if claim and not report["proved"]:
        raise Rejected("A proof submission must prove at least one milestone", report)
    missing = [identifier for identifier in required if identifier not in report["proved"]]
    if missing:
        raise Rejected("Not proved: " + ", ".join(missing), report)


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
    manifest = {"schema_version": 2, "revision": revision, "checker_image_id": image_id, "targets": {}}
    for name, report in reports.items():
        target = config["targets"][name]
        folder = destination / name
        folder.mkdir()
        for artifact, wasm in report["checked_wasm"].items():
            (folder / f"{artifact}.wasm").write_bytes(wasm)
        manifest["targets"][name] = {
            "statement": target["statement"],
            "accepted": report["all_milestones_proved"],
            "milestones": [
                {"id": entry["id"],
                 "statement": milestone_statement(target, entry),
                 "theorem": f"{config['namespace']}.{target['proof']}.{entry['theorem']}",
                 "status": "proved" if entry["id"] in report["proved"] else "open",
                 "assumptions": report["milestones"][entry["id"]].get("axioms", []),
                 "requires": entry["requires"]}
                for entry in target["milestones"]
            ],
            "contracts": target["contracts"],
            "wasm_tools": report["wasm_tools"],
            "assumptions": report["axioms"],
            "artifacts": [
                {"name": item["name"], "source": item["wat"],
                 "file": f"{name}/{item['name']}.wasm", "sha256": digest}
                for item, (_, digest) in zip(target["artifacts"], report["sha256"])
            ],
        }
    (destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")


def summary(name, target, report, error=None):
    lines = [f"### Acceptance: {name}", ""]
    lines.append(f"Statement: `{target['statement']} ...`")
    if report and report.get("wasm_tools"):
        lines.append(f"Assembler: `{report['wasm_tools']}`")
    lines.append("")
    if report and report.get("sha256"):
        lines += ["| Artifact | SHA-256 |", "| --- | --- |"]
        lines += [f"| `{artifact}` | `{digest}` |" for artifact, digest in report["sha256"]]
        lines.append("")
    if report and "proved" in report:
        lines += ["| Milestone | Statement | Status |", "| --- | --- | --- |"]
        lines += [f"| `{entry['id']}` | `{milestone_statement(target, entry)}` | "
                  f"{'proved' if entry['id'] in report['proved'] else 'open'} |" for entry in target["milestones"]]
        lines.append("")
    if error:
        lines.append(f"**Rejected.** {error}")
    elif report["all_milestones_proved"]:
        lines.append("**All registered milestones proved.** Assumptions: " + ", ".join(f"`{axiom}`" for axiom in report["axioms"]))
    else:
        lines.append("**Checked, open milestones remain.** Assumptions: "
                     + (", ".join(f"`{axiom}`" for axiom in report["axioms"]) or "none"))
    return "\n".join(lines) + "\n"


def validate_milestone_credits(trusted, config, reports):
    path = trusted / ".github" / "milestone-credits.json"
    credits = json.loads(path.read_text())["credits"]
    if not isinstance(credits, list):
        raise Rejected("credits must be a list")
    active = {entry["id"] for target in config["targets"].values() for entry in target["milestones"]}
    proved = {identifier for report in reports.values() for identifier in report["proved"]}
    seen = set()
    total_seeds = 0
    for credit in credits:
        identifier = credit["milestone"]
        if not MILESTONE_ID.fullmatch(identifier) or identifier in seen:
            raise Rejected(f"invalid or duplicate milestone: {identifier}")
        seen.add(identifier)
        if identifier in active and identifier not in proved:
            raise Rejected(f"{identifier} has credit but its proof does not replay")
        if type(credit["pull"]) is not int or not 0 < credit["pull"] < 2**53:
            raise Rejected(f"{identifier} needs a positive pull request number")
        if not re.fullmatch(r"[a-f0-9]{40}", credit["revision"]):
            raise Rejected(f"{identifier} needs a full proof revision")
        if date.fromisoformat(credit["acceptedAt"]).isoformat() != credit["acceptedAt"]:
            raise Rejected(f"{identifier} needs an ISO acceptance date")
        authors = credit["contributors"]
        if not isinstance(authors, list) or not authors:
            raise Rejected(f"{identifier} needs at least one contributor")
        handles = set()
        for author in authors:
            handle = author["handle"].lower()
            if not re.fullmatch(r"[a-z0-9](?:[a-z0-9-]{0,37}[a-z0-9])?", handle) or handle in handles:
                raise Rejected(f"{identifier} has an invalid or duplicate GitHub handle")
            handles.add(handle)
            seeds = author["seeds"]
            if type(seeds) is not int or seeds < 0 or total_seeds + seeds >= 2**53:
                raise Rejected(f"{identifier} has an invalid seed award")
            total_seeds += seeds
            for field in ("agent", "model"):
                if field in author and (not isinstance(author[field], str) or len(author[field]) > 80):
                    raise Rejected(f"{identifier} has an invalid {field}")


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
    parser.add_argument("--require", choices=["checked", "claim"], default="checked",
                        help="checked: every milestone the proof defines must check (default). "
                        "claim: require at least one checked milestone, the named milestone "
                        "when supplied, and every milestone the trusted tree proves")
    parser.add_argument("--obligation", default="", help="the milestone a proof pull request claims")
    args = parser.parse_args(argv)
    if args.require == "claim" and args.all:
        parser.error("--require claim checks one --target")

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
        target = config["targets"][name]
        try:
            required = []
            if args.require == "claim":
                try:
                    base = check_target(config, name, trusted, trusted, image, args.any_wasm_tools, allowlist)
                except Rejected as error:
                    raise Rejected(f"The base branch doesn't check: {error.args[0]}")
                print(f"{name}: base branch proves " + (", ".join(base["proved"]) or "no milestones"))
                required = required_milestones(target, args.obligation.strip(), base["proved"])
            report = check_target(config, name, trusted, submission, image, args.any_wasm_tools, allowlist,
                                  capture_wasm=bool(args.replay_bundle))
            check_required(report, required, claim=args.require == "claim")
            reports[name] = report
            if args.replay_bundle:
                report["checked_wasm"] = bundle_target(config["targets"][name], report)
        except Rejected as error:
            report = error.args[1] if len(error.args) > 1 else None
            print(f"::error::{name}: {error.args[0]}")
            write_summary(summary(name, target, report, error.args[0]))
            status = 1
            continue
        for artifact, digest in report["sha256"]:
            print(f"{name}: {artifact} sha256 {digest}")
        for identifier in report["proved"]:
            print(f"{name}: {identifier} proved with " + ", ".join(report["milestones"][identifier]["axioms"]))
        for identifier in report["open"]:
            print(f"::notice::{name}: {identifier} is open")
        print(f"{name}: {len(report['proved'])}/{len(target['milestones'])} milestones proved")
        write_summary(summary(name, target, report))
    if args.all and trusted == submission and not status:
        try:
            validate_milestone_credits(trusted, config, reports)
        except (Rejected, OSError, ValueError, TypeError, KeyError, AttributeError) as error:
            print(f"::error::Milestone credits: {error}")
            return 1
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
