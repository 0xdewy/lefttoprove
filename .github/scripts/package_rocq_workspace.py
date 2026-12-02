#!/usr/bin/env python3
"""Package the proofs from a published main replay for rocq-web using the pinned checker sources."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile
import zipfile


# Rocq-web supplies Stdlib, MathComp, Flocq and ExtLib in its hosted build.
PACKAGES = {"Wasm": "theories", "compcert": "compcert", "parseque": "parseque"}
PROJECT = """-R Wasm Wasm
-R compcert compcert
-R parseque parseque
-Q proof RootIO
-Q spec Specs
"""
EXPORT_SOURCES = r"""
lib=$(opam var lib)
cp /home/rocq/wasmcert/LICENSE.txt /tmp/wasmcert-license
cp "$lib"/../.opam-switch/sources/coq-compcert.*/LICENSE /tmp/compcert-license
cp "$lib"/../.opam-switch/sources/rocq-parseque.*/LICENSE /tmp/parseque-license
tar -chf - -C /home/rocq/wasmcert/_build/default theories \
    -C "$lib/coq/user-contrib" compcert parseque \
    -C /tmp wasmcert-license compcert-license parseque-license
"""


def dependency_sources(image):
    dependencies = {}
    with subprocess.Popen(
        ["docker", "run", "--rm", "--network", "none", "--platform", "linux/amd64", image, "sh", "-ec", EXPORT_SOURCES],
        stdout=subprocess.PIPE,
    ) as process:
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            for item in archive:
                if item.isfile() and (Path(item.name).suffix in {".v", ".glob"} or item.name.endswith("-license")):
                    dependencies[item.name] = archive.extractfile(item).read()
        if process.wait():
            raise RuntimeError("Unable to read the checker sources")
    return dependencies


def source_closure(dependencies):
    pending = [
        "Wasm." + path.removeprefix("theories/").removesuffix(".glob").replace("/", ".")
        for path in dependencies if path.startswith("theories/") and path.endswith(".glob")
    ]
    sources = {}
    seen = set()
    while pending:
        module = pending.pop()
        namespace, _, name = module.partition(".")
        if namespace not in PACKAGES or module in seen:
            continue
        seen.add(module)
        relative = name.replace(".", "/")
        stem = f"{PACKAGES[namespace]}/{relative}"
        sources[f"{namespace}/{relative}.v"] = dependencies[f"{stem}.v"]
        for line in dependencies[f"{stem}.glob"].decode().splitlines():
            fields = line.split()
            if line.startswith("R") and len(fields) == 5 and fields[-1] == "lib":
                pending.append(fields[1])
    return sources


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proofs", type=Path, help="local proofs checkout")
    parser.add_argument("replay", type=Path, help="unpacked, successful main replay")
    parser.add_argument("output", type=Path)
    parser.add_argument("metadata", type=Path)
    parser.add_argument("--image", required=True, help="pinned verifier image with build sources")
    args = parser.parse_args()

    manifest_bytes = (args.replay / "manifest.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    revision = manifest["revision"]
    def git(*arguments):
        return subprocess.check_output(["git", "-C", args.proofs, *arguments])

    def source(path):
        return git("show", f"{revision}:{path}")

    registry = json.loads(source(".github/targets.json"))
    dependencies = dependency_sources(args.image)
    files = source_closure(dependencies)
    for name in ("wasmcert", "compcert", "parseque"):
        files[f"licenses/{name}.txt"] = dependencies[f"{name}-license"]
    files["licenses/lefttoprove.txt"] = source("LICENSE")

    milestones = {}
    artifacts = {}
    contracts = {}
    proofs = {}
    for target, result in manifest["targets"].items():
        checked = [entry["id"] for entry in result["milestones"] if entry["status"] == "proved"]
        if not checked:
            continue
        spec = registry["targets"][target]
        for contract in spec["contracts"]:
            contracts[contract["module"] + ".v"] = source(contract["path"])
        for path in git("ls-tree", "-r", "--name-only", revision, "--", *spec["sources"]).decode().splitlines():
            name = Path(path).name
            if not name.endswith(".v") or name in {"Contract.v", "ArtifactBytes.v"}:
                continue
            proof = source(path)
            if name in proofs and proofs[name] != proof:
                raise ValueError(f"Conflicting proof sources for {name}")
            proofs[name] = proof
        for artifact in result["artifacts"]:
            wasm = (args.replay / artifact["file"]).read_bytes()
            name = artifact["name"]
            if hashlib.sha256(wasm).hexdigest() != artifact["sha256"] or (name in artifacts and artifacts[name] != wasm):
                raise ValueError(f"Inconsistent replay bytes for {name}")
            artifacts[name] = wasm
        proof_name = f"{spec['proof']}.v"
        if proof_name not in proofs:
            raise ValueError(f"Missing proof source for {target}")
        for milestone in checked:
            milestones[milestone] = f"proof/{proof_name}"

    if not milestones:
        raise ValueError("Replay has no checked milestones")

    files.update({f"spec/{name}": text for name, text in contracts.items()})
    files.update({f"proof/{name}": text for name, text in proofs.items()})
    definitions = ["From Stdlib Require Import List Strings.Byte.", "Import ListNotations."]
    for name, wasm in sorted(artifacts.items()):
        terms = "; ".join(f"Byte.x{value:02x}" for value in wasm)
        definitions.append(f"Definition {name} : list byte := [{terms}].")
        files[f"artifacts/{name}.wasm"] = wasm
    files["proof/ArtifactBytes.v"] = ("\n".join(definitions) + "\n").encode()
    files["_RocqProject"] = PROJECT.encode()
    files["manifest.json"] = manifest_bytes

    args.output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(args.output, "w") as archive:
        for path, data in sorted(files.items()):
            archive.writestr(zipfile.ZipInfo(f"lefttoprove-workspace/{path}"), data, compress_type=zipfile.ZIP_DEFLATED)
    metadata = {
        "revision": revision,
        "proofFiles": milestones,
        "zipSha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
    }
    args.metadata.write_text(json.dumps(metadata, indent=2) + "\n")


if __name__ == "__main__":
    main()
