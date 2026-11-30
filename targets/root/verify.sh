#!/bin/sh
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
: "${WASMCERT:?Set WASMCERT to the built WasmCert-Rocq checkout}"
wasmcert=$(CDPATH= cd -- "$WASMCERT" && pwd)
theories="$wasmcert/_build/default/theories"
expected=58a3d3f8b7af4dc8aa9351f254a9e672643b21f8
if [ "$(git -C "$wasmcert" rev-parse HEAD)" != "$expected" ]; then
    printf 'Expected WasmCert-Rocq revision %s\n' "$expected" >&2
    exit 1
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
case $# in
    0) wasm-tools parse "$here/root.wat" -o "$work/root.wasm" ;;
    1) cp "$1" "$work/root.wasm" ;;
    *)
        printf 'Usage: verify.sh [root.wasm]\n' >&2
        exit 2
        ;;
esac
cp "$here/Root.v" "$here/Contract.v" "$work/"
cd "$work"

embed() {
    od -An -v -tx1 "$1" > bytes.txt
    awk -v name="$2" '
        BEGIN {
            printf "Definition %s : list byte := [\n", name
        }
        {
            for (i = 1; i <= NF; i++) {
                if (seen++) printf "; "
                printf "Byte.x%s", $i
            }
            printf "\n"
        }
        END { print "]." }
    ' bytes.txt
}

{
    printf '%s\n' 'From Stdlib Require Import List Strings.Byte.' 'Import ListNotations.'
    embed root.wasm artifact_bytes
} > ArtifactBytes.v

rocq compile -q -Q . RootSpec Contract.v
rocq compile -q -R "$theories" Wasm -Q . RootIO ArtifactBytes.v
rocq compile -q -R "$theories" Wasm -Q . RootIO Root.v
"$here/../../verify" -silent -Q . RootSpec RootSpec.Contract
"$here/../../verify" -silent -R "$theories" Wasm -Q . RootIO RootIO.Root
printf '%s\n' 'Root I/O proof checked.'
