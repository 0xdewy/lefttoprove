#!/bin/sh
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
root=$here/../root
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
    0)
        wasm-tools parse "$root/root.wat" -o "$work/root.wasm"
        wasm-tools parse "$here/uniq.wat" -o "$work/uniq.wasm"
        ;;
    2)
        cp "$1" "$work/root.wasm"
        cp "$2" "$work/uniq.wasm"
        ;;
    *)
        printf 'Usage: verify.sh [root.wasm uniq.wasm]\n' >&2
        exit 2
        ;;
esac
# Compile the shared root proof against the same embedded root bytes.
mkdir "$work/proof" "$work/spec"
cp "$root/Steps.v" "$root/root.v" "$here/Uniq.v" "$work/proof/"
cp "$here/Contract.v" "$work/spec/UniqContract.v"
cp "$root/Contract.v" "$work/spec/root_contract.v"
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
    embed root.wasm root_bytes
    embed uniq.wasm uniq_bytes
} > proof/ArtifactBytes.v

set -- -R "$theories" Wasm -Q spec Specs -Q proof root_io
rocq compile -q "$@" spec/root_contract.v
rocq compile -q "$@" spec/UniqContract.v
rocq compile -q "$@" proof/ArtifactBytes.v
rocq compile -q "$@" proof/Steps.v
rocq compile -q "$@" proof/root.v
rocq compile -q "$@" proof/Uniq.v
"$here/../../verify" -silent "$@" root_io.Uniq
printf '%s\n' 'uniq proof checked.'
