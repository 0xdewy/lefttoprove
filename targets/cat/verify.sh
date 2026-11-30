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
        wasm-tools parse "$here/cat.wat" -o "$work/cat.wasm"
        ;;
    2)
        cp "$1" "$work/root.wasm"
        cp "$2" "$work/cat.wasm"
        ;;
    *)
        printf 'Usage: verify.sh [root.wasm cat.wasm]\n' >&2
        exit 2
        ;;
esac
# cat reuses the root layer and its proof without changing them.
cp "$root/Root.v" "$here/Cat.v" "$here/Contract.v" "$work/"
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
    embed cat.wasm cat_bytes
} > ArtifactBytes.v

rocq compile -q -Q . CatSpec Contract.v
rocq compile -q -R "$theories" Wasm -Q . RootIO ArtifactBytes.v
rocq compile -q -R "$theories" Wasm -Q . RootIO Root.v
rocq compile -q -R "$theories" Wasm -Q . RootIO Cat.v
"$here/../../verify" -silent -Q . CatSpec CatSpec.Contract
"$here/../../verify" -silent -R "$theories" Wasm -Q . RootIO RootIO.Cat
printf '%s\n' 'Root I/O and cat proofs checked.'
