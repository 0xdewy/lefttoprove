#!/bin/sh
set -eu

if [ "$#" -ne 0 ]; then
    printf 'Usage: run.sh < input\n' >&2
    exit 2
fi

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

for module in ../root/root ../root/wasi-p1 uniq; do
    wasm-tools parse "$here/$module.wat" -o "$work/${module##*/}.wasm"
done

"$here/../../run" --preload "root_host=$work/wasi-p1.wasm" \
    --preload "root=$work/root.wasm" "$work/uniq.wasm"
