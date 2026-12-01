#!/bin/sh
set -eu

# Usage: run.sh [-n N] < input
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

for module in ../root/root ../root/wasi-p1 head; do
    wasm-tools parse "$here/$module.wat" -o "$work/${module##*/}.wasm"
done

"$here/../../run" --preload "root_host=$work/wasi-p1.wasm" \
    --preload "root=$work/root.wasm" "$work/head.wasm" "$@"
