# head line-count milestone

The first `head` milestone is stdin-only `head -n N`, with the count read from argv through the [root byte I/O layer](../root/README.md). `head.wat` imports `arg_count`, `arg_byte`, `read_byte` and `write_byte` from `root`, and its `_start` reports head's status through root's `exit`. It reuses `root.wat`, `wasi-p1.wat`, `Steps.v` and `Root.v` from `targets/root` without changing them.

## Run stdin-only head

With `wasm-tools` and Wasmtime on `PATH`, run from the repository root:

```sh
printf 'a\nb\nc\n' | ./targets/head/run.sh -n 2
```

With no arguments it prints the first 10 lines. The script assembles three modules in a temporary directory and preloads the adapter and runtime before starting `head`.

## Replay the proof

Build the pinned WasmCert checkout as described in the [root README](../root/README.md#replay-the-proof), then run:

```sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/head/verify.sh
```

The script assembles and embeds `root.wasm` and `head.wasm`, compiles both contracts, the step lemmas and both proofs, prints their assumptions, and independently checks the compiled libraries. When assembly and Rocq run separately, pass both binaries as arguments in that order.

## What the proof covers

`lines_accepted` in [Head.v](Head.v) proves `HeadContract.lines`, the `head.lines` milestone, for the assembled `root.wasm` and `head.wasm`. The statement and what it pins are in the [SPEC](SPEC.md#first-milestone-the-line-count-from-argv).

`head.wat` has three internal functions:

- `$parse` returns the line count, or -1 for an argument list outside `-n DIGITS`. It checks the shape of the arguments with one expression, then reads the digits. Counts from 2^31 up saturate, and the contract says nothing about them.
- `$copy` copies stdin through the Nth LF and returns 0.
- `$head` is the export. It returns 1 when `$parse` gives -1, and otherwise calls `$copy`.

The proof checks that WasmCert decodes `head.wasm` and that the linked instance exports `head` with the right type. It uses root's forwarding lemmas for every call to `root`. The digit loop is proved by induction on the digits left, against `scan`, a word-level model of the loop. Separate lemmas show that `scan` gives the decimal value of a digit string when that value is below 2^31, and -1 when a non-digit follows the digits. The copy loop is proved by induction on stdin, and stops at the Nth LF or at EOF. Together they give `line_prefix N stdin` on stdout and status 0 for every accepted argument list, and status 1 with stdout unchanged for every usage error.

The replay uses WasmCert's experimental decoder and reports its upstream transitive assumptions, which include classical logic, functional extensionality and abstract SIMD functions. The proved bodies contain no SIMD, and the proofs introduce no local axioms.

`_start` is `call $head; call $exit`. The head.exit proof applies `launch` from `Root.v` to it, with the `head` results above, so `_start` calls root's `exit` once with status 0 or 1 and ends as that call ends. With root.exit, the machine-checked boundary reaches the status the host adapter receives.

The fixtures in [fixtures.json](fixtures.json) cover the Preview 1 adapter, which the theorems don't. Read and write errors, and proof that every execution returns, are open for a later milestone.
