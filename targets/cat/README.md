# cat byte-copy milestone

The first `cat` milestone is a no-argument, stdin-only copy built on the [root byte I/O layer](../root/README.md). `cat.wat` imports `read_byte` and `write_byte` from `root` and uses the adapter's process exit on error. It reuses `root.wat`, `wasi-p1.wat` and `Root.v` from `targets/root` without changing them.

## Run stdin-only cat

With `wasm-tools` and Wasmtime on `PATH`, run from the repository root:

```sh
printf 'hello\n' | ./targets/cat/run.sh
```

Replay was tested with wasm-tools 1.252.0 and Wasmtime 42.0.1. The script assembles three modules in a temporary directory and preloads the adapter and runtime before starting `cat`.

## Replay the proof

Build the pinned WasmCert checkout as described in the [root README](../root/README.md#replay-the-proof), then run:

```sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/cat/verify.sh
```

The script assembles and embeds `root.wasm` and `cat.wasm`, compiles the contract and both proofs, prints their assumptions, and independently checks the compiled libraries. When assembly and Rocq run separately, pass both binaries as arguments in that order.

## What the proof covers

`artifact_copy_trace` in [Cat.v](Cat.v) checks the assembled `cat.wasm` module and uses `artifact_forwards_io` for every call to `root`. It constructs a finite execution of the exported `copy` loop for each modeled I/O trace. At EOF, the loop returns 0 and appends the original input to stdout in order. On a modeled read or write failure, it returns 1 and appends the prefix written before the failure. The error model preserves stdin on a failed read and assumes that a failed one-byte write appends nothing. `artifact_copies_finite_stdin` derives a successful trace for any finite input when each read and write can complete successfully.

The milestone statement is `implements_copy` in [Contract.v](Contract.v), with [reference traces](fixtures.json). `artifact_implements_copy` proves that statement for executions witnessed by the replay model, assuming the scripted adapter can supply its individual calls for every complete trace. The per-trace theorem also establishes the exact `copy_spec` outcome directly. The broader buffered profile, `implements_identity`, is still open.

The model takes the link bindings and individual adapter transitions as hypotheses. The replay uses WasmCert's experimental decoder and reports its upstream transitive assumptions, which include classical logic, functional extensionality, and abstract SIMD functions. The proved bodies contain no SIMD, and the proofs introduce no local axioms.

The Wasmtime checks cover the Preview 1 adapter, binary input, EOF, and injected read and write errors. The machine-checked boundary ends at `copy`'s returned status. The `_start` shim's mapping to process exit and the Preview 1 adapter's host behavior are tested. The full WASI 0.2 profile is still open.
