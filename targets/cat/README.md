# cat byte-copy milestone

The first `cat` milestone is a no-argument, stdin-only copy built on the [root byte I/O layer](../root/README.md). `cat.wat` imports `read_byte`, `write_byte` and `exit` from `root`, and its `_start` reports copy's status through root's `exit`. It reuses `root.wat`, `wasi-p1.wat`, `Steps.v` and `Root.v` from `targets/root` without changing them.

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

The script assembles and embeds `root.wasm` and `cat.wasm`, compiles both contracts, the step lemmas and both proofs, prints their assumptions, and independently checks the compiled libraries. When assembly and Rocq run separately, pass both binaries as arguments in that order.

## What the proof covers

`copy_accepted` in [Cat.v](Cat.v) proves `CatContract.copy`, the `cat.copy` milestone, for the assembled `root.wasm` and `cat.wasm`. The statement and what it pins are in the [SPEC](SPEC.md#first-milestone-copying-through-root). The proof checks that WasmCert decodes `cat.wasm`, and uses root's forwarding lemmas for every call to `root`. For each host trace it constructs a finite execution of the exported `copy` loop. At EOF the loop returns 0 and appends the original input to stdout in order. On a read or write failure it returns 1 and appends the prefix written before the failure, matching `copy_spec`. For finite stdin and a host whose calls succeed, it builds such a trace, so `copy` returns 0 with all of stdin on stdout.

The replay uses WasmCert's experimental decoder and reports its upstream transitive assumptions, which include classical logic, functional extensionality and abstract SIMD functions. The proved bodies contain no SIMD, and the proofs introduce no local axioms.

`_start` is `call $copy; call $exit`. `exit_status_accepted` proves `cat.exit`: it applies `launch` from `Root.v` to `_start`, with the copy trace above, so `_start` calls root's `exit` once with `copy_spec`'s status and ends as that call ends. With root.exit, the machine-checked boundary reaches the status the host adapter receives.

The Wasmtime checks cover the Preview 1 adapter, binary input, EOF, and injected read and write errors. The Preview 1 adapter's host behaviour is tested, not proved. The buffered profile and the full WASI 0.2 profile are still open.
