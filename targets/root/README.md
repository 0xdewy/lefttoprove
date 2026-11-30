# Root byte I/O

This is the first slice of the [root brief](SPEC.md). It defines two operations in a separate core Wasm module so future utilities can reuse the same imports.

| Export | Contract at the adapter boundary |
| --- | --- |
| `read_byte() -> i32` | Return a byte from 0 through 255, `-1` for end of input, or `-2` for failure. |
| `write_byte(byte: i32) -> i32` | Take one byte from 0 through 255. Return 0 after the adapter reports one byte written and 1 on failure. |

`root.wat` forwards the calls to `root_host`. It declares no memory and has no start function. The example adapter in `wasi-p1.wat` supplies blocking stdin and stdout through WASI Preview 1. It requests one byte per call, treats a successful zero-byte read as EOF, and treats any write count other than one as failure. `cat.wat` imports both `root` exports and uses the adapter's process exit on error. The same core interface can be linked to a WASI 0.2 adapter.

The byte-at-a-time choice keeps the interface and proof small. Buffered I/O, flush guarantees, and the wider WASI 0.2 profile are future work.

## Run stdin-only cat

With `wasm-tools` and Wasmtime on `PATH`, run from the repository root:

```sh
printf 'hello\n' | ./targets/root/run.sh
```

Replay was tested with wasm-tools 1.252.0 and Wasmtime 42.0.1. The script assembles three modules in a temporary directory and preloads the adapter and runtime before starting `cat`.

## Replay the proof

Use Rocq 9.0.1 and build [WasmCert-Rocq](https://github.com/WasmCert/WasmCert-Rocq) at commit `58a3d3f8b7af4dc8aa9351f254a9e672643b21f8`. Follow the upstream opam dependency setup for that revision. With the dependencies installed in the active switch, build the required library targets from the WasmCert checkout:

```sh
opam exec -- dune build theories/opsem.vo theories/binary_format_parser.vo
```

Set `WASMCERT` to that checkout and run from this repository with its Rocq tools on `PATH`. Replay uses `sh`, Git, and standard Unix tools such as `od`, `awk`, and `mktemp`. Dune is needed for the one-time WasmCert build.

```sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/root/verify.sh
```

The script assembles and embeds both `root.wasm` and `cat.wasm`, compiles the proofs, prints their assumptions, and independently checks the compiled libraries. When assembly and Rocq run separately, pass both binaries as arguments in that order.

## What the proofs cover

`artifact_forwards_io` in [Root.v](Root.v) checks that WasmCert decodes the complete assembled module to the expected imports, exports, signatures, and bodies. In WasmCert's operational semantics, given a correctly linked instance and a returning adapter invocation, it constructs a finite execution of the corresponding `root` export. The read result is unchanged. The write receives the original argument and returns the unchanged result. In each case the wrapper returns normally with the same final store and host state as the import execution.

`artifact_copy_trace` in [Cat.v](Cat.v) checks the assembled `cat.wasm` module and uses `artifact_forwards_io` for every call to `root`. It constructs a finite execution of the exported `copy` loop for each modeled I/O trace. At EOF, the loop returns 0 and appends the original input to stdout in order. On a modeled read or write failure, it returns 1 and appends the prefix written before the failure. The error model preserves stdin on a failed read and assumes that a failed one-byte write appends nothing. `artifact_copies_finite_stdin` derives a successful trace for any finite input when each read and write can complete successfully.

The model takes the link bindings and individual adapter transitions as hypotheses. The replay uses WasmCert's experimental decoder and reports its upstream transitive assumptions, which include classical logic, functional extensionality, and abstract SIMD functions. The proved bodies contain no SIMD, and the proofs introduce no local axioms.

The Wasmtime checks cover the Preview 1 adapter, binary input, EOF, and injected read and write errors. The machine-checked boundary ends at `copy`'s returned status. The `_start` shim's mapping to process exit and the Preview 1 adapter's host behavior are tested. The full WASI 0.2 profile is still open.
