# Left to Prove

Left to Prove is a project to build small Unix utilities in WebAssembly and prove what their released binaries do. Contributions pair WebAssembly text or binary code with replayable Rocq proofs. Each task defines the supported behavior and the assumptions it makes about the host.

## First task

Start with [root](targets/root/SPEC.md), a shared WASI support library for command startup, exit, and byte I/O. The [first byte I/O milestone](targets/root/README.md) includes a runnable stdin-only `cat` and Rocq proofs for its copy loop and the two core Wasm exports it reuses.

## Prerequisites

| Work | What you need |
| --- | --- |
| Clone and use the scripts | Git and a POSIX shell (`sh`) |
| Run a Wasm artifact | [Wasmtime](https://docs.wasmtime.dev/cli.html) for `./run` |
| Assemble WAT to Wasm | A WAT assembler such as [wasm-tools](https://github.com/bytecodealliance/wasm-tools), when the contribution ships WAT |
| Replay proofs | [Rocq](https://rocq-prover.org/) for `./verify`, plus the pinned [WasmCert-Rocq](https://github.com/WasmCert/WasmCert-Rocq) library and its dependencies for proofs that use it |

Each implementation records the exact versions it uses. The repository scripts use the tools on your `PATH`.

## Run and verify

Run the `root` example and replay its proof:

```sh
printf 'hello\n' | ./targets/root/run.sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/root/verify.sh
```

See the [milestone documentation](targets/root/README.md) for the pinned WasmCert build and the proof boundary. The repository also has generic wrappers for individual Wasm artifacts and compiled Rocq libraries:

```sh
# Run a command module or component. Arguments go to Wasmtime.
./run path/to/command.wasm

# Example: compile a Rocq file and independently check the resulting library.
rocq compile -Q proof Example proof/Execution.v
./verify -Q proof Example Example.Execution
```

`./verify` checks compiled Rocq libraries. Each target's `verify.sh` should reproduce the artifact when applicable, compile its proof sources, and check the resulting libraries from a clean checkout. See [Contributing](CONTRIBUTING.md) for the proof and replay requirements.

## Licence

[Apache-2.0](LICENSE).
