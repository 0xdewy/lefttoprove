# Left to Prove

Left to Prove is a project to build small Unix utilities in WebAssembly and prove what their released binaries do. Contributions pair WebAssembly text or binary code with replayable Rocq proofs. Each task defines the supported behavior and the assumptions it makes about the host.

## First task

Start with [root](targets/root/SPEC.md), a shared WASI support library for command startup, exit, and byte I/O. The [first byte I/O milestone](targets/root/README.md) proves its two core Wasm exports. A runnable stdin-only [cat](targets/cat/README.md) is built on it, with a Rocq proof of its copy loop.

## Prerequisites

| Work | What you need |
| --- | --- |
| Clone and use the scripts | Git and a POSIX shell (`sh`) |
| Run a Wasm artifact | [Wasmtime](https://docs.wasmtime.dev/cli.html) for `./run` |
| Assemble WAT to Wasm | A WAT assembler such as [wasm-tools](https://github.com/bytecodealliance/wasm-tools), when the contribution ships WAT |
| Replay proofs | [Rocq](https://rocq-prover.org/) for `./verify`, plus the pinned [WasmCert-Rocq](https://github.com/WasmCert/WasmCert-Rocq) library and its dependencies for proofs that use it |

Each implementation records the exact versions it uses. The repository scripts use the tools on your `PATH`.

## Run and verify

Run the `cat` example and replay the proofs:

```sh
printf 'hello\n' | ./targets/cat/run.sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/root/verify.sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/cat/verify.sh
```

To pick a target and replay it exactly as the pull request check does, use `./ltp`:

```sh
./ltp next
./ltp check cat              # in the published checker image, needs Docker
./ltp check cat --native     # with your local Rocq and $WASMCERT
```

See the [milestone documentation](targets/root/README.md) for the pinned WasmCert build and the proof boundary. The repository also has generic wrappers for individual Wasm artifacts and compiled Rocq libraries:

```sh
# Run a command module or component. Arguments go to Wasmtime.
./run path/to/command.wasm

# Example: compile a Rocq file and independently check the resulting library.
rocq compile -Q proof Example proof/Execution.v
./verify -Q proof Example Example.Execution
```

`./verify` checks compiled Rocq libraries. Each target's `verify.sh` should reproduce the artifact when applicable, compile its proof sources, and check the resulting libraries from a clean checkout. See [Contributing](CONTRIBUTING.md) for the proof and replay requirements, and for how claims and leases work.

## Licence

[Apache-2.0](LICENSE).
