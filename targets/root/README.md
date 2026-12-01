# root byte I/O, arguments and exit

This is the first slice of the [root brief](SPEC.md). It defines five operations in a separate core Wasm module so future utilities can reuse the same imports.

| Export | Contract at the adapter boundary |
| --- | --- |
| `read_byte() -> i32` | Return a byte from 0 through 255, `-1` for end of input, or `-2` for failure. |
| `write_byte(byte: i32) -> i32` | Take one byte from 0 through 255. Return 0 after the adapter reports one byte written and 1 on failure. |
| `arg_count() -> i32` | Return the number of command-line arguments, not counting the program name. |
| `arg_byte(arg: i32, pos: i32) -> i32` | Return byte `pos` of argument `arg` as 0 through 255, or `-1` when `pos` is past the end of that argument or `arg` is past the last argument. Both are read as unsigned. Argument 0 is the first argument after the program name. |
| `exit(status: i32)` | Pass the status to the adapter unchanged, and return or trap as the adapter's call does. 0 is success and 1 the generic failure. Commands keep the status from 0 through 125. |

`root.wat` forwards the calls to `root_host`. It declares no memory and has no start function, and a command needs no shared memory to use it. The example adapter in `wasi-p1.wat` supplies blocking stdin and stdout through WASI Preview 1. It requests one byte per call, treats a successful zero-byte read as EOF, and treats any write count other than one as failure. On first use of an argument function it copies the arguments into its own memory with `args_sizes_get` and `args_get`, growing the memory if needed, and skips `argv[0]`. It caches the remaining argument lengths once, so looking up any byte takes constant time after loading. It traps if the host fails to supply the arguments. Its `exit` calls `proc_exit`, which ends the run and doesn't return. [cat](../cat/README.md) is the first command built on it. The same core interface can be linked to a WASI 0.2 adapter.

The byte-at-a-time choice keeps the interface and proof small. Dropping the program name keeps command contracts independent of how the host names the module. Buffered I/O, flush guarantees, and the wider WASI 0.2 profile are future work.

## Replay the proof

Use Rocq 9.0.1 and build [WasmCert-Rocq](https://github.com/WasmCert/WasmCert-Rocq) at commit `58a3d3f8b7af4dc8aa9351f254a9e672643b21f8`. Follow the upstream opam dependency setup for that revision. With the dependencies installed in the active switch, build the required library targets from the WasmCert checkout:

```sh
opam exec -- dune build theories/opsem.vo theories/binary_format_parser.vo
```

Set `WASMCERT` to that checkout and run from this repository with its Rocq tools on `PATH`. Replay uses `sh`, Git, and standard Unix tools such as `od`, `awk`, and `mktemp`. Dune is needed for the one-time WasmCert build.

```sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/root/verify.sh
```

The script assembles and embeds `root.wasm`, compiles the contract and proof, prints the proof's assumptions, and independently checks the compiled libraries. When assembly and Rocq run separately, pass `root.wasm` as the argument.

## What the proof covers

`io_accepted` in [Root.v](Root.v) proves `RootContract.io`, the `root.io` milestone, for the assembled module. root's headline `RootContract.accepted` is the conjunction of its milestones in [milestones.json](milestones.json). The statement and what it pins are in the [SPEC](SPEC.md#first-milestone-byte-io-and-argument-forwarding). The proof checks that WasmCert decodes the complete module to the expected imports, exports, signatures and bodies. From the closed linking definition it derives the instance's function space and stored bodies, then builds a finite execution of each export around the adapter call. It also gives a store that links the module, for the non-vacuity conjunct. `exit_accepted` proves `RootContract.exit`, the `root.exit` milestone. `exit` passes its status to the adapter's call. When the adapter returns, `exit` returns with no values. When the adapter traps, as Preview 1's `proc_exit` does under WasmCert, the trap leaves `exit`'s label and frame (`invoke_native_trap`). Its witness binds all five adapter imports at once. Commands reuse that store: `witness_store_with` puts their own functions from `witness_next` on, and `linked_weaken` drops the import bindings a command's statement doesn't pin. Commands name root's functions through `witness_read`, `witness_adapter_read` and the other `witness_*` addresses, and their own through `witness_at k`. A command whose contract states linking differently builds root's part from `witness_split`, `witness_import_types`, `witness_import_bindings` and `witness_own_funcs`, as wc and uniq do. So a change to root's imports or exports changes only Root.v.

The replay uses WasmCert's experimental decoder and reports its upstream transitive assumptions, which include classical logic, functional extensionality and abstract SIMD functions. The proved bodies contain no SIMD, and the proofs introduce no local axioms.

## Step lemmas

[Steps.v](Steps.v) holds WasmCert execution steps that don't mention a particular module, so other targets can reuse them. `verify.sh` for root and cat compiles it before the proofs. It provides:

- `at_code`, `one_step`, `step_then` and `lift_run`, for chaining steps and running code inside a label context.
- `invoke_native`, for calling a native function with any number of parameters, locals and results, given a run of its body in a fresh frame.
- `call_import` and `prefix_call`, for a `call` with values below it and code after it.
- `local_get_step`, `local_set_step`, `relop_i32_step`, `binop_i32_step`, `br_if_true_step`, `br_if_false_step` and `drop_step`, for single instructions.

A target that uses it copies `targets/root/Steps.v` into its replay directory and compiles it in the `RootIO` namespace, as cat's `verify.sh` does.
