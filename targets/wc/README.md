# wc line and byte count milestone

This milestone is `wc -l -c` on stdin, built on the [root byte I/O layer](../root/README.md). `wc.wat` imports `read_byte`, `write_byte` and `exit` from `root`. It reuses `root.wat` and `wasi-p1.wat` from `targets/root` without changing them.

## Run wc

With `wasm-tools` and Wasmtime on `PATH`, run from the repository root:

```sh
printf 'one\ntwo\n' | ./targets/wc/run.sh
```

This prints `      2       8`. Replay was tested with wasm-tools 1.252.0 and Wasmtime 42.0.1. The [reference fixtures](https://lefttoprove.com/bundles/wc.json) match byte for byte.

## Replay the proof

Build the pinned WasmCert checkout as described in the [root README](../root/README.md#replay-the-proof), then run:

```sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/wc/verify.sh
```

The script assembles and embeds `root.wasm` and `wc.wasm`, compiles the contract and the proof, prints the assumptions, and checks the compiled libraries. When assembly and Rocq run separately, pass both binaries as arguments in that order.

## What the proof covers

`count_accepted` in [Wc.v](Wc.v) proves `WcContract.count root_bytes wc_bytes`, the `wc.count` milestone, from [Contract.v](Contract.v). The binaries decode to the modules described in root’s proof and `Wc.v`. A concrete store shows the two modules link as the contract requires. For finite stdin shorter than 2^32 bytes under the stated host model, the exported `count` function runs to completion and returns the line and byte counts as unsigned i32 values.

Each read goes through `root.read_byte` to the adapter's `read`, as the contract's adapter hypotheses allow.

`exit_status_accepted` proves `WcContract.exit_status root_bytes wc_bytes`, the `wc.exit` milestone. For stdin shorter than 2^32 bytes, where the read after the last byte returns end of input or a read error, `_start` writes `"%7d %7d\n"` with the line and byte counts through `root.write_byte`, then calls `root.exit` with 0 at end of input or 1 after a read error, and ends however that call ends. Write failures are outside the theorem.

`Wc.v` reuses root’s decoded module and its byte-read forwarding theorem. The replay reports WasmCert's upstream assumptions: classical logic, functional extensionality, and abstract SIMD functions. The proof adds no local axioms.
