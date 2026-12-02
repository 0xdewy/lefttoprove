# uniq milestone

This milestone is `uniq` with no options on stdin, built on the [root byte I/O layer](../root/README.md). `uniq.wat` imports `read_byte`, `write_byte` and `exit` from `root`, and its `_start` reports uniq's status through root's `exit`. It reuses `root.wat` and `wasi-p1.wat` from `targets/root` without changing them.

## Run uniq

With `wasm-tools` and Wasmtime on `PATH`, run from the repository root:

```sh
printf 'a\na\nb\na\n' | ./targets/uniq/run.sh
```

This prints `a`, `b` and `a` on separate lines. Replay was tested with wasm-tools 1.252.0 and Wasmtime 42.0.1. Both [reference fixtures](https://lefttoprove.com/bundles/uniq.json) match byte for byte, and so does GNU uniq 9.7 (the local build; the pinned reference is 9.11) on further cases: empty input, a final line without LF, CR before LF, bytes 0 and 255, and lines of 2^20 - 1 bytes.

## Replay the proof

Build the pinned WasmCert checkout as described in the [root README](../root/README.md#replay-the-proof), then run:

```sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/uniq/verify.sh
```

The script assembles and embeds `root.wasm` and `uniq.wasm`, compiles the contract and the proof, prints the assumptions, and checks the compiled libraries. When assembly and Rocq run separately, pass both binaries as arguments in that order.

## How uniq works

uniq keeps one line in its memory, starting at address 0. As each byte arrives, it compares it with the previous line's byte at the same place, then overwrites it. A flag records whether the current line is still a prefix of the previous one. At LF the line is a repeat when the flag is set and the lengths are equal. So uniq needs one buffer, not two, and it never reads memory it hasn't written. Memory contents at the start don't matter.

## What the proof covers

`adjacent_accepted` in [Uniq.v](Uniq.v) proves `UniqContract.adjacent root_bytes uniq_bytes`, the `uniq.adjacent` milestone, from [Contract.v](Contract.v). The binaries decode to the modules described in root’s proof and `Uniq.v`. A concrete store shows the two modules link as the contract requires. For every stdin whose lines are shorter than 2^20 bytes, the exported `uniq` function runs to completion, consumes all of stdin, and writes exactly `uniq_output stdin` through `root.write_byte`.

The loop invariant says the buffer holds the current line, and past it the rest of the previous line, and that the flag is `prefixb` of the two. Reads and writes go through root to the host adapters, as the contract's host model allows. Stores into uniq's memory keep the host ready, and adapter calls leave that memory alone. Write errors are checked by the fixtures, not by the theorem.

The loop lives in `run`, which returns uniq's status: 0 when the last read was end of input, 1 after a read error. The exported `uniq` is `call $run; drop`, and `_start` is `call $run; call $exit`. A write error calls root's `exit` with 1 from `emit`.

`exit_status_accepted` proves `uniq.exit`. The loop proof is generalised over a host whose read past the last byte answers -1, or -2 when it fails. A failed read leaves the loop like end of input, so the pending last line is still written, then `run` returns 1. `launch` from `Root.v` then shows that `_start` calls root's `exit` once with `command_status read_fails` and ends as that call ends.

`Uniq.v` is self-contained. Its step lemmas follow `targets/wc/Wc.v` and could later move to a shared `targets/root/Steps.v`. The replay reports WasmCert's upstream assumptions: classical logic, functional extensionality, and abstract SIMD functions. The proof adds no local axioms.
