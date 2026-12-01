# wc

The first profile is stdin-only `wc -l -c` in the C locale, with stdin connected to a pipe. Count LF bytes and total bytes, in that order, and print them as `"%7d %7d\n"`. GNU pads to 7 columns when stdin isn't a regular file, and a Wasm command can't tell the difference, so the pipe form is the one in scope.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/wc.json)

## First milestone: counting through root

The `wc.count` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem count_accepted : WcContract.count root_bytes wc_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `wc_bytes` is the submitted `wc.wasm`. `count` is closed, and so is `accepted`, the conjunction of wc's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) defines everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `wc.wasm` exports a function `count` with no parameters that returns two `i32` values, the line count and then the byte count. It reads stdin by importing `root.read_byte`.
- **Linking.** For any instances of root and wc whose function spaces are their typed imports followed by their own decoded functions, with root's `root_host.read_byte` bound to the host adapter and wc's `root.read_byte` bound to root's export.
- **Host.** For any host in which each adapter call returns the next stdin byte or `-1` at end of input, and consumes that byte.
- **Result.** For every stdin shorter than 2^32 bytes, calling `count` returns `counts stdin`, the number of LF bytes and the number of bytes.
- **Non-vacuity.** Some store links both modules this way, with root exporting `read_byte` and wc exporting `count`. Without this, an artifact with no `count` export, or one that can't be linked, would make the statement hold trivially.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than `root.read_byte`, such as `root.write_byte` and `root_host.fail` for the command shim, are linked to functions of the declared type at otherwise unconstrained addresses, so `count` mustn't call them.
- Tables, memories and globals are arbitrary, so `count` must keep its state in locals. Byte-at-a-time counting needs nothing else.
- The bound is fixed at 2^32, the range of the unsigned `i32` results. A submission can't pick a smaller one.

Reading one byte per call through root makes every split of the input into reads the same, so the chunking obligation holds trivially for this milestone.

## Checked by fixtures, not by the theorem

- The `_start` shim that calls `count`, renders the two fields as `"%7d %7d\n"` and writes them through `root.write_byte`.
- Nothing checks read errors or the error exit yet. There's no fixture for them, and a read error traps (Wasmtime exits with 134) instead of exiting with 1. The `wc.exit` milestone (#32) scopes this.
- The Preview 1 adapter in `targets/root/wasi-p1.wat`.

The rendered output must match the pinned GNU reference on the [fixtures](https://lefttoprove.com/bundles/wc.json). Proving the rendering in Rocq is welcome, as a later milestone.

## Boundaries

The milestone proves that a returning execution exists with the right counts, under a host that always answers reads. It doesn't prove that every execution returns those counts, or anything about hosts that fail reads. Both are open for a later milestone.
