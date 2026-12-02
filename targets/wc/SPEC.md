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

## Second milestone: report and exit status through root (wc.exit)

wc's `_start` writes its report and then ends through [root's `exit`](../root/SPEC.md), reporting read errors with status 1 as GNU wc does. Today a read error traps and Wasmtime exits with 134. The milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem exit_status_accepted : WcContract.exit_status root_bytes wc_bytes.
```

It says:

- **Interface.** `wc.wasm` exports `_start` and imports `root.read_byte`, `root.write_byte` and `root.exit`. It no longer needs `root_host.fail`.
- **Linking.** root's `root_host.read_byte` and `root_host.write_byte` are bound to the adapter's functions (`root_io_imports`). wc's three `root` imports are bound to root's exports (`wc_exit_imports`).
- **Host** (`report_host`). Any views of the host state as stdin and stdout, and a flag `read_fails`. From a ready state, a read returns and consumes the next stdin byte. At the end of stdin it returns -1, or -2 when `read_fails` holds. A write of any byte succeeds and appends it to stdout. Write failures are outside this milestone.
- **Result** (`reports_with_status`). From any ready state whose stdin is shorter than 2^32 bytes, `_start` writes `report` of all of stdin, then calls root's `exit` once with `RootContract.command_status read_fails`. That's 0 at end of input and 1 after a read error. Whatever that call does, returning with no values or trapping, `_start` ends the same way, between the same states.
- **Report.** `report` is `"%7d %7d\n"` with the line and byte counts in unsigned decimal, each right-aligned to 7 columns and wider when it needs more digits. The rendering is now part of the theorem instead of fixture-only. The examples in [Contract.v](Contract.v) check it against the two-line fixture.
- **Non-vacuity** (`exit_linkable`). Some store links both modules as the statement assumes.

On a read error GNU wc 9.1 reports the counts of the bytes read before it, then exits with 1. With a directory as stdin it prints `      0       0` and exits with 1. The statement matches: stdin holds the bytes delivered before the failing read.

It requires `wc.count` and `root.exit`. With `root.exit`, this covers the run from wc's entry point to the status the host adapter receives.

## Checked by fixtures, not by the theorem

- Until `wc.exit` is proved: the `_start` shim that calls `count`, renders the two fields as `"%7d %7d\n"` and writes them through `root.write_byte`. A read error still traps (Wasmtime exits with 134). The [read-error fixture](fixtures.json) records the GNU behaviour `wc.exit` requires: the report, then exit status 1.
- Write errors. GNU wc exits with 1. The current shim calls `root_host.fail`.
- The Preview 1 adapter in `targets/root/wasi-p1.wat`.

The rendered output must match the pinned GNU reference on the [fixtures](https://lefttoprove.com/bundles/wc.json). `wc.exit` puts the rendering in the theorem.

## Boundaries

`wc.count` proves that a returning execution exists with the right counts, under a host that always answers reads. `wc.exit` adds a read error at the end of the delivered bytes. Neither proves that every execution ends this way, or covers write failures or a host that answers outside the model. These are open for later milestones.
