# uniq

The first profile is `uniq` with no options in the C locale, reading stdin and writing stdout. Lines are byte strings split at LF. Keep the first line of each run of equal adjacent lines, in input order, and write each kept line followed by LF. A final line without LF is still a line: it is compared without the LF and written with one, as GNU uniq does.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/uniq.json)

## First milestone: deduplicating through root

The `uniq.adjacent` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem adjacent_accepted : UniqContract.adjacent root_bytes uniq_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `uniq_bytes` is the submitted `uniq.wasm`. `adjacent` is closed, and so is `accepted`, the conjunction of uniq's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) defines everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `uniq.wasm` exports a function `uniq` with no parameters and no results. It reads stdin by importing `root.read_byte` and writes stdout by importing `root.write_byte`.
- **Linking.** For any instances of root and uniq whose function spaces are their typed imports followed by their own decoded functions, with root's `root_host.read_byte` and `root_host.write_byte` bound to the host adapters, and uniq's `root.read_byte` and `root.write_byte` bound to root's exports. Each instance's memories are its module's own memories, each at least its declared minimum size.
- **Host.** For any host in which each read adapter call returns the next stdin byte or `-1` at end of input and consumes that byte, and each write adapter call with a byte returns 0 and appends that byte to stdout. Adapter calls leave uniq's memories alone, and uniq's writes to its own memories don't disturb the host.
- **Result.** For every stdin whose lines are each shorter than 2^20 bytes, calling `uniq` returns, consumes all of stdin, and appends exactly `uniq_output stdin` to stdout.
- **Non-vacuity.** Some store links both modules this way, with root exporting `read_byte` and `write_byte` and uniq exporting `uniq`. Without this, an artifact with no `uniq` export, or one that can't be linked, would make the statement hold trivially.

`uniq_output` splits the input with `split_lines`, applies the line-level `distinct_runs`, and joins the kept lines with LF. The `Example`s in Contract.v show it rejects plausible wrong outputs: global deduplication, prefix matching, ignoring a trailing CR, and dropping a final unterminated line.

## Memory

uniq must remember the previous line, and lines can be far too long for locals. So, unlike wc, the statement pins uniq's own memories: each exists in the store and has at least the size the module declares. Their contents are arbitrary, so a proof can't rely on zeroed memory or data segments, and the statement covers repeated calls as well as the first one. The host model says adapter calls don't touch these memories, and that uniq writing them keeps the host ready. A host adapter can't name a memory uniq doesn't share with it, so both are fair.

## What the statement leaves unconstrained

A proof can't rely on these:

- Imports other than `root.read_byte` and `root.write_byte`, such as `root_host.fail` for the error exit, are linked to functions of the declared type at otherwise unconstrained addresses, so `uniq` mustn't call them on the success path.
- Tables and globals are arbitrary, and memory contents are arbitrary, as above.
- The line bound is fixed at 2^20 bytes, not counting LF. A submission can't pick a smaller one. POSIX only requires `LINE_MAX`, at least 2048. The total input is unbounded.
- Memory growth can fail in WasmCert's model, so a proof can't rely on `memory.grow`. Declare enough memory up front.

Reading and writing one byte per call through root makes every split of the input into reads, and every split of the output into writes, the same, so the chunking obligation holds trivially for this milestone.

## Checked by fixtures, not by the theorem

- The `_start` entry point that runs `uniq` as a command.
- Nothing checks read and write errors or the error exit yet. There's no fixture for them, and a read error traps (Wasmtime exits with 134) instead of exiting with 1. The `uniq.exit` milestone (#33) scopes this.
- The Preview 1 adapter in `targets/root/wasi-p1.wat`.

The output must match the pinned GNU reference on the [fixtures](https://lefttoprove.com/bundles/uniq.json).

## Boundaries

The milestone proves that a returning execution exists with the right output, under a host that always answers reads and accepts writes. It doesn't prove that every execution behaves this way, or anything about hosts that fail reads or writes, or lines of 2^20 bytes or more. These are open for a later milestone, as are options such as `-c`, `-d` and `-u`.
