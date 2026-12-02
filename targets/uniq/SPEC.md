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

## Second milestone: exit status through root (uniq.exit)

uniq's `_start` writes its output and then ends through [root's `exit`](../root/SPEC.md). It reports a read error with status 1, as GNU uniq does. Today a read error traps and Wasmtime exits with 134. The milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem exit_status_accepted : UniqContract.exit_status root_bytes uniq_bytes.
```

It says:

- **Interface.** `uniq.wasm` exports `_start` and imports `root.exit` as well as `root.read_byte` and `root.write_byte`. It no longer needs `root_host.fail`.
- **Linking.** As for `uniq`, with uniq's `root.exit` import bound to root's `exit` export (`uniq_exit_imports`).
- **Host** (`failing_stdio_host`). `stdio_host` with a flag `read_fails`. At the end of stdin a read returns -1, or -2 when `read_fails` holds. Writes succeed. Write errors are outside this milestone.
- **Result** (`dedups_with_status`). From any ready state whose stdin lines are each shorter than `line_bound`, `_start` writes exactly `uniq_output` of all of stdin, then calls root's `exit` once with `RootContract.command_status read_fails`. That's 0 at end of input and 1 after a read error. Whatever that call does, returning with no values or trapping, `_start` ends the same way, between the same states.
- **Non-vacuity** (`exit_linkable`).

After a read error, the output is still `uniq_output` of the bytes delivered before it, including the pending last line. That's my reading of GNU coreutils' `check_file`, which writes the pending line before it reports the error. The [read-error fixture](fixtures.json) measures only the empty case: with a directory as stdin, GNU uniq 9.1 writes nothing and exits with 1.

It requires `uniq.adjacent` and `root.exit`.

## Checked by fixtures, not by the theorem

- The `_start` entry point that runs `uniq` as a command.
- Until `uniq.exit` is proved, a read error traps (Wasmtime exits with 134). The [read-error fixture](fixtures.json) records the exit status 1 that `uniq.exit` requires.
- Write errors. GNU uniq exits with 1. The current shim calls `root_host.fail`.
- The Preview 1 adapter in `targets/root/wasi-p1.wat`.

The output must match the pinned GNU reference on the [fixtures](https://lefttoprove.com/bundles/uniq.json).

## Boundaries

The milestone proves that a returning execution exists with the right output, under a host that always answers reads and accepts writes. It doesn't prove that every execution behaves this way, or anything about hosts that fail writes (`uniq.exit` adds a read error at the end of the delivered bytes), or lines of 2^20 bytes or more. These are open for a later milestone, as are options such as `-c`, `-d` and `-u`.
