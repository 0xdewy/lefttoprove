# cat

The first profile copies a finite byte stream from stdin to stdout with no arguments. Successful writes of nonempty buffers make positive progress. Prove byte-for-byte equality across read boundaries and short writes. The first milestone covers byte-at-a-time copying through the [root](../root/SPEC.md) interface and its modeled errors. It has a [checked proof](README.md).

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/cat.json)

## First milestone: copying through root

The `cat.copy` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem copy_accepted : CatContract.copy root_bytes cat_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `cat_bytes` is the submitted `cat.wasm`. `copy` is closed, and so is `accepted`, the conjunction of cat's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) and the root contract define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `cat.wasm` exports a function `copy` with no parameters that returns one `i32`: 0 after copying to end of input and 1 after a failure. It reads and writes by importing `root.read_byte` and `root.write_byte`.
- **Linking.** For any instances of root and cat whose function spaces are their imports followed by their own decoded functions, with root's `root_host` imports bound to the adapter and cat's `root` imports bound to root's exports. The instances must stay linked in every state where cat calls root.
- **Host.** `stdin` and `stdout` are any views of the host state as byte lists. Each adapter read, called from any frame, returns the encoded event and leaves stdout alone. A byte is taken from the front of stdin, end of input happens only on empty stdin, and a failed read consumes nothing. Each adapter write of byte `b` returns its encoded result, leaves stdin alone, and appends `b` to stdout on success and nothing on failure.
- **Every trace.** For every sequence of such calls, calling `copy` from any frame runs from the first state to the last and returns the status of `copy_spec`'s outcome. stdout gains exactly the bytes written, which are a prefix of stdin. After success they are all of stdin and stdin is empty.
- **Finite stdin.** For any invariant the host keeps between calls, under which reads return the next stdin byte or `-1` and writes succeed, calling `copy` returns 0, stdout gains all of stdin, and stdin ends empty.
- **Non-vacuity.** Some store links both modules this way, with root exporting `read_byte` and `write_byte` and cat exporting `copy`. Without this, an artifact with no `copy` export, or one that can't be linked, would make the statement hold trivially.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than `root.read_byte` and `root.write_byte`, such as `root_host.fail` for the command shim, are linked to arbitrary addresses, so `copy` mustn't call them.
- Tables, memories and globals are arbitrary, so `copy` must keep its state in locals.
- How the host state represents stdin and stdout, and which host states are reachable, are arbitrary.

Reading and writing one byte per call through root makes every split of the input the same, so the chunking obligation holds trivially for this milestone. Buffered copying and short writes are open.

## Second milestone: exit status through root (cat.exit)

cat's `_start` reports its outcome through [root's `exit`](../root/SPEC.md) instead of importing the adapter's `fail`. The milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem exit_status_accepted : CatContract.exit_status root_bytes cat_bytes.
```

It says:

- **Interface.** `cat.wasm` exports `_start`, with no parameters and no results, and imports `root.exit` as well as `root.read_byte` and `root.write_byte`. It no longer needs `root_host.fail`.
- **Linking.** As for `copy`, with cat's `root.exit` import bound to root's `exit` export (`cat_exit_imports`).
- **Every trace.** For every host trace that `serves` the copy (the same host model as `copy`), `_start` calls root's `exit` once, from the trace's last state, with the status of `copy_spec`'s outcome. That's 0 after end of input and 1 after a read or write failure, which is `RootContract.command_status` of whether it failed (`status_is_command_status`). Whatever that call does, returning with no values or trapping, `_start` ends the same way, between the same states (`exits_with_status`). So `_start` returns right after `exit` returns, and no code after the call can change the run's status.
- **Non-vacuity.** Some store links both modules with all three root imports bound and `_start` exported (`cat_exit_linkable`).

Together with `root.exit`, which proves that root's `exit` passes the status to the host adapter unchanged, this covers the run from cat's entry point to the status the host receives. It requires `cat.copy` and `root.exit`. The proof can follow the `copy` proof's traces: `_start` is `call copy; call exit`.

## Checked by fixtures, not by the theorem

- The `_start` shim that calls `copy` and maps a failure to the error exit through `root_host.fail`, until `cat.exit` is proved.
- How the Preview 1 adapter's `exit` reaches the process status. Statuses 0 and 1 reach Wasmtime unchanged ([root's fixtures](../root/fixtures.json)).
- The Preview 1 adapter in `targets/root/wasi-p1.wat`.
- Binary input, EOF and injected read and write errors under Wasmtime.

The [reference traces](fixtures.json) and the [fixtures](https://lefttoprove.com/bundles/cat.json) pin the expected output and exit status. Each trace's `exitStatus` is the status `_start` passes to `exit`. The process fixture with a directory as stdin, so the first read fails, exits with 1, as it does today through `fail`.

## Boundaries

The milestone proves that returning executions exist with the right status and streams. It doesn't prove that every execution returns, or say anything about a host that answers outside the modeled events. Both are open for a later milestone.
