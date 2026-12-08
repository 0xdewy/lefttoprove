# dirname

The first profile is `dirname NAME` for a single nonempty relative pathname with no NUL byte or leading hyphen. It strips trailing slashes, outputs `.` if no slash remains, otherwise removes the final component and strips trailing slashes from what precedes it, appends LF, and exits with status 0 through [root](../root/SPEC.md).

[Rocq contract](Contract.v) · [Reference fixtures](fixtures.json) · [Task bundle](https://lefttoprove.com/bundles/dirname.json)

## Profile

- **Invocation.** `dirname NAME`.
- **Input domain.** One nonempty relative pathname (`args = [name]`, `name` does not start with `/` or `-`, contains no NUL byte, and is shorter than 2^32 bytes for root's `arg_byte` ABI).
- **Proof obligation.** Strip trailing `/` bytes. If no `/` remains, output `.`. Otherwise remove the final component and strip trailing `/` bytes from what precedes it. Append LF (`0x0a`). Preserve stdin and report exit status 0 through `root.exit`.
- **Excluded.** Absolute paths, empty strings, options (`-z`, `--`, `--help`, `--version`), multiple or missing operands, I/O errors, and filesystem resolution.

## First milestone: relative pathname parent (`dirname.parent`)

The `dirname.parent` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem parent_accepted : DirnameContract.parent root_bytes dirname_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `dirname_bytes` is the submitted `dirname.wasm`. `parent` is closed, and so is `accepted`, the conjunction of dirname's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) and [RootContract](../root/Contract.v) define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `dirname.wasm` exports `_start`, with no parameters and no results. Any `root.write_byte`, `root.arg_count`, `root.arg_byte` or `root.exit` import it declares is bound to root's export; other imports are unconstrained, so `_start` may call only those.
- **Linking.** For any instances of root and dirname whose function spaces are their imports followed by their own decoded functions, with root's four `root_host` imports (`read_byte`, `write_byte`, `arg_count`, `arg_byte`) bound to the adapter and dirname's `root` imports bound to root's exports (`dirname_imports`). Both instances stay linked in every ready state.
- **Host.** `stdin` and `stdout` are any views of the host state as byte lists, and `args` is `[name]` with `valid_relative_name name` and `addressable [name]`. Under any invariant `ready` the host keeps between calls, each write succeeds, appends its byte to `stdout` and leaves `stdin` unchanged; `arg_count` and `arg_byte` answer from `[name]` and leave both streams unchanged.
- **Output and exit.** From any ready state `q`, `_start` reaches a state `mid` where `stdin` is unchanged and `stdout` has gained `dirname_output name`, then calls `root.exit` once with status 0 (`RootContract.command_status false`). Whatever that exit call does from `mid`, returning with no values or trapping (`exit_end`), `_start` ends the same way, between the same states.
- **Non-vacuity.** Some store links both modules with root's five adapter imports bound, root exporting `write_byte`, `arg_count`, `arg_byte` and `exit`, and dirname exporting `_start` (`dirname_linkable`).

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than the four `root` imports are linked to arbitrary addresses, so `_start` must not call them (including `root.read_byte`).
- Tables, memories and globals are arbitrary, so `_start` must keep its state in locals.
- How the host state represents stdin and stdout, and which host states are reachable, are arbitrary.

Together with `root.io` and `root.exit`, this covers the run from `_start` to the output bytes and exit status the host adapter receives.

## Checked by fixtures, not by the theorem

- Each [fixture](fixtures.json)'s `exitStatus` is the status `_start` passes to `root.exit`, as the Preview 1 adapter reports it.
- The Preview 1 adapter in `targets/root/wasi-p1.wat`, including how it passes argv.
- Empty stderr under the reference binary.

The [reference fixtures](fixtures.json) were recorded with GNU coreutils `dirname` 9.12 (`LC_ALL=C`). They cover single components, dot and dot-dot components, nested paths, repeated internal separators, trailing slashes, and spaces.

## Boundaries

The milestone proves that returning or exiting executions exist with the right output and status under a host whose writes succeed. It does not prove that every execution terminates, nor cover absolute paths, options, multiple or missing operands, empty arguments, or write errors. Those are open for later milestones.
