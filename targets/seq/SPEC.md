# seq

The first profile is `seq FIRST LAST` for nonnegative decimal integer operands below 2^31 with an implicit step of 1. It prints the canonical decimal representation of each integer from `FIRST` through `LAST` inclusive, one per line, prints nothing when `FIRST > LAST`, preserves stdin, and exits with status 0 through [root](../root/SPEC.md).

[Rocq contract](Contract.v) · [Reference fixtures](fixtures.json) · [Task bundle](https://lefttoprove.com/bundles/seq.json)

## Profile

- **Invocation.** `seq FIRST LAST`.
- **Input domain.** Exactly two nonempty strings of ASCII decimal digits (`0`..`9`), each shorter than 2^32 bytes (`addressable`), whose decimal values `FIRST` and `LAST` are both strictly less than `2^31`. Leading zeros are allowed.
- **Proof obligation.** Print the canonical decimal representation (no leading zeros, `0` for zero) of each integer from `FIRST` to `LAST` inclusive, each followed by LF (`0x0a`). Print nothing when `FIRST > LAST`. Preserve stdin and report exit status 0 through `root.exit`.
- **Excluded.** Single-operand (`seq LAST`) and three-operand (`seq FIRST INCREMENT LAST`) forms, negative numbers, fractions, scientific notation, `-w`, `-s`, `-f`, invalid operands, and I/O errors.

## First milestone: bounded integer sequence (`seq.range`)

The `seq.range` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem range_accepted : SeqContract.range root_bytes seq_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `seq_bytes` is the submitted `seq.wasm`. `range` is closed, and so is `accepted`, the conjunction of seq's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) and [RootContract](../root/Contract.v) define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `seq.wasm` exports `_start`, with no parameters and no results. Any `root.write_byte`, `root.arg_count`, `root.arg_byte` or `root.exit` import it declares is bound to root's export; other imports are unconstrained, so `_start` may call only those.
- **Linking.** For any instances of root and seq whose function spaces are their imports followed by their own decoded functions, with root's four `root_host` imports (`read_byte`, `write_byte`, `arg_count`, `arg_byte`) bound to the adapter and seq's `root` imports bound to root's exports (`seq_imports`). Both instances stay linked in every ready state.
- **Host.** `stdin` and `stdout` are any views of the host state as byte lists, and `args` is addressable with `range_bounds args = Some (first, last)`, `first < 2^31`, and `last < 2^31`. Under any invariant `ready` the host keeps between calls, each write succeeds, appends its byte to `stdout` and leaves `stdin` unchanged; `arg_count` and `arg_byte` answer from `args` and leave both streams unchanged.
- **Output and exit.** From any ready state `q`, `_start` reaches a state `mid` where `stdin` is unchanged and `stdout` has gained `seq_output first last`, then calls `root.exit` once with status 0 (`RootContract.command_status false`). Whatever that exit call does from `mid`, returning with no values or trapping (`exit_end`), `_start` ends the same way, between the same states.
- **Non-vacuity.** Some store links both modules with root's five adapter imports bound, root exporting `write_byte`, `arg_count`, `arg_byte` and `exit`, and seq exporting `_start` (`seq_linkable`).

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than the four `root` imports are linked to arbitrary addresses, so `_start` must not call them (including `root.read_byte`).
- Tables, memories and globals are arbitrary, so `_start` must keep its state in locals.
- How the host state represents stdin and stdout, and which host states are reachable, are arbitrary.

Together with `root.io` and `root.exit`, this covers the run from `_start` to the output bytes and exit status the host adapter receives.

## Checked by fixtures, not by the theorem

- Each [fixture](fixtures.json)'s `exitStatus` is the status `_start` passes to `root.exit`, as the Preview 1 adapter reports it.
- The Preview 1 adapter in `targets/root/wasi-p1.wat`, including how it passes argv.
- Empty stderr under the reference binary.

The [reference fixtures](fixtures.json) were recorded with GNU coreutils `seq` 9.12 (`LC_ALL=C`). They cover equal endpoints, zero, reversed bounds, leading zeros, power-of-ten boundaries, and multi-digit ranges.

## Boundaries

The milestone proves that returning or exiting executions exist with the right output and status under a host whose writes succeed. It does not prove that every execution terminates, nor cover custom steps, negative numbers, fractions, format flags, invalid operands, or write errors. Those are open for later milestones.
