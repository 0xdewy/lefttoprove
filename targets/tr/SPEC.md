# tr

The first profile is `tr SET1 SET2` for equal-length, nonempty lists of literal ASCII bytes under `LC_ALL=C`, where `SET1` has no duplicates and neither operand contains set operators (`-`, `[`, `\`, `]`) or NUL. It maps each input byte in `SET1` to the byte in the corresponding position of `SET2`, leaves every other byte unchanged, preserves byte order and total length, and exits with status 0 through [root](../root/SPEC.md).

[Rocq contract](Contract.v) · [Reference fixtures](fixtures.json) · [Task bundle](https://lefttoprove.com/bundles/tr.json)

## Profile

- **Invocation.** `tr SET1 SET2`.
- **Input domain.** `args = [set1; set2]` where `set1` and `set2` are nonempty, have equal length, consist only of literal ASCII bytes (`0x01`..`0x7f` excluding `0x2d` `-`, `0x5b` `[`, `0x5c` `\`, `0x5d` `]`), and `set1` contains no duplicates (`NoDup set1`). Disallowing `-` everywhere also guarantees neither operand begins with a hyphen. Because `set1` has no duplicates among 123 allowed bytes, both operands have length at most 123. Standard input is any finite byte stream (including NUL and non-ASCII bytes).
- **Proof obligation.** Replace each byte `b` in stdin that appears at index `i` of `set1` with the byte at index `i` of `set2`. Leave every other byte unchanged. Preserve byte order and total length, consume all of stdin, and report exit status 0 through `root.exit`.
- **Excluded.** Ranges (`a-z`), character classes (`[:alpha:]`), equivalence classes, repeats, escape sequences (`\n`, `\012`), unequal set lengths, `-d`, `-s`, `-c`/`-C`, `-t`, invalid operands, I/O errors, and Unicode.

## First milestone: literal ASCII byte translation (`tr.translate`)

The `tr.translate` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem translate_accepted : TrContract.translate_stream root_bytes tr_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `tr_bytes` is the submitted `tr.wasm`. `translate_stream` is closed, and so is `accepted`, the conjunction of tr's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) and [RootContract](../root/Contract.v) define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `tr.wasm` exports `_start`, with no parameters and no results. Any `root.read_byte`, `root.write_byte`, `root.arg_count`, `root.arg_byte` or `root.exit` import it declares is bound to root's export; other imports are unconstrained, so `_start` may call only those.
- **Linking.** For any instances of root and tr whose function spaces are their imports followed by their own decoded functions, with root's four `root_host` imports (`read_byte`, `write_byte`, `arg_count`, `arg_byte`) bound to the adapter and tr's `root` imports bound to root's exports (`tr_imports`). Both instances stay linked in every ready state.
- **Host.** `stdin` and `stdout` are any views of the host state as byte lists, and `args = [set1; set2]` with `valid_sets set1 set2`. Under any invariant `ready` the host keeps between calls, each read returns the next stdin byte and consumes it (or `-1` on empty stdin), each write succeeds and appends its byte to `stdout`, and `arg_count`/`arg_byte` answer from `[set1; set2]` without modifying either stream.
- **Output and exit.** From any ready state `q`, `_start` reaches a state `mid` where `stdin` is empty and `stdout` has gained `translate set1 set2 (stdin (fst q))`, then calls `root.exit` once with status 0 (`RootContract.command_status false`). Whatever that exit call does from `mid`, returning with no values or trapping (`exit_end`), `_start` ends the same way, between the same states.
- **Non-vacuity.** Some store links both modules with root's five adapter imports bound, root exporting all five operations, and tr exporting `_start` (`tr_linkable`).

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than the five `root` imports are linked to arbitrary addresses, so `_start` must not call them.
- Tables, memories and globals are arbitrary, so `_start` must keep its state in locals.
- How the host state represents stdin and stdout, and which host states are reachable, are arbitrary.

Together with `root.io` and `root.exit`, this covers the run from `_start` to the output bytes and exit status the host adapter receives.

## Checked by fixtures, not by the theorem

- Each [fixture](fixtures.json)'s `exitStatus` is the status `_start` passes to `root.exit`, as the Preview 1 adapter reports it.
- The Preview 1 adapter in `targets/root/wasi-p1.wat`, including how it passes argv.
- Empty stderr under the reference binary.

The [reference fixtures](fixtures.json) were recorded with GNU coreutils `tr` 9.12 (`LC_ALL=C`). They cover empty input, basic translation, identity and many-to-one maps, swaps, bytes outside the sets (including NUL and `0xff`), and all 123 allowed ASCII literal bytes.

## Boundaries

The milestone proves that returning or exiting executions exist with the right output and status under a host whose reads and writes succeed. It does not prove that every execution terminates, nor cover set operators, unequal set lengths, flags (`-d`, `-s`, `-c`, `-t`), invalid operands, or I/O errors. Those are open for later milestones.
