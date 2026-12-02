# head

The first profile is stdin-only `head -n N` for bounded nonnegative `N`. Output through the Nth LF, or all input if EOF comes earlier. The GNU reference accepts `N = 0` and emits empty output. The proof concerns the emitted bytes and allows read-ahead. The first milestone reads `N` from the command line through the [root](../root/SPEC.md) interface.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/head.json)

## First milestone: the line count from argv

The `head.lines` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem lines_accepted : HeadContract.lines root_bytes head_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `head_bytes` is the submitted `head.wasm`. `lines` is closed, and so is `accepted`, the conjunction of head's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) and the root contract define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `head.wasm` exports a function `head` with no parameters that returns one `i32`: 0 on success and 1 on a usage error. It reads arguments and bytes by importing `root.arg_count`, `root.arg_byte`, `root.read_byte` and `root.write_byte`.
- **Linking.** For any instances of root and head whose function spaces are their imports followed by their own decoded functions, with root's four `root_host` imports bound to the adapter and head's `root` imports bound to root's exports. The instances must stay linked in every state where head calls root.
- **Host.** `stdin` and `stdout` are any views of the host state as byte lists, and `args` is any fixed argument list without the program name, each argument shorter than 2^32 bytes. `arg_byte` takes positions as 32-bit integers, so a command can't see past that point, and two argument lists that differ only there would need different answers. Under any invariant the host keeps between calls, each adapter read returns the next stdin byte and consumes it, or `-1` on empty stdin. Each write succeeds and appends its byte. `arg_count` and `arg_byte` answer from `args` as root's contract defines. Argument calls leave both streams alone.
- **Success.** If `line_count args` is `N` and `N < 2^31`, calling `head` from any frame returns 0 and stdout gains exactly `line_prefix N stdin`.
- **Usage errors.** If `usage_error args` holds, calling `head` returns 1 and stdout is unchanged.
- **Non-vacuity.** Some store links both modules this way, with root exporting all four operations and head exporting `head`. Without this, an artifact with no `head` export, or one that can't be linked, would make the statement hold trivially.

### The argument grammar

`line_count` accepts two forms:

- no arguments, which means 10 lines, as in GNU;
- exactly `-n` and a nonempty string of ASCII digits, read as a decimal number. Leading zeros are allowed.

`usage_error` lists argument lists that GNU head rejects with exit status 1:

- `-n` with no count;
- `-n` with an empty count;
- `-n` with a count whose first byte can't start a number. Digits, `+`, `-`, C-locale white space and GNU's size suffixes `bkKmMGTPEZYRQ` can start one;
- `-n` with a count made of digits and then a byte that is neither a digit nor a size suffix, such as `5x` or `0x10`.

Other argument lists are outside the theorem. They include `-nN`, `--lines`, file operands, signs, white space, size suffixes, `-c`, and counts of 2^31 or more, which GNU accepts and saturates. A submission may do anything with them.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than the four `root` imports, such as `root_host.fail` for the command shim, are linked to arbitrary addresses, so `head` mustn't call them.
- Tables, memories and globals are arbitrary, so `head` must keep its state in locals.
- How the host state represents stdin and stdout, and which host states are reachable, are arbitrary.

The statement allows read-ahead: it constrains stdout, not how much of stdin `head` consumes. Reading one byte per call makes every split of the input the same.

## Second milestone: exit status through root (head.exit)

head's `_start` reports its status through [root's `exit`](../root/SPEC.md) instead of importing the adapter's `fail`. The milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem exit_status_accepted : HeadContract.exit_status root_bytes head_bytes.
```

It says:

- **Interface.** `head.wasm` exports `_start`, with no parameters and no results, and imports `root.exit` as well as the four `root` byte and argument imports. It no longer needs `root_host.fail`.
- **Linking.** As for `head`, with head's `root.exit` import bound to root's `exit` export (`head_exit_imports`).
- **Host.** The same host model as `head`: reads and writes succeed, and the argument list is fixed and addressable.
- **Status.** From any ready state, for a line count in the accepted grammar below `bound`, `_start` copies `line_prefix n` of stdin and then calls root's `exit` once with status 0. For an argument list GNU rejects, it writes nothing and calls `exit` with status 1. In both cases the status is `RootContract.command_status failed`. Whatever that call does, returning with no values or trapping, `_start` ends the same way, between the same states (`exits_with_status`).
- **Non-vacuity.** Some store links both modules with all five root imports bound and `_start` exported (`head_exit_linkable`).

Together with `root.exit`, this covers the run from head's entry point to the status the host adapter receives. It requires `head.lines` and `root.exit`. Read and write failures stay outside this milestone, as they are for `head.lines`. A later milestone can extend the host model and report them with status 1, as GNU head does.

## Checked by fixtures, not by the theorem

- The `_start` shim that calls `head` and maps status 1 to the error exit through `root_host.fail`, until `head.exit` is proved. Each [fixture](fixtures.json)'s `exitStatus` is the status `_start` passes to `exit`.
- The Preview 1 adapter in `targets/root/wasi-p1.wat`, including how it passes argv.
- GNU's message on stderr for a usage error. The theorem and fixtures check only the exit status and stdout.

The [reference fixtures](fixtures.json) come from GNU head 9.7 in the C locale. They cover the success cases, the empty and unterminated inputs, no arguments, leading zeros and each usage error form. They use the same fields as the [bundle](https://lefttoprove.com/bundles/head.json).

## Boundaries

The milestone proves that returning executions exist with the right status and output, under a host that always answers reads and writes. It doesn't prove that every execution returns, or say anything about read and write errors. Both are open for a later milestone.
