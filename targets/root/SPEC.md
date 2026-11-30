# root

**Status:** Open. The [byte I/O milestone](README.md) has a checked core-Wasm proof for I/O forwarding. The stdin-only [cat milestone](../cat/README.md) is built on it.

**Target:** A small shared WASI 0.2 support library for WebAssembly commands.

## Goal

Give utilities one implementation of startup, exit, and common byte I/O. A command can prove its own behavior against the library's interfaces, then compose that proof with the library's implementation proof.

Pin a [WASI 0.2](https://wasi.dev/releases/wasi-p2) CLI interface revision. A suitable starting point is a core Wasm module with explicit host imports and a documented adapter to that interface. [WASI-libc](https://github.com/WebAssembly/wasi-libc) is a reference for the boundary between the host and guest support code.

## First profile

| Operation | Contract |
| --- | --- |
| Startup and exit | Receive the modeled ordered list of UTF-8 arguments and standard stream handles. Preserve argument order and values. Distinguish success from failure at the command boundary. State how the adapter maps these outcomes to the host. |
| Read bytes | Return at most the requested bytes in stream order. Distinguish a short read, an empty read while the stream remains open, end-of-stream, and a failure. Keep the read cursor consistent with bytes consumed. |
| Write all | For a successful call, deliver the supplied bytes once and in order under the stated stream contract. Respect write capacity. If output is unavailable, wait according to the host interface. If writing or flushing fails, return failure and state what can be guaranteed about the prefix already accepted or flushed. |
| Open a file | Open an existing regular file for reading using an explicitly supplied preopened directory. Use a restricted relative-path grammar and return modeled errors for missing files or insufficient permission. File lookup and access control follow the specified host model. |

Use byte-preserving input and output streams. Model finite inputs and bounded guest memory. For a `wasi:io` adapter, define how write permits, readiness, and flush completion map to the library contract. The [WASI stream interface](https://github.com/WebAssembly/wasi-io/blob/main/wit/streams.wit) describes those operations.

## Proof obligations

1. **Byte stream behavior.** For each input and host response sequence allowed by the contract, show that reads and writes preserve byte order across chunk boundaries. On failure, characterize any observable partial progress and show that the operation reports failure.
2. **Memory and capabilities.** Under the documented buffer and initial-state preconditions, show that guest memory accesses are in bounds, bytes outside the declared writable regions are preserved, and calls use only the handles allowed by the interface.
3. **Progress.** State the host progress assumption. For finite input and available guest resources, show termination under that assumption. Establish what remains true while a host call is pending or a stream remains unready.
4. **Execution on the artifact.** Connect the exact compiled Wasm bytes to the WasmCert instructions and operational theorem. Account for relevant exports, imports, and initial state. Describe the proof boundary around binary decoding and any host or component adapter.
5. **Composition.** Show that commands can use `root`'s contracts, as the [cat milestone](../cat/README.md) does for a no-argument, stdin-only `cat`. Derive that its successful stdout equals stdin byte for byte and that it propagates I/O failure, using the library contracts. Track what is checked at core-module and end-to-end command boundaries.

## Fixtures

Cover empty input, embedded NUL bytes, one-byte chunks, an empty read before EOF, limited or temporarily zero write capacity, and read or write failure after partial progress. Include flush failure, denied and missing file access, and the observable distinction between normal and error exits. When useful, a deliberately faulty variant can demonstrate that a claimed invariant detects a real behavioral defect.

## First formal task

The byte I/O milestone's interface is stated in [Contract.v](Contract.v): the result encoding of `read_byte` and `write_byte`, and `forwards`, which says an export returns exactly what its host import returns. `artifact_forwards_io` in [Root.v](Root.v) proves this for the assembled module. Extending the interface toward the full profile is open.

Replay the statement and its examples from the repository root using Rocq:

```sh
rocq compile -Q targets/root RootSpec targets/root/Contract.v
./verify -Q targets/root RootSpec RootSpec.Contract
```

These commands check the specification and examples. A contribution's `targets/root/verify.sh` must also check the artifact-bound implementation proof.

## Boundaries

The first profile covers this small guest API and its stated host contract. Full libc ABI compatibility, threading, subprocesses, sockets, locale handling, and verification of the WASI host are outside this task. Start with a small independently replayable obligation, then extend the proof toward the full profile.
