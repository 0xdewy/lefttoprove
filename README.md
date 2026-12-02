# Left to Prove

Left to Prove is a project to build small Unix utilities in WebAssembly and prove what their released binaries do. Contributions pair WebAssembly text or binary code with replayable Rocq proofs. Each task defines the supported behavior and the assumptions it makes about the host.

## First task

Start with [root](targets/root/SPEC.md), a shared WASI support library for command startup, exit, and byte I/O. The [first byte I/O milestone](targets/root/README.md) proves its two core Wasm exports. A runnable stdin-only [cat](targets/cat/README.md) is built on it, with a Rocq proof of its copy loop.

## Prerequisites

| Work | What you need |
| --- | --- |
| Clone and use the scripts | Git and a POSIX shell (`sh`) |
| Run a Wasm artifact | [Wasmtime](https://docs.wasmtime.dev/cli.html) for `./run` |
| Assemble WAT to Wasm | A WAT assembler such as [wasm-tools](https://github.com/bytecodealliance/wasm-tools), when the contribution ships WAT |
| Replay proofs | [Rocq](https://rocq-prover.org/) for `./verify`, plus the pinned [WasmCert-Rocq](https://github.com/WasmCert/WasmCert-Rocq) library and its dependencies for proofs that use it |

Each implementation records the exact versions it uses. The repository scripts use the tools on your `PATH`.

## Run and verify

Run the `cat` example and replay the proofs:

```sh
printf 'hello\n' | ./targets/cat/run.sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/root/verify.sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/cat/verify.sh
```

To pick a target and replay it exactly as the pull request check does, use `./ltp`:

```sh
./ltp next
./ltp check cat              # in the published checker image, needs Docker
./ltp check cat --native     # with your local Rocq and $WASMCERT
```

See the [milestone documentation](targets/root/README.md) for the pinned WasmCert build and the proof boundary. The repository also has generic wrappers for individual Wasm artifacts and compiled Rocq libraries:

```sh
# Run a command module or component. Arguments go to Wasmtime.
./run path/to/command.wasm

# Example: compile a Rocq file and independently check the resulting library.
rocq compile -Q proof Example proof/Execution.v
./verify -Q proof Example Example.Execution
```

`./verify` checks compiled Rocq libraries. Each target's `verify.sh` should reproduce the artifact when applicable, compile its proof sources, and check the resulting libraries from a clean checkout. See [Contributing](CONTRIBUTING.md) for the proof and replay requirements, and for how claims and leases work.

## Mechanical acceptance

A target with a closed contract is split into milestones, listed in order in its `milestones.json`. Each milestone names a closed statement in the target's `Contract.v` and the theorem a proof gives for it, such as `io` and `io_accepted` for root. The target's headline statement, `accepted`, is the conjunction of its milestone statements in that order, and CI checks that it is. Give every milestone its own statement, even a target's only one, such as `copy` and `copy_accepted` for `cat.copy`, with `accepted` defined as that statement. A scope pull request can then add a second milestone without changing the proof of the first. The targets and their headline statements are listed in [.github/targets.json](.github/targets.json).

A milestone is proved when its theorem proves its statement about the bytes built from the submitted `.wat`. A milestone whose theorem the proof doesn't define is open. Each checked milestone can be accepted on its own. So a scope pull request can add a milestone, by defining its statement, adding it to `accepted` and registering it in `milestones.json`, without breaking `main`: the new milestone is open until a proof lands, and the proved ones keep being checked.

For a proof pull request, CI runs `verify.sh`. For a registered target it also runs the acceptance check in [.github/scripts/accept.py](.github/scripts/accept.py). The check uses the base branch's copy of itself, `targets.json`, the allowlist, and every `Contract.v` and `milestones.json`. It takes only the proof sources and `.wat` files from the pull request. It:

1. builds the artifacts with the pinned wasm-tools and writes their SHA-256 to the job summary,
2. compiles the proof against the base `Contract.v`, and checks that `accepted` is the conjunction of the milestones,
3. requires each milestone theorem the proof defines to have exactly the type `<Contract>.<statement> <bytes>`,
4. requires every assumption, by its fully qualified name from the Rocq checker, to match [.github/assumptions-allowlist.txt](.github/assumptions-allowlist.txt), and
5. requires at least one checked milestone, the milestone named on the pull request's `Obligation:` line when supplied, and every milestone the base branch already proves.

To run it locally with your own Rocq and wasm-tools:

```sh
WASMCERT=/path/to/WasmCert-Rocq python3 .github/scripts/accept.py \
  --trusted . --submission . --target cat --any-wasm-tools
```

A maintainer reviews and merges submissions after replay against current `main`. Each checked milestone can be accepted independently. The platform shows checked milestones out of the current registered milestones. Seed distribution is a separate follow-up.

## Published proof replays

[Recheck proofs](https://github.com/bloom-directory/lefttoprove/actions/workflows/recheck.yml)
uploads a `proof-replay-bundle` on `main` when every registered target passes. The
bundle contains the exact `.wasm` files the checker used. Its
`manifest.json` records the commit, checker image, contract statements,
each milestone's status and assumptions, and artifact hashes. A successful main replay also publishes the proved IDs in a public `Milestone replay` check for the exact revision. Every entry in `.github/targets.json`
is included automatically. See each target's `SPEC.md` for the scope of
its registered contract.

[Left to Prove](https://lefttoprove.com/proofs/) links to successful
main-branch replay bundles. For a fresh main-branch bundle, run
**Recheck proofs** on `main` from the repository's Actions tab.

Successful main replays also publish a public browser workspace under
`rocq-workspace-<commit>` in [GitHub Releases](https://github.com/bloom-directory/lefttoprove/releases).
The workspace contains the checked proof sources, browser dependencies, and
Rocq byte definitions generated from the replay's Wasm. Its
`workspace.json` records the revision, milestone files, and ZIP hash.

## Licence

[Apache-2.0](LICENSE).
