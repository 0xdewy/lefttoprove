# Contributing

Start with a task brief in `targets/`. Read the supported invocation, input domain, and host assumptions before choosing a first proof obligation. For [root](targets/root/SPEC.md), the stream operations are a useful starting point.

## Use ltp

`./ltp` at the repository root wraps the steps below. It needs `git` and `python3`, plus Docker for `check` and the [GitHub CLI](https://cli.github.com/) for `claim` and `submit`.

```sh
./ltp next              # open targets nobody has claimed, best first
./ltp claim cat         # open a draft pull request that claims cat
./ltp claim root.exit --scope   # or claim one milestone of a target
./ltp check cat         # replay targets/cat/verify.sh exactly as CI does
./ltp submit            # check, push, and mark the draft ready for review
```

`./ltp check` replays your working tree, including uncommitted and untracked files that git does not ignore, in the published checker image `ghcr.io/bloom-directory/lefttoprove-checker` with no network. It is the same image and `docker run` command that the pull request check uses. The image tag is a hash of `.github/proof-toolchain` (`./ltp image-tag`). If the tag can't be pulled, `ltp` builds the image locally, which takes 10 to 20 minutes and about 4 GB of memory for Docker. The image is linux/amd64 only, because the Rocq base image is. On Arm machines Docker runs it under emulation, which is slower.

`./ltp check --native` replays without Docker. It uses `$WASMCERT`, the `wasm-tools` on your `PATH`, and your active opam switch (or `LTP_OPAM_SWITCH`). Match the versions pinned in `.github/proof-toolchain/Dockerfile`. `ltp` warns when `wasm-tools` differs from the pin, since that can change the artifact bytes.

## Claim a target

A draft pull request with the `Target:` and `Contribution:` lines claims a target. Add an `Obligation:` line naming one of the target's milestones, such as `Obligation: root.preopens`, to claim only that milestone. Others can then work on the target's other milestones at the same time. The milestones and their IDs are listed in the target's [bundle](https://lefttoprove.com/bundles/root.json). `./ltp claim <target>` or `./ltp claim <target>.<milestone>` opens the draft for you. The [review queue](https://lefttoprove.com/review/) shows drafts, so others can see what is taken.

- **One claim per contributor per task.** Don't open a second draft for a target or milestone you already hold. Before claiming, check that nobody else holds an active claim on it (`./ltp next` does this). A claim on a whole target overlaps every milestone of it, and a claim on any milestone blocks a whole-target claim.
- **Scope a milestone before proving it.** `./ltp claim <target>.<milestone>` without `--scope` only works once the milestone has a Rocq statement in the target's contract and an entry in its `milestones.json`. Until then, claim it with `--scope`.
- **Claims expire after 7 days of silence.** Each day a workflow looks for draft `Contribution: proof` or `Contribution: scope` pull requests with no commits or comments for 7 days. It comments and adds the `claim-expired` label. It doesn't close the pull request. A new commit or comment renews the claim and removes the label.
- **An expired claim is free to take over.** Anyone may claim the target, or its milestone. `./ltp claim` notes the expired pull request it takes over. Read that pull request first and build on its work where you can.
- **Leave a handoff note when you stop.** Comment with what is done, what remains, and anything that didn't work, then close the draft. If you can't finish but want to keep going later, say so in a comment. That renews the claim.

When the work is ready, fill in the Scope and Replay sections and run `./ltp submit`.

## Open a pull request

Fork this repository, make one branch for your target, and [open a pull request](https://github.com/bloom-directory/lefttoprove/compare) against `main`. Fill in the template's two metadata lines, for example:

```text
Target: root
Contribution: proof
```

Use `Contribution: scope` when proposing or changing a target's specification. Update `SPEC.md` and, when needed, `Contract.v`, `milestones.json` or `fixtures.json`. To add a milestone, define its closed statement in `Contract.v`, add it to the conjunction in `accepted`, and register its ID, statement, theorem name and prerequisites in `milestones.json`. Give every milestone its own statement, never `accepted` itself, so the next one can be added without touching proofs. For the same reason, a proof proves only milestone statements: CI rejects a proof source that mentions any `accepted` headline, its own target's or another's, outside comments. To scope a new milestone, claim it before it is registered: `./ltp claim cat.exit --scope`. A proved milestone's statement and theorem are frozen. Recheck proofs fails a scope pull request that breaks them. To fix, restate or split a proved milestone, add a new milestone beside it, such as `cat.copy2`. Once the new one is proved, a scope pull request drops the old one from `milestones.json` and `accepted` but keeps its definition, so the old proof still compiles. A proof pull request can then delete the old theorem, and a later scope pull request the definition. Submit implementation, proof, and replay changes in a separate `proof` pull request. Keep each target submission under `targets/<catalogue-id>/`.

GitHub Actions validates the metadata and runs the target's `verify.sh` for proof submissions in the project's pinned replay environment.

For maintainers changing contracts or checker tooling across targets, use the same PR template with `Target: repository` and `Contribution: maintenance` from a branch in this repository. Maintenance must touch `.github/`, `ltp`, a target's `Contract.v`, `milestones.json` or `verify.sh`, or anything under `targets/root`, which every command compiles, so that **Recheck proofs** runs the full suite against the proposed tree. Maintainers review and merge these changes. Tests under `.github` mustn't depend on the current milestones, statements or proofs in `targets/`: contributors change those in scope and proof pull requests, which can't touch `.github`. Use fixed sample data instead, or check a rule every target must satisfy.

For a target listed in [.github/targets.json](.github/targets.json), acceptance is mechanical. For each milestone in the target's `milestones.json`, prove its theorem with exactly the contract's type, for example `Theorem io_accepted : RootContract.io root_bytes` for `root.io`, or `Theorem copy_accepted : CatContract.copy root_bytes cat_bytes` for `cat.copy`. A pull request with an `Obligation:` line must prove that milestone. A proof submission without it must prove at least one milestone. Every submission must preserve the milestones `main` proves. CI checks the proof against the base branch's `Contract.v` and `milestones.json`, builds the bytes from your `.wat` with the pinned wasm-tools, and compares every assumption with [.github/assumptions-allowlist.txt](.github/assumptions-allowlist.txt). Don't write `ArtifactBytes.v` yourself; the check generates it. The [README](README.md#mechanical-acceptance) describes the check and how to run it locally. A maintainer checks the result against current `main` and merges it.

A proof for a target without a closed contract needs review. A reviewer checks the statement, artifact binding, replay, and assumptions before acceptance. Maintainers can use the `proof-in-review` label while reviewing, and apply `proof-accepted` when merging an accepted milestone proof. Scope submissions, and changes to `.github`, always need a maintainer. The [review queue](https://lefttoprove.com/review/) reflects these GitHub states.

## Acceptance and credit

Accept each milestone after its exact artifact and theorem have been checked. Record the first acceptance in [.github/milestone-credits.json](.github/milestone-credits.json) in a maintainer PR, using the milestone ID, contribution PR number, full revision containing the checked proof, acceptance date, and the GitHub handles of the contributors. Include the agreed seed award or shares as integer amounts. Publish an amount in the task scope before offering a funded milestone. A milestone with no published award can record proof credit with zero seeds. The initial entries preserve existing evidence and do not assign retrospective seed awards.

Keep one credit record per milestone and retain it if the milestone is retired. New or replacement milestones have their own IDs and can earn their own published awards. Main's full replay checks that every credited milestone still registered as active has a proof. The `proof-accepted` PR label can mark a merged milestone proof in the review queue.

## What to submit

1. **Scope.** Name the task and describe the property in terms of observable behavior. Include the relevant inputs, outputs, exit status, and host effects. State the preconditions and the behavior outside the scope of the contribution.
2. **Implementation.** Submit human-readable WAT, the exact Wasm artifact it assembles to or a reproducible way to emit it, and the entry point being verified. For a Wasm-first submission, explain its provenance and how to inspect the relevant code. Pin the assembler, linker, or other tools that determine the output bytes.
3. **Proof.** Use Rocq source files (`.v`) and pin the version of Rocq and the revision of WasmCert-Rocq when used. Name the theorem a reviewer should inspect and document its transitive logical assumptions. A proof may depend on an explicit host model or a documented upstream assumption. A completed proof cannot depend on admitted obligations or a new axiom that asserts the result under review.
4. **Evidence.** Include small reproducible fixtures for the Wasm artifact, including edge cases and modeled errors where relevant. For compatibility with a native utility, record the reference implementation, its exact version, and the invocation. Use `LC_ALL=C` when the profile fixes the C locale. Record how to compare results when the contract leaves details such as ordering or diagnostic wording unspecified.

## Connect the proof to the artifact

A reviewer should be able to follow the exact `.wasm` bytes through decoding and selection to the code named in the main theorem.

- State the module, export or function, and the relevant initial memory, imports, and calling convention. If the theorem covers a slice of a binary, identify the slice and explain how it is selected from the artifact.
- Connect the decoded instructions and locals to the execution theorem in Rocq. If extraction, decoding, validation, linking, or export selection happens outside the theorem, say which parts the reviewer must trust. A Rocq computation using a WasmCert decoder establishes its result on those bytes. The decoder's correspondence to the WebAssembly specification is a separate question.
- State what the execution theorem proves. A postcondition for normal returns, a guarantee that every admissible execution returns, and a counterexample obtained by evaluating a specific execution are distinct results. Describe which part of the artifact each result covers.
- For components, identify the inner modules and the linked adapters. Explain how the claim connects to the outer component entry point, or identify the claim as covering the selected core modules.

## Make replay straightforward

Put the implementation, proof, and reproduction instructions beside the task brief. Use a small `verify.sh` written for POSIX `sh`. The script should:

1. Produce or select the exact artifact being checked and fail if the artifact and proof inputs disagree.
2. Compile the required proof sources with `rocq compile` and record `Print Assumptions` for the main theorem.
3. Check the compiled theorem and its dependencies with the Rocq checker, available through `./verify`. Use the same load-path mappings as the compilation step.

Use ordinary shell commands and the pinned tools required by the task. Keep installation separate from replay. Document any additional dependency and its purpose. If the command needs special runtime flags, document the `./run` invocation or supply a small task-local run script.

A partial contribution is welcome. In the pull request, list the properties that replay today and the obligations that remain open. Passing fixtures are compatibility evidence. A verified result also needs a checked theorem and a clear connection to its artifact.

## Licence

This repository is licensed under [Apache-2.0](LICENSE). By opening a pull request, you agree that your contribution is published under the same licence.
