# GitHub workflow for kernel studies

Use one parent issue for each kernel optimization.
Use separate child issues for missing compiler capabilities and transformation passes.
A source-admission gap can require a new shared rule before optimization starts.
A transformation issue records the intended source-to-candidate change and its correctness theorem.

The [AWQ optimization study](AWQ_WORKFLOW.md) is an example of this breakdown, separating intake capabilities (safe shifts, integer-to-float conversion, FP16 integration, complete arithmetic output groups) from shared transformation passes ([output-group mapping](GROUPED_OUTPUT_MAPPING.md) and [adjacent FP16 packet transport](FP16_PACKET_TRANSPORT.md)).
The three intake capabilities and complete output-group observations pass shared proofs, public tests, and native checks.
[Output-group mapping](GROUPED_OUTPUT_MAPPING.md) is implemented through a shared proved pass, and measured opportunities guide subsequent pass work.

## Start a kernel issue

Use the kernel issue template and prepare a package under `bench/problems/`.
Include MLIR source, a caller contract, a witness, independent reference checks, and a runner.
Pin any external storage layout to a revision and source hash.
Record the built compiler identity and run intake before selecting passes.
Link each missing capability as a subissue.
Use GitHub's blocked-by relation to identify required work.
Keep optional performance hypotheses separate from required admission capabilities.

## Work on a shared capability

Create a branch with the `codex/` prefix.
Put semantic and admission proofs in shared compiler modules.
Use at least two distinct source bodies to establish reuse.
Tests must cover accepted input, relevant refusal paths, source execution, and fresh replay.
Run native comparisons where the change affects emitted device behavior.
Record exact source, build, and artifact identities in saved evidence.

A pull request links its issue and describes the final supported fragment.
Give the theorem name, checked premises, validation commands, and remaining limits.
Use a closing reference when the pull request completes every acceptance criterion.
Use a progress reference when another checkpoint is still required.
Merge the parent intake work before dependent compiler branches, or use a stacked pull request with an explicit base.

## Return to optimization

After a capability merges, rebuild the compiler and rerun the kernel intake.
Use admitted sources and registered passes to construct candidates.
Replay each selected artifact from the unchanged source.
Compare complete small observations before measuring performance.
Measure resident kernel event time separately from checking, compilation, host launch, and transfers.
Store the plan and evidence under the kernel package.

Shared proofs stay in compiler modules.
Kernel packages retain workload data, caller conditions, plans, measurements, and result checks.
The [extension guide](project/contributing.md) gives the compiler-engineering procedure.

## Audit proof assumptions

Run the compiler merge gate in a dedicated worktree containing the merged tree:

```sh
. <toolchain>/activate
.venv/bin/python -B scripts/merge_gate.py
```

The gate checks protected paths (`spec/`, `ci/`, `emit/`, `extract/public/`, `runtime/launch/`, `runtime/backend/`), runs the source
policy checks (no `Admitted`/`admit`, layer imports, extraction directives, no
axiom declarations), builds the complete proof library, runs the same assumption
checks on that build, and builds the native public compiler from its extraction.
Every phase runs unless `--skip` names it. The assumption checks are:

- the strict and division statements are closed under the global context;
- the numerical results have exactly their reviewed dependency sets;
- the hardware hypothesis is stated by exactly the listed theorems.

Worktrees share full proof artifacts and compiler observations keyed by their
inputs. A changed proof dependency triggers a cache miss even when its file
timestamp stays the same. Every run checks the reviewed coverage and hash pins
and applies the existing assumption validators.

`make audit` runs the audit with a checkout-local cache. `make audit-full`
compiles the reviewed audit directly. Use `scripts/merge_gate.py --compare-full`
to run the cache and direct audit on the same proof objects and require both to
pass with identical observations and reports. Use `--uncached` to rebuild all
proof objects and run the direct audit.

See [Compiler merge gate cache](MERGE_GATE_CACHE.md) for measured timings,
input coverage, and evidence.
