# Source compiler workflow

A source compiler session keeps an immutable problem and an evolving candidate.
This guide follows their identities through admission, requests, emission, replay, build, and execution.
The [integer tutorial](GETTING_STARTED.md) provides the runnable starting example.

## Problem and candidate

The problem contains source bytes, normalized source, caller contract, witness, selected target, numerical metadata, and compiler identity.
The candidate contains the current normalized program, admitted stage, launch, cumulative refinement, and generation.
Generation zero represents the original admitted source.
Each accepted pass increments generation.

For the tutorial, the sequence is:

| Generation | Program | Launch |
| --- | --- | --- |
| 0 | Original serial increment | One block, one thread |
| 1 | Addition operands exchanged | One block, one thread |
| 2 | Grid-stride increment | Two blocks, eight threads each |
| 3 | Width-four grouped increment and scalar tail | Two blocks, eight threads each |

Every generation remains related to the original source under the original contract.
A candidate identity describes its exact current bindings.
[SourcePass.v](../src/framework/SourcePass.v) implements the shared record and composition.

## Intake request

The Python constructor normalizes MLIR text with the pinned parser and structural converter.
It hashes normalized data and caller data, then requests an extracted description.
The checker decodes the module, selects the kernel, validates satisfiability, and constructs total source admission.

The returned description includes target, ABI, launch dimensions, pass registry, numerical descriptor, and admission capabilities.
The adapter builds a problem identity from these fields and tool identities.
A later mutation of constructor data fails immutable-binding checks.
A changed executable also invalidates the session.

## Analysis request

A query supplies candidate identity, name, version, path, and proposed witness data.
The checker interprets the subject in the current AST and applies a sound analysis.
It returns `proved`, `violated`, `unproved`, or `stale`.

For example:

```python
# compiler is the admitted increment session from the tutorial.
result = compiler.query("memory.primitive-effect", [3, 0], "read")
assert result["status"] == "proved"
```

The path selects the actual source load.
The supplied word proposes an effect classification.
Shared checking establishes the logical fact for that instruction.
The query changes no candidate state.

## Pass request

A proposal includes current candidate identity, generation, name, version, stage, sites, and data parameters.
Application routes the request through the build-time registry.
The extension checks its premises and returns a complete source-step certificate on success.

```python
proposal = compiler.propose("loop.parallelize", [3], integers=[2, 8])
description = compiler.apply(proposal)
assert description["generation"] == 1  # Starting from generation zero.
```

This excerpt starts from an unchanged serial increment session.
If an earlier pass has already run, the generation reflects that earlier step.
A failed application leaves the Python schedule and description unchanged.
The optimizer can record the rejection and propose another current request.

## Request reconstruction

Each public request contains the immutable source, caller data, and complete pass schedule.
The extracted executable reconstructs admission and replays the schedule before performing the requested operation.
This keeps requests independently checked and binds the current candidate to its construction history.
Persistent admitted-session caching remains a future implementation change.

Repeated reconstruction contributes to host-side search cost.
Record this time separately from native kernel latency.
The [benchmark guide](BENCHMARK_GUIDE.md) defines the measurement phases.

## Emission and replay

`emit()` prints the accepted normalized candidate.
`artifact()` returns these exact bytes and a replay dictionary.
The dictionary binds problem identity, schedule, description, candidate identity, emission hash, compiler executable hash, and a record digest.

```python
emission, record = compiler.artifact()
fresh = Compiler(source, contract, witness, device=compiler.device)
assert fresh.replay(record) == emission
```

The excerpt uses constructor values from the tutorial.
Replay reconstructs every checked step and compares the reconstructed record.
It also requires exact compiler and normalization identity.
Editing emitted bytes creates an artifact outside the recorded candidate construction.
Use a registered pass request to produce another accepted candidate.

## Binary binding

Before native lowering, the build adapter obtains exact emission and replay metadata.
The pinned recipe lowers GPU MLIR through NVVM and LLVM to PTX and a cubin.
The receipt records tool identities, recipe, intermediate file hashes, binary hash, ABI, launch dimensions, and resource inspection.

The high-level builder loads the function to obtain actual limits.
It sends bound resource data to the extracted target checker.
This late binding connects the admitted source stage to an exact resource request and binary identity.
The source-step theorem itself composes before those binary receipts exist.

## Caller transport and native observations

The native wrapper validates the concrete caller, then allocates device buffers and constructs actual canonical mappings.
It checks the resulting addresses and ABI requirements before launch.
It executes the exact receipt-bound binary and reads the requested observations.

Small dense callers compare complete represented allocations.
Large compact callers can select bounded windows with an explicit finite scope.
FP32 arithmetic uses its source-derived native descriptor when supported.
[FP32 arithmetic](FP32_POINTWISE_GUIDE.md) explains the NaN comparison rule and coupling gap.

All native steps retain external correspondence premises.
[Source refinement](SOURCE_REFINEMENT_MODEL.md#external-correspondence) lists them explicitly.

## Store experiment artifacts

Keep generated MLIR, receipts, binaries, logs, and raw samples under `outputs/<experiment>/`.
Keep workload origin, source, contract, witness, plans, decisions, and summarized results under `bench/problems/<kernel>/`.
Keep benchmark packages under `bench/` and live benchmark records under `docs/results/`.
The [organization guide](ARCHITECTURE.md) gives the full layout.
