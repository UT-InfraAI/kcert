# Complete launch construction for readonly fusion

The shared fusion proof now constructs the complete candidate launch from source
admission. It covers the selected joint loop and the original-member fallback.
It also gives phase admission and exact final-memory refinement.

The compiler bridge now constructs an admitted owned stage from the actual
prepared invocation. It transfers exact caller output through scratch retirement.
The public catalog is version 12. It registers
`loop.fuse_current_readonly_members` with empty sites, integers, and strings.

Six compiler API tests pass. They check generated MLIR, replay, the original
caller domain and numerical budget, malformed requests, stale requests, and
following coalescing. Native timing is recorded in the [registered benchmark](VERIFIED_FUSION_BENCHMARK.md).
Broader caller validation is in progress. The existing
[latency report](GENERATED_FUSION_BENCHMARK.md) records experimental generated
candidates. Packed arithmetic has an approved target contract; compiler
integration is still in progress.

## Start with the admitted source

Suppose a source prefix runs two independent reductions. Each member has pure
setup, a readonly loop, and a suffix that publishes its result. The original
barrier and following region remain in place.

```text
true = 1
private member 1: setup; reduction; publication
private member 2: setup; reduction; publication
barrier
following region
```

Source admission supplies a completed execution of this prefix at each selected
participant. The decoder supplies the actual member syntax. The compiler checks
that reduction reads name caller parameters. The caller contract separates these
inputs from caller outputs. The source write-origin check identifies owned
scratch and caller destinations.

These facts keep the input bytes equal across reachable source states. The
second reduction can therefore run before the first publication.

## Construct each candidate path

The adapter reads both setup chains and loop evaluations from source completion.
The generated setup exports the required values into fresh private bindings.
Its guard compares the lower bound, upper bound, and step for both loops.

With equal controls, the joint loop runs both original bodies in private scopes.
It carries both result sets. Each publication uses the original suffix and the
matching source result values. With unequal controls, the adapter replays the
original members under the added private bindings.

Both paths restore the caller environment. They reach the same final memory as
the source members. Their write events have the same order and values. The proof
tracks physical byte ranges and access owners through these events.

## Construct the launch

The shared constructor processes participants in order. It gets the next source
completion from admission, constructs both local paths, and advances the source
to its retained barrier. The next participant starts at this updated memory.

This process builds complete source and candidate prefix plans. The plans have
the same physical owners and terminal controls. Their matching write trails
initialize the pending-publication relation. The existing scheduling proofs then
cover arbitrary candidate interleavings, barrier arrival, release, completion,
and final output.

## Files

| File | Role |
| --- | --- |
| `analyses/fusion/FusedCompleteSourcePrefix.v` | Observe source member suffixes and combined setup. |
| `analyses/fusion/FusedReplaceableJoint.v` | Construct the complete local fast and fallback paths from source execution for any readonly joint, including the fused joint itself. |
| `analyses/fusion/FusedAdmittedPrefix.v` | Derive the readonly input frame from actual source history and the caller contract. |
| `analyses/prefix/MatchedPrefixInitialization.v` | Build sequential source and candidate plans across the launch. |
| `analyses/prefix/MatchedPrefixFacts.v` and `analyses/collective/MatchedPrefixPool.v` | Derive owners, frames, terminal pools, and barrier generations. |
| `forms/fuse_readonly_members/FusedCompleteLaunch.v` | Construct launch initialization, phase admission, and exact finished-output refinement. |
| `forms/fuse_readonly_members/FusedLaunchChecks.v` | Check the finite syntax, input separation, fresh identities, and descriptor restrictions. |
| `analyses/execution/AttributedWriteFrames.v` and `analyses/rewrite/AttributedRootReplacement.v` | Connect actual attributed initialization to caller and owned bindings. |
| `forms/fuse_readonly_members/FusedOwnedLaunchPreparation.v` | Apply the finite launch checks to the actual prepared source. |
| `test/ir/FusedCompleteSourcePrefixRegression.v` | Check complete local paths for both guard outcomes. |
| `test/ir/FusedOwnedLaunchPreparationRegression.v` | Check the actual AWQ preparation and refusal for four members. |

The checkpoint adds 64 shared declarations, including 45 theorem and lemma
proofs. Four new executable examples cover both local guard outcomes and the
actual AWQ preparation. The source contract and transformation laws remain
shared compiler components.

## Use the registered pass

```python
compiler.apply(compiler.propose("gpu.coarsen_participants", [], integers=[2]))
compiler.apply(compiler.propose("loop.fuse_current_readonly_members", []))
emission, receipt = compiler.artifact()
```

The input stage must already have two checked readonly members. The pass derives
its launch evidence from the existing admitted source. The request contains
finite pass parameters. A kernel author supplies source MLIR and its caller
contract.

The bridge adds 29 shared declarations in six core modules. They connect actual
initialization, caller contracts, launch completion, scratch retirement, exact
step construction, and tracked catalog history. The registered component audit
checks these 29 entries with zero axioms. It also checks the seven catalog entries
against their existing numerical dependency sets.

Tuple-result SCF printing supports the generated export scopes and paired
carries. Readonly GPU identity queries can appear inside these scopes. The typed
decoder still checks branch outputs and scope boundaries.

The generic `analyses/prefix/CompletePrefixRewrite.v` adapter also compiles. It takes a
shared local transformation law and checked launch frames. It constructs source
and candidate prefix plans, complete launch admission, and exact final output.
These are internal pass premises. Kernel requests contain finite data.

## Remaining compiler work

The selected benchmark recipe fuses the row loops before ordered tiling. Fusion
after tiling combines the single-iteration wrappers instead of the reductions.
Packed-arithmetic integration and verified timing must use the registered path.


The registered ordered tiler currently recognizes the original parallel phase.
Its integration after coalescing and fusion needs a shared extension. The
`--tile` option in the native recipe requests that registered path and reports a
refusal if the current stage is unsupported. It does not change assurance.
