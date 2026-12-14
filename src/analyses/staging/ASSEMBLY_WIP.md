Private-product source/phase assembly, work in progress
====================================================

Branch: codex/kernelbench-gemm-common-publication, after reviewed PR #313.
These declarations are not a registered optimization and carry no new native
or performance claim. #252 and #240 remain open.

Compiled source/caller bridges
-----------------------------

* RegisterProductOwnership: exact lane/member point coverage and injectivity,
  including row-major output indices, from the actual checked launch.
* DenseLaneSource: recognizes the real registered lane prefix and launch,
  derives G/T/R/C from decoded constants, and recovers executed owners/strides.
* DenseRootExecution: immutable caller facts supply actual root prefix
  execution, typed FP32 seed, K controls, and unconditional finite capacity.
  This applies to empty output callers too, without assuming a live K loop.
* DenseMemberBounds and DenseMemberPrefix: caller-derived upper bounds,
  representable private coordinates and guard updates, and bindings produced
  by the actual generated constant/multiply/add instructions.
* DensePointEvaluation: actual source For and retained Store execution, with
  exact A/B fixed-view read replay. Values are obtained from executed SSA.
* DensePointPublication: the actual retained C store preserves complete A/B
  allocations using caller separation, including arbitrary view offsets.
* DensePointDeferral and DeferredMemberStores: success-only actual input
  replay delays source point stores while retaining their order and complete
  resulting memory, including unrelated caller allocations and guards.

Next productive obligations
---------------------------

1. Project the actual completed private values onto the ordered active source
   point sequence, retaining zero-K results and inactive-slot exclusion. The
   source point producer and canonical common-loop construction are closed;
   their complete refinement assembly remains pending.
2. Couple real publication continuations to existing nested ownership/index
   proofs through ThreadFragmentContext, derive all access events and complete
   physical phase admission, and assemble actual source_step.
3. Register only after the complete source/caller/phase transport is proved;
   reconstruct with the public registry and fresh own-tree extraction/replay.
4. Check FMA and strict separate multiply/add consumers, empty/tail/cancellation
   callers, refusal paths, all original-shape outputs and complete memory.
5. Add reusable cooperative K windows with actual copy/init/publication/reuse
   barriers and exact active-K tails; preserve each output arithmetic trace.
6. Measure the whole registered operator against matched PyTorch eager and
   compile. Historical registered lanes remain about 179 ms vs 16 ms; the
   earlier 18.20 ms shared-memory prototype remains experimental/unverified.

Reviewed main #316 (276a188a) has been unioned into this checkpoint. Its
compiler, audit and runtime input hashes are identical to this increment;
source identity e0356d28 is retained by an explicit input-hash check. Historical
receipts retain their original identities.
Every native phase requires physical GPU 1 and the outer timing lock.

Further compiled assembly
-------------------------

GuardedPublicationFrame embeds actual nested publication steps and events in
saved continuations. NestedOwnership retains its existing theorem and adds a
representable-owner form for inactive private slots beyond the guard stride.

DenseMemberAdmission constructs all finite member loops from caller-derived
root/generated facts and one shared finite budget. Per-member admission
includes inactive guards and zero K, without relying on a live source output.

Two concrete contextual admission gaps were found by the actual proposal:
two-value/void conditionals were refused, and type-only K aliases erased the
index range needed by A/B reads. ContextualValueAdmission now proves general
typed branch completion; readonly checks remain separate. Same-yield aliases
reuse exact copied operand facts and real continuation steps. Their range,
raw bindings and supported types survive; both branch trees and fresh result
bindings remain checked. These shared changes require full audits and peer
review. They do not establish product source_step or a performance result.

Common/source Store assembly follow-on
-------------------------------------

Branch codex/kernelbench-gemm-common-publication follows frozen #313. Actual
outer/inner source completion now produces its ordered active point sequence.
Checked caller/root facts construct every private run, the exact ordered
product, canonical common-K SSA, its actual For result environment and an
actual thread prefix. The individual runtime budget reserves two extra steps
for constructive source/member coupling, including empty caller cases.

Real source-result capture commutes past checked index-only point setup;
complete source Store execution is retained. Actual common results feed scoped
publication while preserving/restoring the saved parent environment. The two
actual guarded Store controllers select one retained point or leave complete
memory unchanged, under explicit scope/maximum/representability premises.
Those premises still need final consumer assembly from the real caller and
existing private-member capacity checks.

The source-derived original-shape constructor accepts all 64 members of the
pinned 8205x5921x2949 source after registered lane mapping and refuses K2950 or
generated-ID capture. These are constructor checks; there is no new registered
product, physical phase or GPU/performance claim. Active-value projection,
finite publication/access invariant and complete source_step remain next.
The subsequent cooperative K windows and registered PyTorch win remain open.
