# Reuse for local GPU rewrites

A transformation starts with a local program law. The compiler must connect
that law to the current decoded program, a complete launch, and caller outputs.
The AWQ study exposed repeated work at these connections. This guide records
the cause, the shared repairs, and the remaining compiler work.

## Why the recent passes took time

The original ordered-tiling law compares an ordered source fold with full tiles
and a cleanup fold. Its first body checker accepted a straight sequence of
primitive operations. Common-scope fusion adds a capture region. That region
falls outside the first tiling check, although it can have the same local effect.

The public tiling consumer had another restriction. Its original owned-stage
adapter called `certify_parallel_phase_candidate` for the source and candidate.
It checked the `original_parallel_shape` and the original one-barrier protocol.
Fusion and participant coarsening change that program structure. The adapter
then needed a further transport argument before it can use the local tiling law.
[OwnedLocalCheck.v](../src/domains/halfdot/OwnedLocalCheck.v) contains these checks.

The two fusion implementations also had identical caller-contract extraction,
phase-certificate construction, and scratch-retirement proofs. Each implementation
carried those proofs in a separate file. They now use a shared constructor.

These were limits in the first composition interfaces. New transformation
packages should reuse the repaired interfaces. Kernel agents continue to supply
source MLIR, caller contracts, and finite requests.

## A concrete tiling example

Start with a carried loop:

```text
state = initial
for row = lane .. rows step 32:
    state = body(row, state)
```

A width of 16 gives this ordered program:

```text
groups = rows / 512
state = initial
for group = 0 .. groups:
    for offset = 0 .. 16:
        row = lane + group * 512 + offset * 32
        state = body(row, state)
for row = lane + groups * 512 .. rows step 32:
    state = body(row, state)
```

The lane must be between zero and 31. Source ranges must also keep generated
indices within the signed target range. The compiler checks these premises.
The candidate visits the source rows in the same order and keeps the carried
values. Floating-point addition keeps its source order. The step adds zero to
the numerical error recipe.

The body can contain a capture region, a conditional, or another bounded loop
when the required body and admission checks succeed. The body can carry raw
floating-point values. Loads still use the actual memory and descriptors.

## Shared execution transport

[StructuredFuelTransport.v](../src/analyses/execution/StructuredFuelTransport.v) proves that a
successful interpreter execution returns the same result with a larger budget.
The law covers nested regions and typed carried loops. It also combines with
[BoundedSameContext.v](../src/analyses/base/BoundedSameContext.v) to allow extra fresh
bindings outside the body's checked identity range.

The budget is a prover interpreter parameter. It adds no native instructions.
The source must already return successfully. The law gives no definedness
claim for a source operation that fails its modeled checks.

The shared joint-completion law compares two successful executions of a bounded
body with different budgets and fresh outer bindings. Tiling now uses this law
for affine and cleanup callbacks. Its body checker accepts the bounded
structured form. The older straight-body callback theorem remains available.
The quotient-factoring consumer keeps its explicit flat-body check.

Joint completion states that two completed executions agree. Candidate completion
still needs a construction from source completion or an applicable admission
certificate. A public transformation must supply that obligation internally.

## Shared complete-launch assembly

[OwnedLaunchRewrite.v](../src/framework/OwnedLaunchRewrite.v) takes a compiler-internal
complete-launch law and constructs the next admitted owned stage. It handles
caller-contract extraction, phase evidence, and the caller-memory argument after
scratch retirement.

Both [ordinary fusion](../src/forms/fuse_readonly_members/FusedOwnedStage.v) and
[common-scope fusion](../src/forms/fuse_readonly_flat_members/FlatFusedOwnedStage.v) use this constructor.
The public request and receipt formats stay unchanged. The full decoded-body
checks stay in their preparation factories. Public kernel requests cannot
supply a replacement law.

[CompletePrefixRewrite.v](../src/analyses/prefix/CompletePrefixRewrite.v) supplies the shared
launch theorem for prefix changes with compatible publications and memory
frames. A transformation module must connect its actual candidate to that law.
The new stage constructor then handles the final compiler assembly.

## Prepared-prefix consumer

The compiler can now check an arbitrary current prefix before a retained barrier.
[PreparedPrefixPreparation.v](../src/framework/PreparedPrefixPreparation.v) decodes the source
and candidate separately. It checks the same barrier, suffix, parameter signature,
static scratch declarations, and entry identity bounds. It also checks direct
read views, read/write separation, write origins, and retained descriptor layouts.
A changed suffix or interface causes refusal.

[PreparedPrefixTransport.v](../src/framework/PreparedPrefixTransport.v) connects these checks
to actual prepared invocations. It proves equal initial memories and matching
thread entries. It then applies the complete-prefix launch law.
[PreparedPrefixOwnedStage.v](../src/core/PreparedPrefixOwnedStage.v) constructs the exact
compiler step and its caller-output theorem. Common-scope fusion now uses this
consumer in production. Its public request format stays the same.

The local law is a compiler implementation argument. A kernel request cannot
supply that law. A pass still has to construct it from checked syntax and facts.

## Source facts through capture scopes

A capture can export an index without changing its value:

```mlir
%captured = scf.if %truth -> index {
  scf.yield %lane : index
} else {
  scf.yield %lane : index
}
```

If the source facts give `%lane` the range zero through 31, the exported value
has that same range. A type-only fact loses this information. The tiling checker
then cannot establish its lane bound.

[ContextualExactExports.v](../src/analyses/contextual/ContextualExactExports.v) copies the actual
operand facts to fresh exported results. It checks identical branches, the typed
result operands, the readonly primitive setup, and the exact decoded body.
It supports more than one result. Invalid types, different branches, and live
result identities cause refusal.

[PreciseContextualAdmission.v](../src/analyses/admission/PreciseContextualAdmission.v) uses these
exports inside nested readonly code. Ordered tiling now uses this checker for
candidate completion. Other readonly conditionals keep their existing typed
completion rule. Empty loops keep their separate completion rule.

The finite body comparison matters for evaluation cost. An early development
version used an opaque equality proof to transport the computed result.
The first small regression then used several gigabytes and did not finish.
The factory now uses the decidable structural comparison. The capture tests
complete with this version. The semantic equality theorem stays unchanged.

## Local context composition

[CheckedPrefixReplacement.v](../src/analyses/prefix/CheckedPrefixReplacement.v) checks a local
rewrite along a source path. For each unchanged instruction before the selected
site, it derives the next source facts from an existing contextual certificate.
[ContextualSuccessfulFacts.v](../src/analyses/contextual/ContextualSuccessfulFacts.v) proves this
fact transfer from the actual successful source execution.

At the selected instruction, the checker requires the local exact law and
readonly source and candidate effects. It then composes through void conditional
scopes with the same guard. Both guard outcomes must have checked paths.
An unchanged branch or tail can contain stores. Its source completion supplies
its execution and actual write events.

For example, the checker accepts this structure when the tiling premises hold:

```text
capture lane and loop controls
if guard:
    ordered source loop       -> checked ordered tile
    unchanged publication
else:
    unchanged fallback
```

[ObservedPrefixReplacement.v](../src/analyses/correspondence/ObservedPrefixReplacement.v) proves the
composition rules. The source and candidate reach the same local environment
and memory. Their write-event lists agree. Read-event lists can differ.
The rules use actual source completion for unchanged code. They do not require
another admission derivation for an unchanged publication tail.

This first finite context checker accepts sequences and void conditional
ancestors. A selected loop body can contain bounded structured code. Rewrites
inside an enclosing carried loop need a further shared context rule.

## Registered current-stage tiling

The public tiling extension now uses the actual prepared current stage.
[PreparedPrefixEntryFacts.v](../src/forms/loop_tile_ordered/PreparedPrefixEntryFacts.v) derives facts from
the caller contract, source parameters, owned declarations, and actual initializer.
Each fact environment is attached to its physical thread context and initial
memory. This keeps a workgroup view attached to its actual owner.

[MatchedPrefixInitialization.v](../src/analyses/prefix/MatchedPrefixInitialization.v)
and [CompletePrefixRewrite.v](../src/analyses/prefix/CompletePrefixRewrite.v)
carry that context through the prefix and complete-launch rules.
Their context-independent forms are corollaries of the contextual rules.
They reuse the matching pool, publication, memory-frame, and terminal-state laws.

[PreparedPrefixFactsTransport.v](../src/forms/loop_tile_ordered/PreparedPrefixFactsTransport.v) contains
the finite constructor. It derives the initial facts and checks the local prefix
rewrite against the actual decoded bodies. The complete-launch theorem uses
successful source execution and initialized-memory transport for peer writes.
[PreparedPrefixFactsStep.v](../src/forms/loop_tile_ordered/PreparedPrefixFactsStep.v) constructs the exact
compiler step. [OrderedTileFactsCheck.v](../src/forms/loop_tile_ordered/OrderedTileFactsCheck.v) supplies
the ordered-tiling local checker. Kernel requests contain width, stride, and site
parameters. They cannot supply a proof callback.

The original protocol-specific constructor remains as a fallback for earlier
accepted source forms. The new route accepts the coalesced and common-scope fused
stages in the public regression suite. It also composes with packed arithmetic.

For a current fused row loop, the ordinary compiler API is sufficient:

```python
from runtime.search.source_structure import emitted_loop_paths

site = emitted_loop_paths(compiler.emit())[0]
compiler.apply(compiler.propose("loop.tile_ordered", site, integers=[16, 32]))
emission, receipt = compiler.artifact()
```

The compiler checks the lane range, row bound, stride, fresh identities, body,
candidate completion, source entry, and launch transport. The pass keeps the
current caller domain and adds zero to the numerical error recipe.

## Native macro copies

Tiling puts the body in the full-tile loop and the cleanup loop. A packed native
macro then has two syntactic copies. Each copy needs a distinct native helper
name. [NormalizedMacroFreshening.v](../src/analyses/rewrite/NormalizedMacroFreshening.v) assigns
new names in the full-tile copy. The cleanup copy keeps its existing names.

The shared laws show that the macro's scalar expansion and shape stay unchanged.
The tiling consumer still compares the complete decoded candidate with its
expected runtime construction. The native printer still checks unique macro
names. Neither check is bypassed. This repair adds no arithmetic or target premise.

The full AWQ recipe uses the registered pass:

```sh
python bench/problems/awq_gemv/optimizations/generated_fusion/build_verified.py \
  --output outputs/awq-tiled --flat-scopes --pack-half2 --tile
```

The selected scalar tiled AWQ recipe takes 23.04 us. Its packed counterpart
takes 23.37 us in the same run. The [benchmark report](PACKED_ARITHMETIC_INTEGRATION.md)
gives the graph, build costs, and assurance limits. Both tiled candidates pass
all 11 extended native caller cases. Earlier experimental receipts keep their
original assurance level.

## Development checks and costs

Use a component assumption audit and focused semantic checks during development.
Rebuild affected consumers after a shared theorem changes. Run the full strict
and numerical audit at the integrated pass checkpoint. Keep the last complete
audit and each later component audit identifiable in the evidence.

The previous registered AWQ packed pipeline took about 53 seconds for seven
checked pass requests. Native build, replay, and inspection took about 46 seconds.
Those measured host costs are separate from proof authoring and GPU latency.
The repository does not record a reliable percentage breakdown of authoring time.
The [benchmark report](PACKED_ARITHMETIC_INTEGRATION.md) records the measured costs.

The focused target is:

```sh
make prepared-prefix-regression
```

It checks 54 model examples and 51 component assumptions.
Run `make current-prefix-tiling-regression` to add five macro-copy examples and
31 current-stage component assumptions. The examples cover
actual preparation, captures, nested tiling, unchanged stores, and refusals.
The [prepared-prefix evidence](validation/packed_output_tiles/prepared-prefix/README.md)
records the earlier prepared-prefix checkpoint. The
[current-stage evidence](validation/packed_output_tiles/current-prefix-tiling/README.md)
records the complete registered tiling path and benchmark. The earlier
[execution-transport evidence](validation/packed_output_tiles/local-rewrite-reuse/README.md)
keeps its original counts.
