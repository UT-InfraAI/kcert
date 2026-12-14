# Common-scope readonly fusion

Catalog version 14 adds `loop.fuse_current_readonly_flat_members`. The pass takes
the two current coarsened members. It fuses their reduction loops and puts both
readonly bodies in one fresh SSA scope. This makes matching arithmetic operations
available to `floating.pack_half2`.

The existing `loop.fuse_current_readonly_members` entry is still available. Its
result keeps separate private scopes for the two members.

## Use the compiler

Start from an admitted source and a stage with two coarsened members:

```python
c.apply(c.propose("loop.fuse_current_readonly_flat_members", []))

# The first multiply pair in the AWQ fast body has strict FP16 operands.
from runtime.search.source_structure import emitted_operation_paths
site = emitted_operation_paths(c.emit(), "arith.mulf")[0]
c.apply(c.propose("floating.pack_half2", site))

# The checked coalescing walker keeps the arithmetic macro intact.
c.apply(c.propose("gpu.coalesce_workgroups", [], integers=[8]))
mlir, receipt = c.artifact()
```

A source path is a proposal. The registered arithmetic pass checks the actual
operation types, order, independence, and target support. Other kernels can have
a different operation at the first multiply path.

The complete AWQ build is available as a command:

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 \
  bench/problems/awq_gemv/optimizations/generated_fusion/build_verified.py \
  --output outputs/awq-flat-half2 --flat-scopes --pack-half2
```

The builder records each accepted pass and its construction time. It creates a
replay receipt and checks native launch resources. `--wide-groups` selects the
last coalescing factor. The compiler checks that factor against the launch
limits. The existing defaults keep the earlier fusion recipe.

## What the pass checks

The source must have the checked two-member phase used by participant coarsening.
Each member must have compatible loop controls, typed carries, and a readonly
body. The common-scope route currently accepts scalar operations, floating
operations, and loads in those bodies. A nested control operation needs a further
shared rule.

The finite plan reads both capture aliases and both output lists. It checks the
original instruction identities and creates separate lane namespaces. The first
scope's outer results must stay separate from the second scope's captured reads.
It also checks readonly effects and the exact source reconstruction.

The generated program checks the two loop-control lists. Equal controls select
the fused loop. Unequal controls run the original member computations. The
publication suffixes, barrier, and continuation keep their source order.

The normalized builder copies operand and result types, creates fresh aliases,
and interleaves both instruction chains. The prepared-stage constructor decodes
the proposed MLIR. It compares the complete decoded body with the body built by
the checked runtime plan. A mismatch refuses the request.

## Where the correctness argument comes from

Source admission supplies a complete modeled execution for each allowed caller.
The transformation then reads the actual capture values and loop results from
that execution. Successful fresh bindings also establish that each original
local result name was absent before its definition.

The shared renaming law gives both lanes their original values. A frame check
keeps each lane's names separate from the other lane's writes. The interleaving
law returns both typed result lists and unchanged memory. The sequential adapter
accounts for the first scope's outer result bindings before the second scope
starts.

The carried-loop theorem applies that result on every source iteration. It
returns the same loop result bindings and final memory. Zero iterations keep
the original initial values. Evaluation budgets occur in the prover's
interpreter; they add no native instructions.

The fusion prefix constructor keeps the exact source publication trail. The
complete-prefix launch constructor then supplies candidate admission, completion,
and final-memory refinement under arbitrary legal schedules. Actual prepared
invocations connect those laws to the compiler-owned stage. Scratch retirement
returns the same caller observations. The exact step keeps the existing
numerical history and adds zero error budget.

The packed arithmetic pass uses its typed scalar expansion as the reference.
Native emission requires the reviewed per-lane packed FP16 contract. The FP32
carries and selected FP16 output policy stay equal to the earlier stage. Native
compiler and device conformance remain explicit premises.

## File map

| Area | Main files |
| --- | --- |
| Source captures, renaming, interleaving, and loop law | [Scope proof guide](READONLY_SCOPE_FUSION.md) |
| Readonly candidate and source-derived joint | [ReadonlyScopePlanReadonly.v](../src/analyses/readonly/ReadonlyScopePlanReadonly.v), [FlatFusionJoint.v](../src/forms/fuse_readonly_flat_members/FlatFusionJoint.v) |
| Exact prefix and complete launch | [FusedReplaceableJoint.v](../src/analyses/fusion/FusedReplaceableJoint.v), [FlatFusionAdmittedPrefix.v](../src/forms/fuse_readonly_flat_members/FlatFusionAdmittedPrefix.v), [FlatFusionCompleteLaunch.v](../src/forms/fuse_readonly_flat_members/FlatFusionCompleteLaunch.v) |
| MLIR construction and finite launch checks | [FlatFusionNormalized.v](../src/forms/fuse_readonly_flat_members/FlatFusionNormalized.v), [FlatFusionLaunchChecks.v](../src/forms/fuse_readonly_flat_members/FlatFusionLaunchChecks.v) |
| Actual preparation and caller refinement | [FlatFusedOwnedPreparation.v](../src/forms/fuse_readonly_flat_members/FlatFusedOwnedPreparation.v), [FlatFusedPreparedPhase.v](../src/forms/fuse_readonly_flat_members/FlatFusedPreparedPhase.v), [FlatFusedOwnedStage.v](../src/forms/fuse_readonly_flat_members/FlatFusedOwnedStage.v) |
| Shared caller and retirement assembly | [OwnedLaunchRewrite.v](../src/framework/OwnedLaunchRewrite.v) |
| Public registration and history | [FlatFusedExecutionStep.v](../src/forms/fuse_readonly_flat_members/FlatFusedExecutionStep.v), [PassCatalog.v](../src/numerics/registry/PassCatalog.v) |
| Arithmetic macro and native lowering | [Half2 pass guide](../src/forms/floating_half2/README.md) |

Kernel authors supply source MLIR, a caller contract, and finite pass requests.
They do not supply capture, loop, or launch proof callbacks.

## Run the shared checks

```sh
make readonly-scope-combination-regression
make flat-readonly-fusion-regression
PYTHONPATH=. python3 test/compiler/test_flat_fused_members_source_api.py
```

The first target checks source captures, finite plans, and actual carried loops.
The second refreshes the small source-fixture chain and checks both fusion guard
outcomes. It also audits the new stage constructors and macro-aware coalescing.
The API tests check replay, caller domains, output budgets, half2 composition,
and refused stale or changed requests.

## AWQ result

The registered scalar and packed eight-group pipelines pass all 11 extended
caller cases. The packed pipeline takes 38.98 us on the random timing fixture.
The verified control takes 24.72 us. The common-scope pass is available for shared
compiler use, while the control remains the selected AWQ recipe. The
[measurement report](PACKED_ARITHMETIC_INTEGRATION.md) includes the matched graph,
cancellation fixture, build costs, resources, and remaining tiling and decode
work.
