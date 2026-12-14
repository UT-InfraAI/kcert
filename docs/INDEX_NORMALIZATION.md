# Index normalization for packet groups

This chapter describes shared proof support for fresh scalar definitions and equal memory indices.
The public `index.zero.replace/v1` pass now applies source-derived zero-offset equality.
The public registry contains fourteen passes.
Shared source-fact replay, fresh binding scope, and larger execution budgets now support lane rematerialization.
The public `index.lanes.rematerialize/v1` consumer checks canonical fresh lane prefixes for packet transport ([FP16 packet transport](FP16_PACKET_TRANSPORT.md)).

## Why the indices need preparation

The AWQ schedule now has eight adjacent scale loads and eight adjacent output stores.
Its scalar indices use lane constants from the outer source scope:

```mlir
%lane0 = arith.constant 0 : index
%lane1 = arith.constant 1 : index
// Other outer definitions precede the loop.
scf.for %row = %lower to %upper step %step {
  // The source computes %base in this loop.
  %i0 = arith.addi %base, %lane0 : index
  %i1 = arith.addi %base, %lane1 : index
  // The source has indices for the other six lanes.
  %s0 = memref.load %scale[%i0] : memref<16xf16>
  %s1 = memref.load %scale[%i1] : memref<16xf16>
  // The next six loads use the same scale view.
}
```

The [FP16 packing pass](../src/forms/fp16_packet/README.md) accepts a canonical scalar expansion.
That expansion has seven fresh constants, seven fresh additions, and eight adjacent memory operations.
Its first lane uses the base directly.
Scheduling preserves operations and their operands. It can collect the memory operations, but further index preparation is required.

The normalization retains the old pure definitions and creates an adjacent fresh prefix:

```mlir
%fresh1 = arith.constant 1 : index
// Fresh constants 2 through 7 follow.
%j1 = arith.addi %base, %fresh1 : index
// Fresh additions for lanes 2 through 7 follow.
%s0 = memref.load %scale[%base] : memref<16xf16>
%s1 = memref.load %scale[%j1] : memref<16xf16>
// The next six loads use the fresh lane indices.
```

Retaining the old definitions simplifies the initial correctness proof.
Unused pure definitions can later be removed by the external lowering tools.
The checked source and original caller contract stay attached to the compiler session.

## Apply the first public consumer

The [zero-index pass](../src/forms/index_zero/README.md) replaces a rank-one memory index with the existing base of a source-defined `base + zero` value.
It retains all definitions and uses the same execution budget.

```python
compiler.apply(compiler.propose(
    "index.zero.replace", [loop_position, load_position], integers=[base_id]))
```

The consumer starts with an empty fact table.
Successful source constants establish zero facts.
Successful index additions with a tracked zero as the second operand establish live alias facts.
Each alias records two existing scalar bindings with exactly equal values.
The values can contain ordinary integer bits or poison.
Facts remain valid when fresh SSA bindings are added.
Nested loop entry therefore preserves inherited facts; facts from a loop body stay inside that body.

The path checker compares every unchanged scalar prefix instruction and enclosing loop header.
It proves exact memory-instruction execution at the selected site and complete source preservation through the enclosing loops.
The final consumer checks candidate admission under the original caller contract and composes cumulative source refinement.
Fresh replay checks the same rule.

The initial pass supports right-hand zero additions, rank-one memory operations, scalar primitive prefixes, and selected `scf.for` descent.
It rejects branch descent, an unrelated loop in the prefix, launched stages, missing live facts, and sites inside a packet or vector node.
A witness equality does not establish a source fact.
The existing operand-swap pass can prepare an addition with zero on the left.

The AWQ study uses the original sources and contracts.
It applies one scheduling batch, two zero-index replacements, and the existing grouped mapper.
The scale-load and output-store first lanes use their computed base directly.
The other seven lanes still need adjacent fresh definitions before packet formation.

## Frame all original SSA identities

An SSA environment maps an identity to a runtime binding or to an absent binding.
The binding can contain integer bits, floating bits, or a memory view.
A fresh definition changes an absent binding to a value.
The continuation must ignore that generated identity unless a separate transformation rule changes an operand.

`structured_identity_bound_check bound body` scans every identity read or defined by a structured body.
It includes:

- Scalar and floating results and operands.
- Memory views, values, and indices.
- Dynamic dimension and subview operands.
- Branch conditions, both branches, and result bindings.
- Loop bounds, induction variables, carried arguments, initial values, results, and nested bodies.
- Yield and return operands.

Static subview integers are values; they do not contribute SSA identities.
The check establishes that all source identities are less than `bound`.
It supplies a transformation premise. Source admission remains a separate obligation.

`environments_agree_below bound first second` requires exact agreement on every binding below the bound.
This includes absent bindings. A generated value must not occupy an original result identity.
Bindings at or above the bound can differ.

The shared `bounded_region_complete` theorem transports any completed source execution to the same body under such an environment.
It preserves the returned runtime values, complete final byte memory, execution context, and interpreter budget.
The theorem covers branches, nested typed loops, and view operations.
`bounded_region_completion_equivalent` gives the corresponding implication in both directions.
Both results avoid a function-extensionality axiom.

## Insert a completed pure prefix

`fresh_pure_prefix_continuation_complete` composes the frame theorem with existing pure-prefix laws.
Its premises require a valid execution context, a pure prefix, fresh result identities at or above the bound, a bounded continuation, and a completed prefix execution.
If the original continuation completes with budget `fuel`, the prefixed body completes with budget `length(prefix) + fuel`.
It returns the same values and final memory.

For example, a fresh index constant can precede a nested loop that carries an FP16 value and returns it through a branch.
The [formal regression](../test/problem/ScalarRematerializationRegression.v) applies the shared theorem to this program.
It includes a signaling NaN and FP32 negative zero. Their stored bits stay exact.
An aliased FP16 copy also checks stored bytes and an untouched cell.
A separate theorem application retains the complete final memory for every completing copy execution.

Prefix completion is an explicit premise.
A pass must establish it for every original permitted caller. Result freshness alone cannot establish completion of a division or another partial operation.
The theorem supports insertion before a whole continuation.
The control-budget rules below now compose such insertions through loops.
The public lane consumer checks the path and decoded candidate, then composes the shared rules.

## Replay source definitions with fresh names

A source expression fact stores its result identity, scalar operation, and operand identities.
Its runtime model requires three facts:

1. The operands have a completed scalar lookup.
2. The scalar operation returns a value for those operands.
3. The result identity holds that exact value.

`advance_scalar_execution_facts_sound` derives a new fact from a completed source instruction.
`scalar_prefix_execution_facts_sound` derives the table from a completed source prefix.
Both rules retain earlier facts when the source adds fresh bindings.
A proposed table must satisfy this model before it can support a transformation.

For example, the source can compute these values before the memory group:

```mlir
%one = arith.constant 1 : index
%old1 = arith.addi %base, %one : index
```

The generated prefix can replay them at the group:

```mlir
%new_one = arith.constant 1 : index
%new1 = arith.addi %base, %new_one : index
```

`find_scalar_replay` first checks the same constant operation.
After replay, a live alias connects `%one` to `%new_one`.
The addition check then uses that alias to compare its operands with the source addition.
The check retains the complete scalar operation, including its overflow flags.
It constructs a second live alias from `%old1` to `%new1`.

Each alias requires two existing scalar bindings with the same value.
Two absent bindings cannot supply an alias.
The value can contain ordinary bits or poison.
Successful replay therefore preserves poison and index wrapping exactly.
The rule can replay a partial scalar operation only when source execution established its successful result for the same operands.

`scalar_replay_prefix_check` checks each definition and extends the alias table in prefix order.
`scalar_replay_ids_uniqueb` checks distinct generated result identities.
`scalar_replay_prefix_complete` then establishes prefix completion, exact live aliases, retained source facts, and agreement below the source bound.
Its freshness premise requires every generated identity to be absent at entry.

`replay_memory_instruction_check` compares load or store indices using these aliases.
It checks the same rank, view, load result, and stored value.
Its soundness theorem retains the entire instruction outcome.
`replay_memory_region_check` applies this rule to a consecutive memory group and checks the remaining region.
`scalar_replay_memory_complete` composes fresh replay, the source frame, and memory-index substitution.
It retains exact returned values and complete final memory, including alias effects and untouched bytes.

## Retain fresh binding scope and increase the budget

`environment_absent_above bound env` requires every identity at or above the bound to be absent.
`bounded_arguments_absent_above` derives this property from the checked source parameter identities and attached caller arguments.
`bounded_instruction_absent_above` retains it through a source instruction whose identities stay below the bound.
The corresponding loop-entry rule covers induction and carried arguments.
These laws support generated result freshness without a new caller restriction.

`region_budget_complete` proves that a completed structured execution also completes with any larger interpreter budget.
It retains the execution context, returned values, and complete final byte memory.
The proof covers typed loops, branches, views, and primitive operations.
It does not claim that an exhausted execution completes.

`for_body_budget_complete_scoped` composes a body transformation with a larger controller budget.
It accepts a checked rule for the source loop-entry property.
`for_bounded_body_budget_complete` supplies that rule for live source facts and the absent generated identities.
`if_body_budget_complete` composes the selected branch transformation.
Both rules retain the original control conditions and exact carried results.

The formal lane example uses seven constants and seven additions.
It checks all eight rewritten load indices.
A second application inserts that full prefix inside two typed loops with FP16 carried values.
A larger budget of fourteen steps suffices for this one insertion site.
The loop body runner uses the same available body budget at each iteration.
The extra budget therefore does not multiply by the number of iterations in this example.
Interpreter fuel is proof machinery; it does not measure GPU time.

## Construct the public consumer

The shared proofs supply source facts, exact scalar replay, memory substitution, fresh binding scope, and control-budget composition.
The [public consumer](../src/forms/index_lanes/Extension.v) now starts with an empty source-fact table and includes parameter identities in the source bound.
Its path checker retains facts inside their source scope and compares the proposed prefix with decoded instructions.
It checks candidate admission under the original caller contract and constructs cumulative refinement.
Fresh replay repeats these checks.
The registry contains fourteen passes.

## Check equivalent memory indices

The existing [affine provenance analysis](../src/analyses/memory/IndexProvenance.v) follows successful constants, sums, differences, and multiplication by a constant.
An affine fact records row, column, and constant coefficients.
Its runtime relation uses the actual index-width normalization.

`affine_identity_equal_check` accepts identical SSA identities or two identities with identical derived affine coefficients.
For example, `base + 0` has the same coefficients as `base`.
Two independently produced values for `base + 7` also have the same coefficients.
The soundness theorem gives exact equality of their runtime bindings for both modeled index widths, including wrapping arithmetic.
An access-bound check still determines whether a particular address is legal.

`affine_memory_instruction_check` applies these facts to load and store indices of any rank.
It checks unchanged views, load result identities, store value identities, and index-list lengths.
Its theorem gives equality of the complete instruction execution, including unsuccessful outcomes.
The premise connects the fact table to actual runtime values.
Use the existing provenance soundness theorems to establish that connection from source execution.
A proposed fact table alone cannot supply a certificate.

The initial equality checker is conservative.
It compares normalized affine coefficients structurally. Some expressions with different coefficients can still have equal modular values; those cases need a later rule.

## Proof and test files

| File | Shared result |
| --- | --- |
| [BoundedStructured.v](../src/analyses/execution/BoundedStructured.v) | Identity scan and checked bound |
| [BoundedExecution.v](../src/analyses/execution/BoundedExecution.v) | Complete structured execution under bounded agreement |
| [ScalarRematerialization.v](../src/analyses/rewrite/ScalarRematerialization.v) | Completed fresh pure-prefix insertion |
| [ExecutionBudget.v](../src/analyses/execution/ExecutionBudget.v) | Completed execution with a larger budget |
| [ControlBudget.v](../src/analyses/execution/ControlBudget.v) | Scoped loop and branch transformation composition |
| [BoundedBindingDomain.v](../src/analyses/base/BoundedBindingDomain.v) | Absent generated identities through source scope |
| [ScalarReplayFacts.v](../src/analyses/rewrite/ScalarReplayFacts.v) | Source-derived expression facts and exact fresh replay |
| [ScalarReplayMemory.v](../src/analyses/rewrite/ScalarReplayMemory.v) | Checked memory-index substitution after replay |
| [ZeroIndexFacts.v](../src/analyses/memory/ZeroIndexFacts.v) | Live zero facts and exact aliases, including poison |
| [ZeroIndexRewrite.v](../src/analyses/memory/ZeroIndexRewrite.v) | Checked substitution through complete nested loops |
| [index_zero](../src/forms/index_zero/README.md) | Public zero-offset proposal, admission, refinement, and replay |
| [ScalarReplayRewrite.v](../src/analyses/rewrite/ScalarReplayRewrite.v) | Checked source path, fresh replay, and nested-loop completion |
| [index_lanes](../src/forms/index_lanes/README.md) | Public lane proposal, original-domain admission, refinement, and replay |
| [AffineIndexEquality.v](../src/analyses/affine/AffineIndexEquality.v) | Checked affine binding and memory-index equality |
| [ScalarRematerializationRegression.v](../test/problem/ScalarRematerializationRegression.v) | Execution examples and unsafe-bound refusal cases |

Run the formal examples with the pinned Rocq toolchain:

```sh
make scalar-rematerialization-regression
make zero-index-regression
make index-replay-regression
python3 test/compiler/test_zero_index_source_api.py
```

## Apply lane rematerialization

The [public lane pass](../src/forms/index_lanes/README.md) accepts a memory-group path and `[base_id, fresh_base, 8]`.
It inserts fourteen scalar definitions and checks them against the completed source expressions at that path.
It checks every source identity and function parameter against a computed bound.
Fresh results must be distinct and at or above that bound.

```python
compiler.apply(compiler.propose(
    "index.lanes.rematerialize", [loop_position, load_position],
    integers=[base_id, fresh_base, 8]))
compiler.apply(compiler.propose(
    "memory.fp16.pack", [loop_position, load_position], integers=[8]))
```

One insertion shifts later decoded positions by fourteen.
Candidate admission uses the original contract.
The shared path theorem retains source completion and the complete final memory through nested loop entry.
Fresh replay checks the same transformation.

The AWQ reproducer applies this workflow to both original formats.
The FP16 candidate can form scale-load and output-store packets in serial execution.
FP32 retains scalar memory transport after the same index normalization.

## Next compiler steps

1. Preserve packet nodes through mapped execution.
2. Compose mapped admission, source refinement, complete native observations, and fresh replay.
3. Repeat the wide native comparison and resident timing.

The original source MLIR, floating arithmetic policy, caller alignment, and A100 capability table remain unchanged.

## Previous proof-foundation checkpoint

The complete Rocq build and all 35 formal examples pass.
All 113 local tests pass.
The rebuilt public compiler passes seven packet tests and six batch-scheduling tests.
The strict audit checks 4,262 closed declarations with zero axioms.
All 72 reviewed numerical dependency sets remain unchanged.
This checkpoint adds proof support; AWQ packet emission and new GPU timing remain pending.

## Public zero-index validation

The complete proof build and 14 zero-index formal examples pass.
All 127 existing public compiler tests, six focused new API tests, and 113 local tests pass.
The strict audit checks 4,293 closed declarations with zero axioms.
All 72 reviewed numerical dependency sets remain unchanged.
The AWQ study records mapped original-source comparisons and exact emitted artifacts.
All twelve finite source/oracle comparisons and sixteen A100 comparisons pass, including four arithmetic-edge cases.
Fresh lane rematerialization, mapped packets, and new wide timing remain pending.

## Scalar replay validation

The complete Rocq build and all 29 new formal examples pass.
The prior frame and zero-index formal examples also pass.
All 19 focused packet, batch-scheduling, and zero-index API tests and 113 local tests pass.
The strict audit checks 4,342 closed declarations with zero axioms.
All 72 reviewed numerical dependency sets remain unchanged.
This checkpoint adds shared proofs and checks; the public rematerialization consumer, mapped packets, and new AWQ timing remain pending.

## Public lane-rematerialization validation

The complete proof build and 13 new formal examples pass.
All 137 public API tests and 113 local tests pass.
The strict audit verifies 4,360 closed declarations with zero axioms and unchanged dependency sets for all 72 reviewed numerical constants.
The AWQ evidence records twenty A100 comparisons and exact emitted programs.
Its serial FP16 artifact contains guarded 128-bit load and store instructions.
Mapped packet integration and new wide timing remain pending.
