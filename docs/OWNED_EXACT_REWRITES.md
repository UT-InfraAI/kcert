# Exact rewrites inside GPU stages

A compiler-owned stage contains a GPU launch, generated scratch, and a complete execution certificate.
The caller supplies the original source inputs.
The compiler constructs the scratch allocations.
The numerical history records the relation to the original source.

## Decoded identity constructor

`certify_owned_decoded_step` accepts a candidate whose decoded execution fields equal the current fields.
The candidate must also pass the owned preparation checks.
The comparison includes these fields:

- Kernel symbol and function role.
- Caller parameter types and return types.
- Static scratch declarations.
- Launch assertions and function properties.
- Entry argument identifiers and types.
- The complete executable body, including barriers and memory operations.

The comparison excludes the decoder's local type environment.
Candidate decoding checks that environment independently.
The environment has no runtime use in invocation preparation or execution.

`decoded_kernel_prepares_same_initial` proves that both programs initialize the same collective execution state.
`transport_owned_decoded_stage` transports the existing phase certificate to the candidate.
`transport_owned_decoded_outcome` proves exact caller-memory refinement.
The construction preserves the caller contract, generated scratch, launch, completion, and numerical policy.
Native resource checks still apply to the emitted candidate binary.

The constructor accepts changes to advisory attributes when decoding preserves the execution fields.
Pure arithmetic instruction rewrites use the constructor below.
Memory motion uses the scheduling constructor below. Changed reduction trees need additional execution simulation proofs.

## Exact arithmetic constructor

`certify_owned_pure_step` accepts a candidate with the same interface and a body produced by a proved pure rewrite.
The interface check includes the symbol, function role, parameters, return types, entry signature, scratch declarations, and launch properties.
Candidate decoding and owned preparation run before the constructor returns a step.

A `pure_rewrite` has two operation rules and two proofs.
One rule applies to integer instructions. The other applies to floating-point instructions.
Each proof establishes equal instruction results for every runtime environment, memory, execution context, and modeled outcome.
The rules retain each result identifier and the instruction class.
They can inspect the following code to select a scoped occurrence.
The compiler registers each rule with its proof.
The public API accepts a proposal name and parameters.

The shared transport applies the rule through nested loops and both conditional branches.
It also maps suspended loop continuations and barrier resumptions.
`pure_step_thread` proves exact one-step execution.
`pure_traced_action` and `pure_run_trace` preserve the same access and publication events for each schedule.
`pure_phase_certificate` transports completion, progress, barrier uniformity, independent frontiers, and valid layouts.
`transport_owned_pure_outcome` preserves the final caller memory.
No kernel supplies a new theorem or admission callback.
The shared proofs compile when the compiler is built.
Each proposal runs finite decoding, preparation, interface, and body checks.
A GPU launch runs the emitted binary.

The first registered uses are `integer.add.swap/v1` and `integer.multiply.swap/v1`.
They retain their existing serial behavior and can also run inside an owned stage.
For example, a worker instruction can change from:

```mlir
%offset = arith.addi %row_base, %column : index
```

to:

```mlir
%offset = arith.addi %column, %row_base : index
```

The compiler uses the shared integer commutation theorem.
It also checks the entire candidate body against the proved map.
Generated worker and fallback branches can reuse SSA numbers in different scopes.
The operand rule selects the result number and its complete following region.
If this selector also changes another identical occurrence, the candidate-body check refuses the proposal.

```python
from runtime.search.source_structure import emitted_loop_paths, emitted_operation_paths

worker = emitted_loop_paths(compiler.emit())[0]
site = next(path for path in emitted_operation_paths(compiler.emit(), "arith.addi")
            if path[:len(worker)] == worker)
compiler.apply(compiler.propose("integer.add.swap", site))
mlir, receipt = compiler.artifact()
```

Each accepted step adds zero error to the current numerical recipe.
A preceding approximate reduction retains its original numerical relation and budget.
An exact local step also retains an existing exact history when one is available.

Operand commutation is an integration control. It does not promise a faster binary.
The contextual constructor below supplies facts for exact half-product FMA.
The scheduling constructor below permits intermediate states and preserves access ordering.
Both arithmetic constructors preserve memory operations and the number of execution steps.

## Contextual arithmetic from local definitions

Some equalities depend on earlier definitions in the source.
For example, the compiler can replace this add with an FMA:

```mlir
%a32 = arith.extf %a16 : f16 to f32
%b32 = arith.extf %b16 : f16 to f32
%product = arith.mulf %a32, %b32 : f32
// Other instructions can use %product to check a numerical guard.
%next = arith.addf %carry, %product : f32
```

The candidate retains the extensions, product, and guard instructions.
It changes the final instruction to `math.fma %a32, %b32, %carry : f32`.
The existing arithmetic theorem proves exact equality for widened FP16 products.
It covers all modeled outcomes and requires no additional numerical allowance.
An arbitrary FP32 product can round, so this pass checks its input definitions.

`rewrite_fact_system` defines a reusable local analysis interface:

- A fact type, an empty fact set, and the meaning of facts in a runtime environment.
- An instruction transfer function and a proof that successful execution preserves its meaning.
- A finite local rewrite check and a proof of equal instruction execution when that check succeeds.
- A barrier rule that retains local facts during synchronization.

`FloatingDefinitionFacts.v` instantiates this interface with executed floating definitions.
A fact records an instruction and establishes its operand bindings, evaluated result, and result binding.
Successful fresh SSA definitions preserve earlier bindings.
These equations therefore remain valid through intervening loads, arithmetic, and barriers.

`rewrite_flow_check` follows each straight-line region.
It checks both branches and every loop body.
It starts with empty local facts at each branch or loop entry and after a structured instruction.
This conservative rule prevents a definition from another scope from supplying a premise.
Loops can have multiple carried values.
A future analysis can add a proved transfer rule for facts across structured boundaries.

The thread proof carries the fact invariant through suspended continuations.
The collective proof preserves it through scheduling and barrier release.
`contextual_phase_certificate` uses the resulting instruction laws at reachable states to transport
completion, safety, layouts, publication ordering, and observations.

`certify_owned_contextual_step` checks the actual decoded body, complete interface, and local fact flow.
The kernel supplies MLIR and its original caller contract.
The registered pass supplies the fact analysis and its proofs when the compiler is built.
Each proposal runs the finite checker.

The existing `floating.half-dot.fma/v1` entry now accepts owned stages:

```python
worker, leader, fallback = emitted_loop_paths(compiler.emit())
compiler.apply(compiler.propose("floating.half-dot.fma", worker))
compiler.apply(compiler.propose("floating.half-dot.fma", fallback))
mlir, receipt = compiler.artifact()
```

The site selects a loop.
The owned consumer finds the first eligible add in that loop's straight-line body.
It checks the two extensions, FP32 product, operand identifiers, and complete candidate map.
The leader loop has no eligible half-product term and its proposal is refused.
A repeated proposal is also refused after the selected add has become an FMA.
The original serial consumer remains available.

The worker uses its product for a runtime guard, so native code must retain that multiplication.
Fusion alone can therefore have little performance benefit.
The [contextual FMA study](../bench/problems/awq_gemv/optimizations/contextual_fma/REPORT.md)
records complete validation and matched timing measurements.

## Apply a loop hint after parallelization

The public tracked catalog is `kcert.nested-numerical-execution/v7`.
The existing `loop.unroll_hint/v1` entry now accepts compiler-owned stages.
It also retains its serial-source behavior.
Paths can select loops in either branch of a conditional.

```python
from runtime.search.source_structure import emitted_loop_paths

compiler.apply(compiler.propose("parallel-half-dot-fp16", [13, 2, 8],
                                integers=[32]))
compiler.apply(compiler.propose("gpu.coalesce_workgroups", [],
                                integers=[8]))
worker, leader, fallback = emitted_loop_paths(compiler.emit())
compiler.apply(compiler.propose("loop.unroll_hint", worker, integers=[4]))
compiler.apply(compiler.propose("loop.unroll_hint", leader, integers=[8]))
mlir, receipt = compiler.artifact()
```

This example uses the current AWQ GEMV loop structure.
Each successful request adds zero numerical error.
The complete original output budget retains its meaning.
Fresh replay checks the same source, contract, policy, schedule, and emitted program.

`emitted_loop_paths` supplies syntax paths for proposals.
It can inspect generated workgroup types and GPU axes.
The registered pass checks each path and candidate.
The ordinary source parser retains its existing defaults.

## Verification boundary

For `loop.unroll_hint`, the pass adds an advisory loop annotation.
The annotation preserves the decoded operational program.
The external MLIR and LLVM backend performs native loop unrolling under the existing compiler-refinement obligation.
The current constructor does not prove a structural unrolling algorithm inside the prover.

The constructor accepts no caller proof callback or output tolerance.
A changed executable body fails the decoded-identity check.
The pure arithmetic constructor instead checks the complete body against its proved map.
Both constructors establish refinement in the modeled execution semantics.
The external MLIR and LLVM compiler and target conformance retain their existing acceptance obligations.
Native validation supplies finite checks of that boundary.
A different numerical policy cannot replace the policy in an existing session.

## Files and checks

| File | Responsibility |
| --- | --- |
| [OwnedDecodedTransport.v](../src/framework/OwnedDecodedTransport.v) | Runtime projection, initialization transport, phase admission, and exact outcomes |
| [PureRewriteAdmission.v](../src/analyses/rewrite/PureRewriteAdmission.v) | Shared complete phase transport for exact pure rules |
| [OwnedPureTransport.v](../src/framework/OwnedPureTransport.v) | Actual owned initialization and caller outcomes |
| [RewriteFactFlow.v](../src/analyses/rewrite/RewriteFactFlow.v) | Extensible local fact interface and structured control invariant |
| [RewriteFactCollective.v](../src/analyses/rewrite/RewriteFactCollective.v) | Fact preservation under scheduling, initialization, and barrier release |
| [FloatingDefinitionFacts.v](../src/analyses/base/FloatingDefinitionFacts.v) | Equations derived from executed floating definitions |
| [ContextualHalfFma.v](../src/domains/halfdot/ContextualHalfFma.v) | Half-product fact checks, local equality, and candidate discovery |
| [OwnedContextualStep.v](../src/core/OwnedContextualStep.v) | Finite contextual constructor for an admitted GPU stage |
| [OwnedHalfFmaRule.v](../src/core/OwnedHalfFmaRule.v) | Owned-stage FMA rule for the `floating.half-dot.fma` record with zero added error |
| [OwnedPureStep.v](../src/core/OwnedPureStep.v) | Finite interface and changed-body checks |
| [OwnedOperandRule.v](../src/core/OwnedOperandRule.v) | Owned-stage integer rules for the operand swap records with retained numerical history |
| [OwnedDecodedStep.v](../src/core/OwnedDecodedStep.v) | Finite candidate preparation and exact execution step |
| [OwnedUnrollRule.v](../src/core/OwnedUnrollRule.v) | Owned-stage rule for the `loop.unroll_hint` record with zero added error |
| [Rewrite.v](../src/forms/loop_unroll_hint/Rewrite.v) | Loop annotations and conditional branch paths |
| [source_structure.py](../runtime/search/source_structure.py) | Emitted syntax inspection for proposals |
| [OwnedPureRewriteRegression.v](../test/ir/OwnedPureRewriteRegression.v) | Nested control, scoped identifiers, complete traces, and phase admission |
| [test_owned_operand_source_api.py](../test/compiler/test_owned_operand_source_api.py) | Arithmetic application, replay, backend parity, and refusal checks |
| [OwnedDecodedTransportRegression.v](../test/ir/OwnedDecodedTransportRegression.v) | Changed body, signature, scratch, launch, and branch checks |
| [test_owned_unroll_source_api.py](../test/compiler/test_owned_unroll_source_api.py) | Public application, original policy, replay, and refusal checks |

Run `make owned-pure-rewrite-regression` for arithmetic transport.
Run `python3 -m unittest discover -s test/compiler -p test_owned_operand_source_api.py` for its public API.
Run `make owned-decoded-rewrite-regression` with the pinned proof toolchain.
Run `python3 -m unittest discover -s test/compiler -p test_owned_unroll_source_api.py` with the built sealed compiler.

## Exact scheduling inside an owned stage

`memory.load.hoist/v1` exchanges one pure instruction with the following load.
`sequence.readonly.swap/v1` also accepts a pure second instruction.
The first instruction can be scalar arithmetic, floating-point arithmetic, or GPU identity arithmetic.
Both instructions must produce distinct SSA results.
Neither instruction can use the other result.
The decoded operand check includes the load view and all load indices.

For example, a worker can change from:

```mlir
%weight = arith.mulf %integer_weight, %scale : f16
%activation = memref.load %input[%row] : memref<4096xf16>
```

to:

```mlir
%activation = memref.load %input[%row] : memref<4096xf16>
%weight = arith.mulf %integer_weight, %scale : f16
```

Select the first instruction's path. The second instruction moves before it.
Paths enter loop bodies and either conditional branch.
The compiler checks the complete decoded candidate body against that path.

```python
worker = emitted_loop_paths(compiler.emit())[0]
loads = [p for p in emitted_operation_paths(compiler.emit(), "memref.load")
         if p[:-1] == worker]
activation = loads[3]
site = activation[:-1] + [activation[-1] - 1]
compiler.apply(compiler.propose("memory.load.hoist", site))
mlir, receipt = compiler.artifact()
```

A load can move across several pure instructions through successive applications.
A dependency stops the move.
An owned-stage move cannot cross another load, a store, or a barrier.
The existing serial pass retains its read/read support.

### Execution proof

An early candidate load corresponds to two source steps: pure computation and load.
The candidate's pending pure instruction then corresponds to zero source steps.
Ordinary instructions correspond to one source step.
The source certificate supplies successful execution of both instructions.
The proof uses pointwise environment agreement and retains the pure result across arbitrary memory states.

`ScheduledControl.v` relates nested code and suspended continuations.
`ScheduledThread.v` proves the instruction exchange and pending step.
`ScheduledLocalTrace.v` preserves each local access event.
`ScheduledFrontier.v` exposes source access heads through silent pure steps, then applies source frontier independence.
`ScheduledRelease.v` preserves barrier release and publication events.
`ScheduledAdmission.v` transports complete phase admission.
The source schedule can have a different length. Its access and publication events are identical.

`OwnedScheduledTransport.v` applies these shared results to initialized launches and final caller memory.
`OwnedScheduledStep.v` checks candidate preparation, interface equality, and the selected body rewrite.
`OwnedScheduleRule.v` is the owned-stage rule of the scheduling records and preserves the tracked numerical history with zero added error.
No kernel supplies an additional theorem, alias restriction, or admission callback.
The target contracts and numerical foundations are unchanged.

These passes permit an instruction schedule.
Native compilation can produce the same binary for two different MLIR schedules.
Measure the built candidate before selecting it.

## Native facts after GPU transformations

The immutable caller contract can supply pointer separation and scalar bounds after numerical parallelization.
The compiler preserves the original parameter identities and types through the execution history.
`tracked_native_parameters_preserved` connects that signature to the current stage.
Shared proofs then establish the emitted facts for every valid original caller.

```python
compiler.apply(compiler.propose("parallel-half-dot-fp16", dot_path, integers=[32]))
compiler.apply(compiler.propose("gpu.coalesce_workgroups", [], integers=[8]))
metadata = compiler.description["argument_metadata"]
mlir, receipt = compiler.artifact(argument_metadata="contract-facts")
```

For AWQ GEMV, the output allocation is separate from each input allocation.
The four input allocations can alias each other.
The resulting pointer mask is `[False, False, False, False, True, False, False]`.
Only the output receives `llvm.noalias`.
The two index arguments receive exclusive upper bounds of 4097 and 2 for the 4096-row contract.

`contract-noalias` emits the separation facts.
`contract-bounds` emits the scalar predicates and `llvm.intr.assume` operations.
`contract-facts` emits both sets of facts.
The default recipe is `none`.
Receipts bind the selected recipe, emitted bytes, and compiler identity.

These recipes retain the accepted instruction body, launch, fallback, and numerical guarantee.
A numerical stage retains its `numerical-source-stage` refinement tag.
The native compiler still requires the documented external backend correspondence premise.
The implementation is in `core/ExecutionNativeMetadata.v`; public tests are in `test/compiler/test_execution_native_metadata.py`.
