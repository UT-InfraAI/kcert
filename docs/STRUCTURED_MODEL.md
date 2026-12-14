# M1 structured execution foundation

Date: 2026-10-03. This document records the internal structured interpreter and its runtime laws.
The [compiler contract](COMPILER_CONTRACT.md) gives the planned minimum language.
The [scalar model](SCALAR_MODEL.md) and [byte-memory model](BYTE_MEMORY_MODEL.md) supply the value and memory semantics.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Scope

The interpreter executes an internal single-block representation with integer, floating-point, and memref SSA bindings.
It connects scalar operations, memref casts, subviews, loads, stores, and dimension queries to structured control flow.
It supports signed index loops, typed carried values, conditional results, typed function results, and nested regions.
Memory state passes through each executed instruction and region.

| Module | Responsibility |
| --- | --- |
| [Structured.v](../src/spec/ir/Structured.v) | Checked region results, signed index loop controls, loop execution, branch selection, framing, and bounded totality |
| [StructuredIR.v](../src/spec/ir/StructuredIR.v) | Explicit SSA bindings, internal region representation, instruction execution, result binding, and function return context |

The original foundation checkpoint supplied internal execution without normalized decoding or complete static validation.
The current integer fragment has checked normalized declaration correspondence and static validation.
The static checker examines untaken branches and zero-iteration loop bodies.
External parsing conformance and executable admission for additional sources remain open.
The [status ledger](project/results.md) gives the current shared model and public registry boundaries.

## Loop controls and carried values

Loop controls have the configured index type.
The lower bound, upper bound, and step have canonical bitvector representations.
Signed interpretation permits negative bounds.
The step must be positive.
The loop executes while the induction value is less than the upper bound.

Each iteration checks the next mathematical induction value against the signed index range.
The check includes the update that exits the loop.
An unrepresentable update gives an undefined outcome before body execution for that iteration.
This is a conservative admission condition; arithmetic does not wrap to create another iteration.
Unsigned comparisons and signless-integer loop controls are outside this checkpoint.

Initial values, carried arguments, yielded values, and results have the declared runtime types and matching arity.
Zero iterations return the initial values and memory without body execution.
Each active iteration binds its induction value and carried values in a new local environment.
The yielded values become the next carried values.
The final values become the loop results in the parent environment.

The [typed view model](TYPED_VIEW_MODEL.md) now supplies memref carried values through the shared SCF controller.
The [floating-point SSA model](FLOATING_SSA_MODEL.md) now supplies exact FP16 and FP32 carried values through this controller.
Its runtime adapters connect typed storage bits to shared SSA values.
Floating-point primitive instruction admission remains open.

The [pinned SCF definitions](https://github.com/llvm/llvm-project/blob/llvmorg-22.1.8/mlir/include/mlir/Dialect/SCF/IR/SCFOps.td) specify the corresponding loop and region rules.
The selected integer decoder now proves correspondence for this subset.

## Branches, SSA scope, and returns

A conditional consumes a canonical `i1` value and executes the selected region.
The selected region must yield the declared runtime results.
An untaken faulting branch does not execute.
This execution rule does not permit static type errors in an untaken region.
Poison conditions and loop controls give undefined outcomes in the model.
Typed poison data can pass through carried values and results without becoming a control condition.

The environment contains explicit integer scalar, floating-point scalar, or memref bindings.
Missing values and bindings of the wrong category cause rejection.
The evaluator has no default scalar or descriptor values.
New SSA bindings must be fresh.
Duplicate result identifiers and exercised duplicate region arguments cause rejection.

Each loop iteration starts from the captured parent environment with its current carried values.
Each branch starts from its captured parent environment.
Region-local bindings do not enter the parent environment.
Only declared results enter that environment.
Byte-memory updates remain visible after the region returns.

The internal grammar puts one terminator at the end of each region.
A loop or conditional body must end with yield.
A function body must end with return.
The evaluator rejects a terminator in the wrong context.
The function wrapper checks declared runtime results for a supplied caller environment.
It does not validate a full external function signature or entry symbol.

## Fuel and proof conditions

Fuel bounds interpreter evaluation; it is not a device time limit.
A region instruction reduces its region fuel.
Nested regions use the remaining region fuel.
Loop iterations also use a decreasing loop fuel value.
This is a hierarchical bound, without a claim that fuel counts all instruction steps.

An active loop without enough fuel gives exhaustion.
A loop with no remaining iterations returns its carried values, including with zero loop fuel.
Unsupported inputs, exhaustion, undefined outcomes, and blocked outcomes remain distinct.
The interpreter gives the body failure outcome without successful region results.
It does not implement a scheduler or prove that a blocked outcome is a physical deadlock.

The bounded-totality theorem has explicit premises:

- The step is positive.
- The fuel bound reaches or exceeds the upper bound through mathematical induction updates.
- The induction values through that bound are representable.
- Initial carried values satisfy their type contract.
- Each body execution returns values that satisfy the carried type contract.

These premises give successful loop execution with that bound.
The theorem does not establish body termination or safety for each program.
The memory-predicate theorem preserves a supplied predicate when successful body executions preserve it.
Legality proofs can use that predicate for byte framing, allocation invariants, or other memory observations.

## Validation and next work

The [structured regressions](../test/ir/StructuredRegression.v) contain 35 examples.
They cover carried results, signed bounds, exit overflow, branch selection, SSA scope, nested loops, memory updates, and distinct outcomes.
One example sums four initialized int32 values through a loop-carried result and returns ten.
The same internal program rejects an uninitialized load.
A zero-iteration execution returns its initial sum without reading the buffer.
These are semantic examples, without a new admitted kernel or GPU performance claim.

The checkpoint adds eighteen named results to the assumption audit.
The current full audit covers 936 results, including the physical context, reference interleaving, barrier, and access-event checkpoints.

```sh
make structured-regression
make regression
python3 ci/check_assumptions.py
```

The [launch-context model](LAUNCH_CONTEXT_MODEL.md) now supplies physical grid, block, and thread context with target contracts as premises.
It connects identity queries and derived memory owners to the internal interpreter.

The [reference interleaving model](INTERLEAVING_MODEL.md) adds thread transitions and continuations for nested regions.
Primitive transitions reuse this interpreter's instruction semantics.
The [thread correspondence model](THREAD_CORRESPONDENCE_MODEL.md) proves continuation correspondence for successful noncollective evaluation.

The [barrier model](BARRIER_MODEL.md) now supplies dynamic occurrences and full represented-block participation.
The noncollective interpreter rejects its barrier instruction.
Complete static IR validation and AST correspondence before registry migration.
Hardware barrier visibility, concurrency proofs, and external compiler refinement are open.

The [static validation model](STATIC_VALIDATION_MODEL.md) now checks internal instruction types, fresh SSA bindings, and nested region scopes.
Normalized external AST correspondence and module declaration checks remain open.
