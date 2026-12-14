# M1 structural thread termination measure

Date: 2026-10-03. This document records a termination measure derived from the selected finite SCF syntax.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [thread correspondence model](THREAD_CORRESPONDENCE_MODEL.md) for actual transition sequences.
Use the [progress model](PROGRESS_MODEL.md) for collective completion and fairness conditions.

## Syntax and continuation weights

[ThreadRank.v](../src/spec/machine/ThreadRank.v) assigns positive integer weights to regions and instructions.
A branch reserves the larger weight of its two regions and an entry action.
A loop reserves a conservative iteration bound from the selected signed index range and its body weight.
The model uses binary integer arithmetic for these weights.

The signed index span is `2^32` for Index32 and `2^64` for Index64.
Signed interpretation stays within its selected range.
A loop continuation records its upper bound, next induction value, positive step, body, and parent region.
Its remaining range contributes to the continuation weight.
Branch continuations contribute their parent region's weight.
A finished thread has zero weight; a running thread has positive weight.

The positive-step invariant applies to every saved loop continuation.
Initial thread controls satisfy it.
Successful branches, loop entries, yields, and returns preserve it.
This invariant follows from the checked positive loop step and the captured continuation structure.
It is not an unchecked search assertion.

## Decreasing transitions and finite bounds

Every successful thread transition strictly decreases the control weight when the positive-step invariant holds.
The proof covers primitive instructions, branch entry, loop entry, region yields, and physical return.
A positive loop step reduces the remaining induction range.
The next induction update keeps the existing signed-range check.
Cast and subview metadata do not introduce an extra source of repetition.

The nonnegative integer weight also defines a natural-number variant for proof use.
Every successful finite execution has at most its initial variant's number of transitions.
The executed transitions plus the final variant do not exceed that initial variant.
An infinite sequence of successful thread transitions is impossible.
These laws do not require successful hierarchical evaluation as a premise.

The bound covers all permitted runtime index values.
It can be much larger than a particular program's transition count.
Use a tighter proved bound when a caller contract limits loop ranges.
The natural-number conversion is a mathematical proof measure, not a deployed runtime counter.
It is not computed by the compiler's public integer API.

## Completion and collective boundaries

A finite bound does not establish successful execution.
An unsupported operation, poison control, or undefined access can prevent a successful transition.
Program safety conditions must justify enabled execution.
The correspondence model derives that condition for prefixes of hierarchically terminating noncollective threads.

A collective barrier has reserved arrival and release credit in its instruction weight.
The current thread theorem does not execute collective barriers.
The collective model intercepts arrivals, stores wait states, and releases complete blocks.
The [collective rank model](COLLECTIVE_RANK_MODEL.md) supplies the pool measure and derives certificates under source safety and uniform barrier proofs.
Physical scheduling fairness and device visibility remain separate target conditions.

## Validation and next conditions

The checkpoint adds 25 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [thread rank regressions](../test/ir/ThreadRankRegression.v) contain 17 examples.
They check binary index spans, region weights, positive continuations, finished states, actual transition decreases, finite bounds, and infinite-path exclusion.
The typed example completes in twelve actual transitions within its conservative structural bound.

```sh
make thread-rank-regression
make regression
python3 ci/check_assumptions.py
```

Use the collective constructor with proved source safety and uniform barrier conditions.
Complete operational phase reduction, static validation, and normalized external AST correspondence.
These laws do not extend the public integer registry or prove physical compiler and device refinement.
