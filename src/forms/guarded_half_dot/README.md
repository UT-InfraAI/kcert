# Guarded half-dot proposal

This module builds an internal syntax proposal. The public pass catalog does
not register an approximate pass from this module.

The source has a readonly FP16 operand prefix, an ordered FP32 reduction from
positive zero, and a final FP16 truncation. The candidate retains the operand
prefix and original widened product. It adds ordered product comparisons,
an FP16 FMA carry, and a Boolean validity carry. A final lazy branch selects
the half result or runs the complete original FP32 loop from its original
seed. The normal path has one speculative reduction loop.

`proposal_guarded_fresh_source` accepts the original normalized module and a
source path. It derives fifteen fresh identifiers from the full function,
including parameters, nested arguments, vector expansions and packet
expansions. The freshness and uniqueness theorems check this complete range.
The rewrite checks the original accumulator and yielded result.

Before public acceptance, a compiled constructor must check the decoded
candidate against the canonical builder. It must derive the original
positive-zero seed, lower bound zero, unit step and count from zero through
256. It must retain the original caller contract, certify candidate
completion, and prove the complete source-bound numerical and memory relation.
Candidate admission alone establishes modeled completion. The source-to-
candidate relation is a separate required proof.

See the [numerical budget guide](../../../docs/NUMERICAL_BUDGET_RECIPES.md) for the
shared operand, memory, policy and receipt interfaces.
