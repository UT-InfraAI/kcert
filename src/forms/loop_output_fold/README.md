# Independent output-fold mapping

Public name: `loop.map_output_folds/v1`.
Parameters: one outer-loop site, integers `[grid_x, block_x]`, and no strings.

The [guide](../../../docs/OUTPUT_FOLD_MAPPING.md) gives the source form, contract,
checked obligations, emitted ranges, proof modules, limits, and native workflow.

`Rewrite.v` builds the normalized candidate.
`Decoded.v` checks its exact decoded structure.
`Preparation.v` checks source form, bounds, typed admission, caller accesses,
output addresses, separation, launch limits, and complete initialization.
`Structure.v` and `Initialization.v` supply the shared proof premises.
`Admission.v` proves collective phase admission and completion.
`Refinement.v` and `SourceRefinement.v` preserve complete source observations.
`Extension.v` registers the checked source step.

The pass retains the inner serial fold and its operation order.
The existing `loop.map_rectangular/v1` interface retains its previous fragment.

Outer and inner output loops may carry the existing single bounded intrinsic
`loop_annotation` unroll count (2..64). The normalized rewrite retains the exact
attributes; the strict attribute-shape check rejects other keys, duplicates and
counts. Decoded mapping and every universal admission/refinement obligation
remain unchanged. Shared request and reuse checks
record the actual refusal and two independent consumers.
