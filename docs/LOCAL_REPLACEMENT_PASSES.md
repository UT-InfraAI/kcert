# Compose a local pass with a complete GPU execution

A local transformation can preserve one worker loop while the kernel also has publication stores, a barrier, a leader reduction, and exact fallback. The compiler must connect the local result to these surrounding operations for every caller allowed by the source contract.

`analyses/rewrite/LocalReplacement.v` provides the shared interface for this connection. A checked local replacement contains candidate admission and an exact evaluation law. The law preserves the complete returned environment and memory when the candidate has its admitted evaluation budget. Source and candidate can use different budgets.

A pass implementation proves this law once in Rocq. Its finite checker constructs the certificate from the actual source and candidate. Kernel schedules select the pass and provide finite parameters.

## From local execution to complete observations

1. `domains/halfdot/OwnedLocalCheck.v` checks the current launch shape, phase preparations, decoded runtime, interface, and replacement boundary.
2. `analyses/publication/OwnedLocalPublication.v` carries the local result through the pure setup and ordinary publication prefix. Both programs reach the same collective state at the publication cut.
3. `domains/halfdot/OwnedLocalRefinement.v` uses that common state and the existing phase certificates to preserve complete caller-memory outcomes.
4. `domains/halfdot/OwnedLocalStep.v` connects the result to the current owned stage. The registered exact-step wrapper adds zero to the tracked error recipe.

The shared construction retains the original caller domain, scratch realization, participant protocol, source anchor, and numerical limit. A new local pass must still prove its own execution law and derive candidate admission. The current shared implementation handles the checked one-barrier FP32 partial-sum and validity protocol.

## Two consumers

Ordered tiling supplies its existing `checked_ordered_tile_evaluation` law through `ordered_tile_local_replacement`. Its public constructor now uses the common interface.

[Quotient factoring](../src/forms/tile_quotient/README.md) supplies an exact law for the generated full-tile indices. Its checker derives the divisor and bounds from setup facts, then compares the actual decoded instructions. It reuses the same publication and complete-output proof.

A future readonly metadata pass can use this interface after it proves stable-memory load reuse. A reduction tree changes arithmetic and needs a complete-output numerical relation in addition to execution and communication proofs.
