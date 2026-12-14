# Coarsen participants

`gpu.coarsen_participants/v1` assigns original threads of an admitted owned stage to fewer physical threads; its integer parameter is `[factor]`.
It is a tracked pass with exact caller-memory refinement and zero added numerical error.
See the [compiler reference](../../../docs/COMPILER_REFERENCE.md) for its preconditions.

[PassCatalog.v](../../numerics/registry/PassCatalog.v) builds the tracked extension from the step function with `exact_step_extension`.
[CoarsenedExecutionStep.v](CoarsenedExecutionStep.v) decodes the parameters and prepares the exact owned step.
The shared owned-preparation modules it builds on are in [framework/](../../framework/).
