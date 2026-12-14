# Coalesce workgroups

`gpu.coalesce_workgroups/v1` combines adjacent workgroups of an admitted owned stage; its integer parameter is `[groups]`.
It is a tracked pass with exact caller-memory refinement and zero added numerical error.
See the [compiler reference](../../../docs/COMPILER_REFERENCE.md) for its preconditions.

[PassCatalog.v](../../numerics/registry/PassCatalog.v) builds the tracked extension from the step function with `exact_step_extension`.
[CoalescedExecutionStep.v](CoalescedExecutionStep.v) decodes the parameters and prepares the exact owned step.
The shared owned-preparation modules it builds on are in [framework/](../../framework/).
