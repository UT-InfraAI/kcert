# Fuse readonly members

`loop.fuse_current_readonly_members/v1` fuses two checked current coarsened members into one loop with separate private bodies.
It is a tracked pass with exact caller-memory refinement and zero added numerical error.
See the [compiler reference](../../../docs/COMPILER_REFERENCE.md) for its preconditions.

[PassCatalog.v](../../numerics/registry/PassCatalog.v) builds the tracked extension from the step function with `exact_step_extension`.
[FusedExecutionStep.v](FusedExecutionStep.v) decodes the parameters and prepares the exact owned step.
The shared owned-preparation modules it builds on are in [framework/](../../framework/).
