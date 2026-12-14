# `contraction.tf32_phase_blocktap`

This directory holds the registered pass (`Extension.v`).
See [docs/passes/contraction.tf32_phase_blocktap.md](../../../docs/passes/contraction.tf32_phase_blocktap.md) for the request, the shape, the kernel and the theorem.
The design is in study/compiler_requests/tf32-phase-opt/DESIGN_blocktap.md.

| File | Content |
| --- | --- |
| `Extension.v` | The pass: exact mapping with 256-thread blocks, refused unless printable (`tbx_native_candidateb`) |
| spec/machine/Tf32PhaseBlockTapContraction.v | The block-tap machine |
| emit/Tf32PhaseBlockTapPrinter.v | Kernel text and selection (`tb_native_plan_of`) |
| analyses/tf32phase/Tf32PhaseBlockTap{Template,Facts,Recipe,Body,Kernel,Values}.v | Packed template, recipe and source semantics |
| analyses/tf32phase/Tf32PhaseBlockTap{Terms,Runs}.v, analyses/numerics/Tf32PhaseBlockTapNumerics.v | Term permutation, runs, publication, per-output budget |
| numerics/output/Tf32PhaseBlockTapPremisedRefinement.v | `source_api_tf32_phase_blocktap_premised_refinement(_at)` |
| core/ProgramExpandPhasePack.v | The `pack_phase_weights` expand checker |
