# Packed row-run TF32 convolution tiles

`contraction.tf32_row_packed [grid]` (#534) is an explicit alternative to `contraction.tf32_mma [grid]` for a
source of the row-run class (`emit/Tf32RowConvPrinter.v`, `tr_classb`): an NHWC convolution read as an image of
width `W*IC`, 128 output channels, unit depth and the direct weight layout. It retains the original caller ABI,
views, TF32-RNA word graph, terms, MMA grouping, guard-free selection under value premises and output relation.

The rectangle kernel tiles each image with `trows x cols` output rectangles. When the output width does not
divide 128, those rectangles leave slots idle in every tile: for 34 x 34 outputs, 10 tiles of 7 x 18 hold 1,280
slots for 1,156 outputs. The packed kernel instead runs the 128 consecutive (batch, position) pairs `128t ..
128t+127` of the active batches in tile `t`. Each copy row and each epilogue slot computes its own batch and
position, a tile may span rows and batches, and every tile stages with the zero-filling padding test. The
staging, fragments, MMA chain, rounding and stores are those of the rectangle kernel.

The request requires one positive grid at most 65,535, no sites or strings, a source of the generalized
convolution template (not the Conv1d template) whose shape is in the row-run class, and an outer loop without
an annotation. Other sources and malformed requests are refused. The old request remains available and prints
exactly what it printed before.

## Proof boundary

The pass adds its own typed advisory loop annotation, `kcert.row_packed = 1 : i32`, to the serial outer loop. The
annotation has no execution semantics and is decoded as the original loop (`spec/ir/NormalizedStructured.v` admits
it exactly as it admits #506's `kcert.phase_staging`, which keeps meaning only phase staging). The existing source-step checker re-admits the complete
serial source and supplies complete-memory refinement, which composes with the proved output mapping of
`contraction.tf32_mma`. Native selection reads the annotation (`tr_packed_requestedb`). The annotation cannot
enable a native kernel without the checked recipe, immutable source identity, caller bounds, separated output,
value premises that discharge the guard and the row-run class. The annotation is one approved IR specification
change: `structured_attributes_validb` admits it on `scf.for`, the normalized printer prints it and the public JSON
parser reads it.

The packed kernel is a new guard-free native machine, `spec/machine/Tf32ConvPacked.v`. Its instruction chains,
fragment layout, operand words, epilogue, block assignment and publication are those of the generalized
convolution machine; only the slots of a tile differ. `analyses/tf32conv/Tf32ConvPackedRuns.v` proves the index
facts of the packing: every published index is an active output, a tile publishes each of its outputs once,
every active output belongs to exactly one tile and slot, and each scalar output of an active slot is the native
chain of its pair's one-slot tile of the generalized machine. With these, the run results of the generalized
machine hold for the packed machine: a finished run exists, every maximal run is finished, and it publishes every
active output once within `tg_output_budget` of its source chain. Progress uses a proof device with the
generalized machine's guard and declared-source fallback; under value premises its runs are the packed machine's
runs.

`source_api_tf32_row_conv_packed_refinement` (numerics/output/Tf32RowConvRefinement.v) is the packed form of
`source_api_tf32_row_conv_refinement`, and a pipeline stage that requested packed tiles declares the packed
machine (`tr_pipeline_packed`, numerics/output/Tf32PipelineStage.v). The device premises
`a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds` remain explicit hypotheses. Correspondence
between the emitted MLIR/PTX and the machine remains the repository's external printer and backend boundary. No
axioms or device hypotheses are added.

Unannotated requests keep the rectangle kernel by construction. The historical emission comparison in
`study/compiler_requests/rowrun-packed-tiles` checks them against an independently built compiler at the PR base.
