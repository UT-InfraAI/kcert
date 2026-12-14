# Pre-rounded, flag-gated TF32 direct convolution (design G2)

`contraction.tf32_window_prerounded [grid]` is an explicit alternative to `contraction.tf32_mma [grid]` for the
padded unit-stride direct convolution class without a bias (`emit/Tf32ConvPrinter.v`, `tp_classb`). It adds the
typed advisory annotation `kcert.window_prerounded = 1 : i32` (its own key, an IR spec change in
`spec/ir/NormalizedStructured.v`) to the serial outer loop and composes the exact `contraction.tf32_mma` mapping.

## The kernel

The selected kernel (`tp_native_body`) reads two flag words once: the last element of the input view and of the
weight view. A stage that uses it gives its views one extra word past the data (N + 1 and K_w + 1 words), so the
flag never overlaps a data word. When both flags are the word 1.0 (`0x3f800000`) every tile runs the fast tile
loop: the staged words are read as they are, with no rounding pass, no guard fold, no vote and no fallback.
Otherwise every tile runs the earlier guarded kernel (rounding, per-tile guard, exact fallback) on the same words.
The branch is launch-uniform and on the device; there is no host branch.

Measured on the A100 (batch 10, VGG and AlexNet layers), the in-loop rounding pass and guard fold cost 25-35% of the
earlier kernel: a read-only guard fold alone costs almost all of it, so the guard is moved out of the kernel into the
flag (bench/problems/kernelbench_conv_standard/prerounded.py).

## What is proved

- `spec/machine/Tf32ConvFlagged.v`: the flag-gated machine. With both flags set, the native chain over the words as
  they are (no `tf32_rna_word`); otherwise the guarded machine's tile values.
- `spec/problem/ValuePremise.v`: the flagged premise (`flag_premise_valid`): when the flag element of a view loads as
  1.0, every element of the view is a tf32-rna/v1 fixed point with |x| < 2^56. Its host checker is sound and
  complete (`check_flag_premise_sound`, `check_flag_premise_complete`).
- `analyses/tf32conv/Tf32ConvFlaggedRuns.v`: under the premise the flag-gated machine's tile values, steps and runs
  are the guarded machine's (`tf_run_iff`), so every output, budget and progress theorem of the guarded machine holds.
- `numerics/output/Tf32ConvPreroundedRefinement.v`: the source-API theorem (`source_api_tf32_conv_prerounded_refinement`)
  under the flagged premises of the caller.
- `numerics/output/Tf32PipelineStage.v`: the mixed-pipeline stage (`tp_mixed_stage`, policy
  `PipelineTf32FlaggedPolicy` in `core/MixedSourcePipeline.v`): its relation is the convolution stage relation when
  the flagged premises hold on the memory the stage reads.
- `analyses/numerics/Tf32ConvPrerounded.v`: with workspaces `rna(W)` and `rna(X)` the source chain and the budget over
  the workspaces are those over the caller's words (`tp_workspace_output_related`).

## What is at the trust boundary

- That the exact stages of `prerounded.py` (flag levels and rounding) write `rna` of the caller's words and a flag
  that satisfies the premise. They are ordinary exact sources, but their semantics is not proved to establish the
  premise (as `PresplitStage.presplit_written`); `tf32_prerounded_check.py` checks every flag level and workspace word
  natively against the host model, including adversarial words.
- The printed text and its correspondence to the machine (the flag reads, both tile loops and the branch), as for the
  other TF32 kernels.

## Bitwise identity with today's kernel

With the flags set the fast path's instructions read exactly the words today's kernel reads after its rounding pass.
A raw word with magnitude in [2^56 - 2^43, 2^56) passes today's guard but rounds to 2^56 (`flag_band_rounds_out`): its
flag is clear and the tiles whose guard reads it fall back to the exact source chain, where today's kernel takes its
native chain. Outside that band the outputs are bitwise equal to today's kernel.
