# The row-run TF32 convolution with a scalar epilogue and a phase-interleaved store

`contraction.tf32_row_conv_interleave/v1` accepts `[grid]` (1 to 65535), with empty sites and strings, as
`contraction.tf32_row_conv_epilogue` does. Use the `a100-tf32-mma/v1` policy, a v2 contract whose value premises cover
the input and the weight, and request `contract-facts` native emission.

## Accepted source

A stride-2 transposed convolution runs as phase convolutions. Each phase stage is a bias-free row-run convolution whose
rows pair the `SW` width phases of an output channel (`row = image*OC + wp*OCT + c`, `OC = OCT*SW`) and whose positions
are the phase's `HQ x WQ` pixels. The source is the epilogue source of
[contraction.tf32_row_conv_epilogue](../tf32_row_conv_epilogue/README.md) whose single store goes to the phase's
interleaved NCHW output position instead of `obase + p`
([Tf32ConvInterleaveTemplate.v](../../analyses/tf32conv/Tf32ConvInterleaveTemplate.v)):

```
sum = for t < TERMS iter_args(acc = +0.0) { ... }
E                                                   (the epilogue)
wp = channel / OCT; c = channel % OCT; img = r / OC; qh = p / WQ; qw = p % WQ;
outidx = ((((img*OCT + c)*HQ + qh)*SH + HP)*WQ + qw)*SW + wp     (in that order, one op per instruction)
output[outidx] = value
```

`OCT`, `WQ`, `HQ`, `SH` (at most 4096), `HP` and `SW` are root index constants with `OC = OCT*SW`, `OP = HQ*WQ` and
`HP < SH`. The epilogue language and its checks are the epilogue stage's (`ScalarEpilogue.v`). The H100 L2 #16
rational Mish uses `fp32-exp-hw/v1` and `fp32-div-hw/v1` under `fp32_hardware_documented` and the operand and
intermediate conditions of `l47_mish_local`. The stage declares the hardware-word contracts when present.
The check includes the convolution template check of the projection
(epilogue and index removed, storing `sum` at `obase + p`).

## Native kernel

The guard-free row-run kernel of Tf32RowConvPrinter.v, rectangle tiles. The store
hook gains an optional address (`trh_address`); without one (every existing stage) the text is unchanged. With the hook
of Tf32RowConvInterleavePrinter.v, each published word prints, before its
guard, the epilogue stage's text on the word (`tre_prepare`) and the interleaved index of its guarded row and position
(`tri_index_text`, the source's instructions); the guarded store then stores each epilogue word alone at its index.
The plan also requires that the output view hold every index of the accepted rows (`tri_address_extentb`).

## Proof

- The pass is the proved output-fold mapping: complete-memory refinement (`tf32_row_conv_interleave_complete_memory`).
- [Tf32ConvInterleaveIndex.v](../../analyses/tf32conv/Tf32ConvInterleaveIndex.v): `tgi_decode_address` recovers the row
  and the position from an address, so the map is injective (`tgi_address_injective`); every address of the first
  `rows` rows is below `((rows-1)/OC + 1)*span`, and every intermediate of the index computation below the address.
- [Tf32ConvInterleaveEvent.v](../../analyses/tf32conv/Tf32ConvInterleaveEvent.v): one source event (the fold and the
  epilogue as in the epilogue stage, the fifteen index instructions, the store at `tgi_address`);
  [Tf32ConvInterleaveKernel.v](../../analyses/tf32conv/Tf32ConvInterleaveKernel.v): the whole source run
  (`tgi_source_kernel_bytes`, the epilogue stage's payload written at `tgi_index_address`).
- [Tf32RowConvInterleaveRefinement.v](../../numerics/output/Tf32RowConvInterleaveRefinement.v):
  `source_api_tf32_row_conv_interleave_refinement_views_at` (and the A100 instance by conversion), with the
  injectivity of the indices (`tri_index_address_injective`) and their bound by the output view.
- [Tf32PipelineStage.v](../../numerics/output/Tf32PipelineStage.v): `tri_mixed_stage_sound(_at)` and
  `tri_mixed_stage_progress(_at)`, relation `tf32-row-conv-interleave-output-budget/v1`: under the value premises the
  interleave is injective on the stage's outputs and there are words, each within `tg_output_budget` of its chain,
  whose epilogue the stage writes at the interleaved index while the source writes the epilogue of the chain there.
  The checker's premised branch tries `tri` last (an interleave recipe is never an epilogue or plain recipe), so every
  existing stage keeps its branch; `source_mixed_pipeline_bound_check_sound`, its profile form and `_h100` cover it.

No Axiom, no Admitted, no new hardware premise; the device premises enter as hypotheses, as for `tr` and `tre`. No
A100 theorem statement changed.

## Evidence

study/compiler_requests/h100-l2-phase-interleave.
