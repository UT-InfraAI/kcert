# Direct FP32 convolution to Winograd

`contraction.winograd_f2x2_3x3/v1` recognizes a serial, strict binary32 FMA chain starting at positive zero. The forward path accepts the #434 valid-window source with ordinary contiguous `[OC, IC, 3, 3]` weights. The transposed path accepts the #453 grouped, explicit-phase source, including the stride-one direct gather for KernelBench #71. Its effective low padding is `2 - transpose_padding`. Both paths require a 2D 3×3 filter, one group, unit stride and dilation, and even output dimensions.

The caller declares a `kcert.source-contract/v2` finite-magnitude premise with `magnitude_below_power <= 20` on both the input and the weights. The pass also checks `IC <= 2^20`. The per-output bound adds the direct FMA error and the Winograd error against the same real correlation. It uses the magnitudes of the caller's actual words, including padding at the edge of a tile. Zero and subnormal operands are supported.

```python
proposal = compiler.propose("contraction.winograd_f2x2_3x3", [], integers=[2, 1, 216])
with compiler.apply(proposal) as plan:
    receipt = plan.build(output_directory)
    observed = plan.execute_native(receipt, caller)
```

The three launch integers follow #466. Its fused printer requires 32 output channels, a multiple of eight input channels, even input height, and input width divisible by four. The public plan also checks that the chosen launch actually emits the fused kernel. For forward convolution, the first launch copies each FP32 word into a private `IC * OC * 9`-word allocation, swaps the two channel axes, and reverses the tap. Transposed convolution takes one launch. The original caller keeps its argument list. Reapplying the proposal in a fresh original session lets `plan.replay(record)` check the original source, launch, weight layout, and component pipeline.

`winograd_pass_preserves` transfers admission to the generated consumer under the original signature. `winograd_prepared_gather_outputs` and `winograd_prepared_forward_outputs` relate the words published by #466 to the recognized direct source words. The forward theorem appends a fresh, dense FP32 workspace for the producer and proves that the original caller’s inputs and value premises carry over to the extended memory. The shared v2 relation specializes to the existing complete-memory numerical contract when the premise list is empty. The Winograd instances, `winograd_gather_contract` and `winograd_forward_contract`, compare each original source word with a word published by a finished native run. The exact component mappings and binary resource checks use the existing source pipeline. [Admission](Extension.v) · [Packing execution](../../analyses/winograd/PackedFilter.v) · [Numerical refinement](../../numerics/output/DirectWinogradRefinement.v) · [v2 contract instances](../../numerics/output/WinogradPassContract.v)

The public regression exercises both layouts, fresh-session replay, and the typed refusal cases. The #71 A100 check starts from the direct source and compares every output with a strict direct FMA oracle and the pinned eager model on both seeds. Public regression · A100 accuracy check
