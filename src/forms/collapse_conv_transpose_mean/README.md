# Depth collapse: ConvTranspose3d → mean(dim=D) as ConvTranspose2d

A transposed convolution is linear in its input, so a depth mean after it can be moved in front of it. The mean of the `O` output depths equals the bias plus a 2-D transposed convolution over depth-summed planes, divided by `O`. That 2-D convolution does about `O` times fewer multiply-adds. This directory proves the rewrite for every shape and every per-axis stride, padding, dilation and output size, then bounds its FP32 implementation. The pass is `Session.expand(conv, via="collapse_conv_transpose_mean", through=mean, ...)` under `fp32-reassociated-conv/v1` (see [Pass](#pass)).

## Real identity ([DepthCollapse.v](DepthCollapse.v))

`ct_tap` is PyTorch's transposed convolution along one axis: output `o` receives input `i` through tap `k` exactly when `i*stride + k*dil = o + pad`. `ct3_output` is one output channel of `ConvTranspose3d` (groups = 1), and `ct3_depth_mean` is its `mean(dim=D)` over the `O` output depths. Output padding enters only through `O`.

- `ct_depth_sum`: summing a depth tap over the `O` output depths gives `ct_plane`, the sum of the input depths whose output depth falls in `[0, O)`.
- `ct_collapse_mean` (any padding): the depth mean equals `bias + ConvTranspose2d(x2, w2)/O`, with `IC*KD` channels. Channel `c*KD + kd` holds the plane of tap `kd` of input channel `c` (`collapse_input`) and the weight `w[c, :, kd]` (`collapse_weight`).
- `ct_collapse_mean_no_crop` / `_b`: when no tap is cropped, every plane is the full depth sum. Then the depth mean equals `bias + ConvTranspose2d(x.sum(D), w.sum(kd))/O`, over `IC` channels. This is the issue's `W2d = sum_kd(W3d)/D` form, with the input summed over depth as well. The decidable condition `ct_no_crop_b` is: depth padding 0 and `(n-1)*stride + (KD-1)*dil < O`. With depth padding 0, every PyTorch output depth satisfies it. KernelBench L2 #13 uses kernel 3, stride 1, padding 1, so its taps are cropped and it needs the general form. Its three planes are those of the hand-written [DepthMeanPolicy.v](../../policies/kernelbench_l2_softmax_conv/DepthMeanPolicy.v), which this generalizes.

## FP32 bound ([DepthCollapseFp32.v](DepthCollapseFp32.v))

The collapsed computation of one output:
1. Each depth plane is an FP32 sum from +0, in depth order. Cropped depths contribute +0.
2. In the uncropped form, the weights are also summed over `kd`.
3. An FP32 FMA chain from +0 runs over the `C*KH*KW` channel-tap products, enumerated by `dc_flat`. Operand `a` is the gathered plane word, operand `b` the weight word.
4. The chain result is divided by the word `O`, then the bias word is added.

- `dc_epilogue_error`: for any collapsed 2-D problem whose operands are within known errors of the exact ones, the output word is finite. Its distance from `ct2/O + bias` is at most `dc_bound_gen`. That bound is the FMA chain envelope `((1+u)^K-1)Σ|ab| + K(1+u)^K·2^-150`, plus the operand errors carried through the products (`Ea|b| + (|a|+Ea)Eb`), divided by `O`, plus one rounding each for the division and the bias addition.
- `dc_collapse_fp32_error` (uncropped): `dc_bound`. Each input and weight sum adds `((1+u)^n-1)Σ|·|`.
- `dc_collapse_cropped_fp32_error` (any padding): `dc_bound_cropped`. Weights are the original words, so their error is zero.

Both theorems compare the output word with the depth mean of the exact real `ConvTranspose3d` of the same input, weight and bias words. The premises are finiteness, the absence of overflow, and two index maps: the gather of operand `a`, and the weight word of operand `b`. The emitting stages determine those maps. They are what an expansion checker has to establish.

The main theorems depend only on the standard real-number axioms of the Rocq standard library (`sig_forall_dec`, `sig_not_dec`, `classic`, `functional_extensionality_dep`), the same set as `PolicyChains.policy_fma_chain_error`.

## Numerical check

`ct_collapse_mean` was checked in fp64 against `torch` `conv_transpose3d(...).mean(2)` on 105 combinations of depth kernel, stride, padding, dilation and output padding. 44 of them are uncropped and were also checked against the `x.sum`/`w.sum` form. The worst relative difference was 4.6e-16. At L2 #13's original shape `[16, 16, 32, 128, 128]` on the A100, the collapsed FP32 form is within 1.1e-7 of the fp64 reference. The original cuDNN FP32 path is within 4.6e-8. The collapsed form runs in 3.9 ms against 165 ms for torch's `ConvTranspose3d` + mean.

`dc_bound_cropped` was evaluated at that shape with batch 4. Its maximum is 3.5e-5, and the largest measured error is 0.4% of the per-output bound. torch's accumulation order differs from the proved chain, so this ratio is indicative only.

## Pass

`expand(conv, via="collapse_conv_transpose_mean", through=mean, b=, ic=, oc=, d=, h=, w=, kd=, kh=, kw=, sd=, sh=, sw=, pd=, ph=, pw=, dd=, dh=, dw=, opd=, oph=, opw=, bias=True)` replaces the two adjacent stages (transposed convolution writing `t`, depth mean reading `t` and writing `y`) with three:

1. `<conv>_ctm_planes`: `x2[b, c*P + k, h, w]`, an FP32 sum from +0 over depth, masked by tap `k` when cropped;
2. `<conv>_ctm_weights`: `w2[c*P + k, o, kh, kw]`, the tap sum (uncropped, `P = 1`) or `w[c, o, k]` (cropped, `P = KD`);
3. `<conv>_ctm_conv2d`: the 2-D transposed convolution as an FMA chain from +0 over `(channel, kh, kw)`, then `/ O` and `+ bias`.

`P` is 1 exactly when `ct_no_crop_b` holds. The Python synthesizer (`kcert/synthesize/expand.py`) is untrusted. The worker runs two Coq checks, both extracted from [core/ProgramExpandCollapse.v](../../core/ProgramExpandCollapse.v):
- `program_expand_range_graph_check` replaces a range of stages (here 2). Fresh buffers must be internal and unique. Candidates read only the range's reads or fresh buffers, and write only the range's writes or fresh buffers. Every range write the candidates drop (here `t`) must be dead afterwards, which the subgraph liveness check confirms. The spliced program must be admitted.
- `program_expand_collapse_ctm_check` checks the per-axis geometry against PyTorch's rules and requires `O <= 2^24`, so the divisor is an exact FP32 word. It checks every buffer extent and the stage views against the stated shape, and checks the plane count against `ct_no_crop_b`.

As with the other `expand` families, the check covers the graph, the shapes and the plan, not the bodies of the original stages. It does not prove that the replaced stages compute a `ConvTranspose3d` and a mean. The theorems above bound the candidate stages against the exact depth mean of the stated shape.

`test/session/test_collapse_conv_transpose_mean.py` expands a cropped and an uncropped case. It executes both against the original pipeline and an fp64 reference, replays them from the recipe, and covers the refusals.

## GPU form

With `batches=<index parameter holding B>`, unit 2-D stride and dilation, no 2-D output padding and `p < K` on both 2-D axes, the default `form="auto"` emits four stages that the existing passes lower:

1. `<conv>_ctm_planes`: the same depth sums from +0, written as planes `[B, C, H + 2P'h, W + 2P'w]` with `P' = K - 1 - p`. Each plane is spatially reversed and has a zero halo. Its rows (`B*C*Hp`, a caller scalar `batches * C*Hp`) and columns carry the depth fold, which `loop.map_output_folds` maps.
2. `<conv>_ctm_weights`: `w2[o, c*P + k, kh, kw]`, the tap or the FP32 tap sum from +0 (unrolled). It is flat, so `loop.parallelize` and `loop.vectorize` apply.
3. `<conv>_ctm_conv2d`: the strict direct-convolution template of `contraction.ordered_fp32_conv` (#434) over the reversed planes, with rows the caller scalar `batches * OC`. With unit stride, the direct convolution at output `(OH-1-oh, OW-1-ow)` and tap `(kh, kw)` reads the plane word at `(oh + ph - kh, ow + pw - kw)`: the transposed tap of the serial form. The halo supplies the +0 words of absent taps. Term `t = c*KH*KW + kh*KW + kw` is `dc_flat`, so the FMA chain is the one `dc_epilogue_error` bounds, with `fma(w, x, acc) = fma(x, w, acc)`. The output is written reversed.
4. `<conv>_ctm_epilogue`: `y[r, p] = fl(fl(acc[r, OHW-1-p] / O) + bias)` (`loop.parallelize`, `loop.vectorize`).

Flipping the weights instead of reversing the planes would change the chain's term order, which the theorems do not cover. The checker's GPU branch (`ctm_gpu_axisb`, `ctm_gpu_padded`) adds the padded plane extent, the internal `acc` buffer and the four-stage read/write structure. Extents are computed as `Z` products of their factors (`ctm_z`), because `Z.of_nat` of L2 #13's 536,870,912-word intermediate overflowed the worker's stack.

The end-to-end source, schedule and A100 benchmark for KernelBench L2 #13 are in study/compiler_requests/ctm-l2-13. `test/session/test_collapse_ctm_gpu.py` covers both forms: expansion against the original pipeline, the full lowering and replay, and execution against FP64 PyTorch on a GPU.

## TF32 form

`form="tf32"` (explicit; same 2-D conditions and `batches` as the GPU form) emits three stages under `fp32-collapse-tf32-conv/v1`:

1. `<conv>_ctm_planes`: the depth sums from +0 in natural layout `[B, C, H, W]`, rows `(b, c, k)` with the depth fold inside (masked by tap `k` when cropped). `loop.map_output_folds_tiled` lowers it.
2. `<conv>_ctm_weights`: `w2[c*P + k, o, kh, kw] = fl(w / O)`, or `fl(fl(tap sum) / O)` uncropped (`loop.parallelize`, `loop.vectorize`).
3. `<conv>_ctm_conv2d`: the TF32-faithful gather form of the stride-1 ConvTranspose2d, instruction for instruction the source of the L1 conv-transpose packages (flipped-weight index, padded window `P = K - 1 - p`, inline RNA rounding of both operands), with the bias added after the chain. `contraction.tf32_mma` lowers it to A100 tensor cores under `a100-tf32-mma/v1`. The session keeps `fp32-collapse-tf32-conv/v1` as an upstream policy of the lowered stage, so the two budgets add.

`DepthCollapseTf32.v` bounds the form against the real `ct3_depth_mean + bias`: `dct_collapse_cropped_tf32_error` (one plane per depth tap) and `dct_collapse_tf32_error` (tap-summed weights). The bound adds the masked FP32 depth folds, the FP32 weight division (and tap sum), the TF32 RNA operand rounding (`sg_rna_real`) and the FP32 FMA chain with its bias add (`policy_fold_error`). It uses no axioms beyond the four reviewed ones (`ci/floating_foundation_policy.json`).

The checker binds the form to the label: with `fp32-collapse-tf32-conv/v1`, `program_expand_collapse_ctm_check` accepts only the three-stage form, and only with unit 2-D stride and dilation, no output padding and `p < K`. It refuses the four-stage GPU form under that label. Under any other label the serial and GPU forms are checked as before.

On the A100 the TF32 form measures about 1.03 ms at L2 #13's shape. The planes stage (~0.42 ms) and the conv (~0.39 ms) dominate; the planes stage reads `x` once per depth tap. A single-pass planes kernel needs a new pass, because `loop.parallelize` refuses several stores per iteration.

## Status

Done: the real identity, the FP32 bounds, the `expand` pass with its Coq checks, the GPU form lowered by `contraction.ordered_fp32_conv` and the loop passes, and the TF32 form with its bound, lowered by `contraction.tf32_mma`.

Not yet done:
- A checker that recognizes the original stage bodies, which would bind the bounds to the source pipeline.
- Plane sums cheaper than three masked sums. Today's L2 #13 recipe computes one total and subtracts the edges, which is a different FP32 computation.
