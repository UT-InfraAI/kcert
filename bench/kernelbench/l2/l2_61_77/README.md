# KernelBench Level 2 #61 and #77

The loader verifies both Models from the pinned [KernelBench revision](https://github.com/ScalingIntelligence/KernelBench/tree/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2). Both use unit-stride, unpadded ConvTranspose3d from 64 input channels to 128 output channels. The pinned eager and compiled convolution paths use TF32 on the recorded A100. Survey

| Problem | Input and kernel | Model SHA-256 |
| --- | --- | --- |
| #61 | `[16,64,32,32,32]`, 3³, bias-free | `6ba34e37873d2f6221865d43dc9e73fe1b0f8db4b5ad82f2d9071a38beae9a22` |
| #77 | `[16,64,16,32,32]`, 5³, biased | `cc3dcfba9cd5526d515917bbae7ee2af7d7694322a91a96a4461e73ec8a6278b` |

## Layout and arithmetic

An exact tiled transpose writes NDHWC input words. Exact packing takes each output depth as a 2D image, with the depth tap and input channel in the last axis. It zero-fills absent depth positions and flips the weight taps into `(output channel, height tap, width tap, depth tap, input channel)` order. The registered NHWC row-run `contraction.tf32_mma` consumes the packed views. Its v2 contract requires finite input and weight words below magnitude 2⁵⁶. Original confirmations check that premise, and the compact native matrix uses finite words including signed zeros, subnormals and rounding ties. The real depth/tap identities cover term membership and order permutation. Finite error checks transport the changed FP32 contraction order.

- #61 has 1,728 terms per output. One row-run contraction produces the depth-major workspace. An exact reorder restores NCDHW. Shift sampling, moments and the final affine GroupNorm reuse the ReLU expression in place. Group moments fold height, then channel/depth, then width.
- #77 has 8,000 terms per output. Two distinct admitted row-run producers take 32 input channels and 4,000 terms each. The reorder adds the two partial words, adds channel bias, then scales by two in FP32. The shifted moment folds retain each batch/channel spatial first moment. A further batch fold supplies the training BatchNorm statistics. The real affine-mean identity moves the spatial mean ahead of normalization, while FP32 transport accounts for the rounded partial sums and normalization order. The final operator returns `[16,128,1,1,1]`.

The #77 training denominator uses biased variance plus epsilon. The returned running variance uses the unbiased Bessel correction. The caller commits the next running vectors and increments the signed i64 counter with a representable nonnegative successor. Both caller transitions are tested against eager. Timing includes producing the next running vectors. The caller commit and counter bookkeeping sit outside the resident device scope. [Torch BatchNorm module](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/torch/nn/modules/batchnorm.py)

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_61_77/ChainPolicy.v) proves the wrapped depth address, packed channel and reversed tap identities, real term permutation and split, ReLU transport, and finite output bounds. It reuses the existing shifted-moment and running-state bounds. The original numerical certificate compares every native contraction word with its FP64 rounded-product envelope and checks exact integer source-budget samples. It evaluates normalization bounds against the real functions of the declared TF32-rounded operands with explicit FP64 slack. The independent pinned eager comparison checks each final output at `atol=rtol=1e-4`. Compact fixtures compare every supported contraction word with both exact integer budgets.

## Calls and measurement

The original runner binds the same input and Model parameters for the pipeline, eager and warmed `torch.compile(fullgraph=True)`. It checks full, partial and zero activity, every stage word, immutable input and parameter words, inactive bytes and guards. It repeats the checks after poisoned CUDA graph replay and after timing. Packing remains active at zero convolution rows. A partial #61 caller covers complete packed batches for the requested original row prefix. The #77 partial caller updates the full training state and publishes a prefix of pooled output.

The #61 development screen with rounded flipped weights and the existing padded direct convolution passed eager. It took 9.40 ms with events and 9.39 ms on graph replay. The depth-packed row-run variant reduced the event pipeline to 5.13 ms and passed all outputs. Contraction took 3.36 ms, compared with 3.46 ms for the complete compiled graph. Packing, output reorder and normalization account for most of the remaining gap. The staged phase request was refused at the original #61 shape. #77's two-slice pre-layout sources passed intake and were refused at native selection. Four direct slices admitted. The row-run route selected a native contraction with two slices.

## Depth-packed results

| Problem | Seed | Events KDSL / eager / compile (ms) | Graph KDSL / eager / compile (ms) | Events | Graph |
| --- | ---: | ---: | ---: | ---: | ---: |
| #61 | 20261026 | 5.129 / 4.618 / 3.732 | 5.110 / 4.519 / 3.475 | 0.728× | 0.680× |
| #61 | 20261154 | 5.148 / 4.630 / 3.750 | 5.121 / 4.527 / 3.480 | 0.728× | 0.679× |
| #77 | 20261026 | 11.103 / 14.088 / 13.199 | 10.999 / 13.978 / 12.939 | 1.189× | 1.176× |
| #77 | 20261154 | 11.108 / 14.028 / 13.087 | 11.075 / 13.943 / 12.894 | 1.178× | 1.164× |

#77 wins on both seeds and in both scopes. The depth-packed #61 recipe passes all numerical and eager checks and trails the compiled baseline.

**Labels.** #77 is a **win, certified to a proved bound** (at most 1,232× the tolerance; measured error against the
real Model at most 0.0066× the tolerance). The depth-packed #61 recipe is **below baseline, certified to a proved bound** (at most 382× the
tolerance; measured error at most 0.30× the tolerance). Values are the worst over both seeds in
original-runs.json. Both ratios use the faster of pinned eager and warmed compile in the same scope.

Each compact native and modeled matrix checks 12 callers across uniform, zero, rounding and finite-edge families. Memcheck, racecheck and synccheck repeat the native matrix with the immutable receipts. The original summaries, validation and manifest accompany the raw evidence.

The integration record binds the fresh compiler and audit on merged main. The two integrated caller recipes reproduced the measured source, contract and emission hashes for all 24 stages. The timing records retain the compiler identity used for measurement.

## #61 direct-volume parity

The direct-volume recipe transposes the input to NDHWC, writes a two-word zero border on each spatial axis, and reverses the weight taps into `(output channel, depth tap, height tap, width tap, input channel)` order. Flattening the width and input-channel axes gives the checked packed row-run convolution a contiguous 16-word copy at each step. The contraction publishes NCDHW directly for the existing ReLU and GroupNorm stages.

| Seed | Events KDSL / eager / compile (ms) | Graph KDSL / eager / compile (ms) | Events | Graph |
| ---: | ---: | ---: | ---: | ---: |
| 20261026 | 3.620 / 4.701 / 3.829 | 3.594 / 4.527 / 3.489 | 1.058× | 0.971× |
| 20261154 | 3.621 / 4.733 / 3.957 | 3.585 / 4.519 / 3.477 | 1.093× | 0.970× |

Both seeds reach **parity, certified to a proved bound** on the A100 80GB PCIe in physical GPU 0 on h100-host. All 80,494,592 outputs per seed pass the pinned eager comparison and the composed bound. The worst measured error against the real computation is 0.294× tolerance. The conservative bound reaches 382.01× tolerance. The TF32 instruction claim retains its explicit A100 conformance hypothesis. The checked, rounded inputs and weights contain zero subnormal words on both seeds. Evidence and compiler identity Current main replay

Run `experiment.py --problem 61 --mapping volume --graph-timing --grid 216` with the pinned Models and seeds shown above. Use `small.py --problem 61 --mapping volume` for compact modeled, native and caller checks. The confirmation GPU is selected with `CUDA_VISIBLE_DEVICES=0` and `KCERT_BENCH_DEVICE=cuda-uuid:redacted`.

## Reproduction

Activate the pinned native toolchain, fetch the pinned Models into `$models` and select the recorded A100 with `CUDA_VISIBLE_DEVICES=1`. The native runners hold `/tmp/kcert-gpu.lock` for each physical build or run.

```sh
make -j8 proof
python3 extract/build_public.py --backend native --destination "$build"
export KCERT_SOURCE_CORE="$build/public-native/source_core"
for problem in 61 77; do
  for seed in 20261026 20261154; do
    python -I -B bench/problems/kernelbench_l2_61_77/experiment.py \
      --problem "$problem" --seed "$seed" --graph-timing --upstream "$models" \
      --output "$results/original" --label "l2-$problem-original-$seed"
  done
  python -I -B bench/problems/kernelbench_l2_61_77/small.py \
    --problem "$problem" --mapping rowrun --output "$results/modeled-$problem"
  python -I -B bench/problems/kernelbench_l2_61_77/small.py \
    --problem "$problem" --mapping rowrun --callers --output "$results/callers-$problem"
  python -I -B bench/problems/kernelbench_l2_61_77/small.py \
    --problem "$problem" --mapping rowrun --native --output "$results/native-$problem"
done
```

Each sanitizer uses the corresponding compact native receipt.

```sh
for problem in 61 77; do
  for mode in memcheck racecheck synccheck; do
    timeout 420s compute-sanitizer --launch-timeout 300 --target-processes application-only \
      --error-exitcode 86 --tool "$mode" python -I -B \
      bench/problems/kernelbench_l2_61_77/small.py --problem "$problem" --mapping rowrun --native \
      --reuse-native "$results/native-$problem" --output "$results/$mode-$problem"
  done
done
```
