# KernelBench L1 convolutions with an FP32 reference (#434): exact FP32 schedules for #54, #59, #71, #72

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264) and [#434](https://github.com/ut-infraai/kcert/issues/434), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234).
For these four convolutions, cuDNN picks FP32 kernels even with TF32 allowed. The pinned reference is therefore FP32, and a TF32 relation fails the pinned `allclose(atol=rtol=1e-4)`. Only an exact FP32 source can pass it.

| L1 | Problem | Reference kernel (eager, pinned defaults) | Registered exact schedule | KDSL / eager / compile (ms) | Label |
|---|---|---|---|---|---|
| [54](../conv_54/README.md) | Conv3d 3→64, 3×3×3, `[16,3,64,64,64]` | `implicit_convolveNd_sgemm`, FP32 | `contraction.ordered_fp32_conv [64,128,24,16,64,2,1]` | 3.38 / 6.52 / 6.82 (seed 26), 3.39 / 6.52 / 6.79 (seed 27) | **win 1.92×** |
| [59](../conv_59/README.md) | Conv3d 3→64, 3×3×1, `[16,3,256,256,10]` | `implicit_convolveNd_sgemm`, FP32 | `contraction.ordered_fp32_conv [64,128,16,16,64,2,1]` | 3.08 / 9.02 / 9.44 (seed 26), 3.22 / 9.23 / 9.31 (seed 27) | **win 2.87×** |
| [71](../conv_transpose_71/README.md) | ConvTranspose2d 32→32, 3×3, `[8,32,512,1024]` | cuDNN winograd, FP32 | `loop.map_output_folds_tiled [rows,256,1]` (#432) | 55.0 / 3.37 / 4.49 | below 0.06× (ceiling 0.85×) |
| [72](../conv_transpose_72/README.md) | ConvTranspose3d 32→32, 3×5×7, s2, g4, `[8,32,12,24,48]` | `convolveNd_dgrad_float_engine`, FP32 | `loop.map_output_folds_tiled [rows,256,2]` (#432) | 244.3 / 4.63 / 4.93 | below 0.02× (ceiling 16.3×) |

Seeds 20261026 and 20261027. The win ratios are the lower of the two seeds against the faster baseline (eager).

## #54 and #59: `contraction.ordered_fp32_conv`

The strict source is the [standard-convolution generator](../conv_standard/workload.py) with `rounded=False`, under the `exact` policy. Each output starts from `+0` and applies `IC*KD*KH*KW` FP32 FMAs `fma(w, x, acc)`, with `ic` outer and the kernel dims row-major inside.

The new pass `contraction.ordered_fp32_conv` ([guide](../../../../../docs/ORDERED_TILE_CONV.md)) maps it exactly through `loop.map_output_folds`. For its handle, contract-facts emission selects the ordered GEMM kernel of #252, with B fetched at the convolution's input addresses.

Soundness is `source_api_ordered_tile_conv_refinement` in [OrderedTileConvRefinement.v](../../../../../src/core/OrderedTileConvRefinement.v). It is exact, has no device premise, and has 0 axioms.

The pinned eager reference turns out to be **bitwise equal** to the source chain at all 244,047,872 (#54) and 660,643,840 (#59) outputs. cuDNN's FP32 kernel applies the same term order.

### Original-shape results (experiment.py, evidence/original-*.json.gz)

For each problem and seed:
- **Construction:**
  - the candidate comes from public intake and the registered schedule, and the conv kernel is selected;
  - fresh-process replay is byte-identical;
  - the receipt-bound build is verified.
- **Output checks at full, OC+1 and 0 active rows:**
  - every output word is bitwise equal to an independent device source chain (exact FP64 product, TwoSum, round-to-odd, one FP32 rounding);
  - there are 0 pinned-allclose violations;
  - every input byte is regenerated and compared, and every weight byte, inactive output byte and 4096-byte guard is checked.
- **Timing:** against the actual pinned Model, eager and warmed `torch.compile(fullgraph=True)`, in matched resident device-event scopes, 2 rounds × 20 repetitions.

The table above gives the device-event medians.

### Small checks

- **Native (native_small.py, evidence/native-small.json):**
  - 260 complete callers against the integer-rational strict [oracle](../conv_standard/reference.py) (NaN by class), over the four [shapes](shapes.py) × 13 value families × rows {0, 1, OC+1, cap−1, cap};
  - the shapes cover 2D and 3D windows, one and two row tiles, a shifted last column tile, partial K windows, and both original tiles with their kernels;
  - every caller compares inactive outputs, guards, input and weight bytes.
- **Sanitizers (evidence/sanitizer.json):** memcheck reports 0 errors, racecheck 0 hazards and synccheck 0 errors.
- **CPU (run.py, evidence/checks.json.gz):**
  - the original intake is admitted under `exact` and the pass is accepted;
  - the TF32-faithful source is refused;
  - modeled source and mapped-candidate callers match the oracle, and fresh-session replay passes;
  - padding, stride, dilation, bias, 1D, TF32, transposed sources and invalid tiles are refused.
- **API test:** test_ordered_tile_conv_source_api.py.

### Tile sweep (#54, seed 20261026, 1 round × 5 repetitions; orientation only)

The GEMM kernel holds the next window's staged words in registers. Larger K windows therefore spill, unless the main window loop never runs (`TERMS/BK < 3`).

| Tile | Registers / stack bytes | #54 ms | #59 ms |
|---|---|---|---|
| `[64,128,8,32,32,4,1]` | 252 / 0 | 3.80 | 10.51 (255 / 328) |
| `[64,128,8,16,64,2,1]` | 252 / 0 | 3.73 | 9.64 (255 / 312) |
| `[64,128,16,16,64,2,1]` | — | — | **3.17** (71 / 0) |
| `[64,128,24,16,64,2,1]` | 255 / 160 | **3.33** | — |
| `[64,128,16,32,32,4,1]` | 255 / 816 | 7.72 | 3.78 (72 / 0) |

An unverified hand-written CUDA probe of the same exact order, with the whole weight in shared memory and one window, ran #54 in 3.17 ms and #59 in 3.39 ms.

## #71 and #72: exact-schedule ceilings (ceilings.py, evidence/fp32-ceilings.json)

An exact FP32 schedule applies every present source term as one FP32 FMA. At the A100's FP32 rate (108 SMs × 64 lanes × 1.41 GHz = 9.746·10¹² FMA/s), no exact schedule can be faster than `present terms / rate`.

- **#71:**
  - 38,654,705,664 present terms give at least **3.966 ms**, while eager winograd runs in 3.37 ms. The ceiling is 0.849× the faster baseline, so no exact FP32 schedule can reach parity.
  - The registered generic exact schedule of #432 runs in 55.0 ms (0.06×).
  - The implicit-GEMM pass does not apply: the gather form is padded (`P = 2`) and uses the transposed-flipped weight address.
- **#72:**
  - 2,767,564,800 present terms out of 23.8 G source term slots give **0.284 ms**, against eager's 4.63 ms (16.3× headroom). The source iterates all 840 terms per output, with `select` skips for the 7/8 that are absent.
  - The registered generic schedule runs in 244.3 ms (0.02×).
  - Reaching cuDNN needs the stride-class (sub-pixel) decomposition: a source in which each output phase iterates only its present taps, with a checked per-axis equivalence to the gather source. This was not attempted in #434.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
KCERT_TEST_EXECUTABLE=outputs/public-native/source_core python3 test/compiler/test_ordered_tile_conv_source_api.py
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_fp32/run.py --output OUT/checks
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_fp32/native_small.py --output OUT/native
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_fp32/experiment.py --problem 54 --seed 20261026 --output OUT/original
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_fp32/ceilings.py --output OUT/fp32-ceilings.json
```

The GPU runners take `/tmp/kcert-gpu.lock` for their builds, launches and measurements.
