# H100 device premises

This record holds the live Hopper device evidence for the `h100@v0` premises.
It also holds an A100 control run, because the subnormal-operand result below applies to the A100 premise as well.
Both TF32 `mma.sync` premises exclude subnormal operands (`mma_tf32_operandb`).

## Results

| Premise | Result | Worst case | Coverage |
| --- | --- | --- | --- |
| `h100_fp32_approx_instructions_conformance` (`ex2`, `rcp`, `lg2.approx.f32`) | **Validated** on H100 | 0 violations. The same maximum ratios as on the A100: `ex2` 0.865, `rcp` 0.487 (normal divisors), `lg2` 0.9815 of the declared bounds | All 2^32 words per instruction, plus the `exp`, `div` (`mul.rn(a, rcp(b))`) and `log` sequences; determinism over all 2^32 words |
| `h100_wgmma_tf32_documented_conformance` (20 allowances, zero-or-normal operands) | **Validated** on H100 | 0 violations. The largest error is 10.5% of the budget; no output needs more than 3 of the 20 allowances | 107,176,960 outputs of `m64n128k8` (two seeds, scale-d true and false, and a CUDA 13.0 build) |
| `h100_mma_tf32_numerical_conformance` (11 allowances; zero-or-normal operands) | **Validated on zero-or-normal operands** (violated on subnormal operands, which are excluded by `mma_tf32_operandb`) | Zero-or-normal tiles: 0 violations, at most 17.4% of the budget. Tiles with a subnormal A or B operand times a large partner: 588 of 2,365,312 outputs exceed it, needing up to 315 allowances | 2,895,616 outputs (the A100 case set, then a second seed with 16,384 random tiles and 2,048 subnormal-operand tiles) |
| `a100_mma_tf32_numerical_conformance` (A100 control, 10 allowances; zero-or-normal operands) | **Validated on zero-or-normal operands** (violated on subnormal operands, which are excluded) | The recorded A100 case set passes (32.4%). With 256 subnormal-operand tiles added, 113 of 563,072 outputs exceed it, needing up to 213 allowances | The A100 record's 530,304 outputs plus 32,768 |
| Visibility litmus tests (`runtime/litmus/test_litmus.py`) | **Pass** on H100 | 0 forbidden outcomes | 3 runs x 2 tests x 1,000 iterations, `sm_90a`, PTX ISA 8.0, pinned ptxas 12.3.107 |
| `h100_wgmma_sw128_shift_conformance` (shifted 128-byte swizzle `wgmma` descriptors, shifts 0..6; v2 base offset 0) | **Validated on GH200 (v2, base offset 0).** v1 (base offset `j`) was refuted on GH200 (all 24 premise rows mismatched). The restated v2 litmus passed on GH200 with 0 failures across 28/28 premise rows (5,505,024 elements, shifts 0..6, N=32/64, generic+TMA) and all 24/24 non-zero shift negative-control rows failed cleanly ([2026-12-16 record](gh200-2026-12-16/README.md)). Switch remains off (`wc_tap_reuse_adopted = false`) | 0 mismatches (5,505,024 elements) | N in {32, 64}, generic & TMA placement, shifts 0..6 (plus shift 7), 16 rounds |
| `h100_tma_bulk_store_conformance` (bulk tensor stores: reads before reuse, completion at exit, clipping) | **Validated on GH200 with confirmed probe sensitivity:** 16/16 protocol runs (986,350,080 words, 0 failures); `control-no-wait-read` failed 2/16 runs (16,022,416 stale-epoch words); `control-overwrite-after-issue` failed 16/16 runs (195,613,232 corrupted words); auxiliary sensitivity check confirmed both reads-before-reuse (20,236,800/20,889,600 poison words) and clipping guard (80 guard words changed) ([2026-12-16 record](gh200-2026-12-16/README.md)). Used by packed rank-3 stores; the direct-conv epilogue remains disabled (`wc_tma_store_adopted = false`) ([TARGET_PROFILES.md](../../TARGET_PROFILES.md)) | 0 failures (986,350,080 protocol words) | 4 edge/aligned shapes x 1 & 2 CTAs/SM x concurrent stream, 40 protocol rounds + sensitivity controls |
| `h100_tma_prefetch_conformance` (TMA L2 tensor prefetch of the in-kernel TN B map is a cache hint) | **Validated on GH200** (used for KernelBench L2-068): 4 stress rounds, 0 mismatches | – | L2-068 at grid 132, both seeds |
| `div.approx.f32` (not a premise, not used) | Documented 2-ulp statement **fails**, as on the A100 | **2.117 ulp** maximum (`0xf9ebe0f0 / 0xc26cfe69`), 2,701 pairs above 2 ulp | 8,430,545,594 checked pairs: 2^34 random pairs and the structured pairs |

## The device and the toolchain

- **Device:** NVIDIA H100 80GB HBM3 (SXM), UUID `GPU-REDACTED`, compute capability 9.0, VBIOS 96.00.DA.00.0C, driver 580.196.07 (CUDA 13.0), ECC on, MIG off, persistence off, application clocks not set (maximum SM clock 1,980 MHz).
- **Lock:** every device phase ran under `flock /tmp/kdv-h100-gpu0.lock`, one short hold per phase or chunk.
- **Primary builds:** made on a100-host with the pinned CUDA 12.3 `nvcc` 12.3.107 (`<cuda-toolkit>`, ptxas SHA-256 `90ef5911…0bd8`, the pinned file), then run on the H100.
  - TF32 probes: `-arch=sm_90a`.
  - FP32 sweeps: `-O3 -arch=sm_90`.
  - Litmus: the pinned ptxas 12.3.107, copied to `~/kdv/toolchain-12.3/bin` on the H100, `-arch=sm_90a`.
- **Cross-check builds:** CUDA 13.0.48 `nvcc` on the H100.
  - TF32 `wgmma`: `-gencode arch=compute_90a,code=sm_90a`.
  - TF32 `mma.sync`: `-arch=sm_90a`.
- **Native instructions in the SASS:**
  - `HMMA.1688.F32.TF32` ([mma-tf32-h100-probe.sass.gz](mma-tf32-h100-probe.sass.gz));
  - `HGMMA.64x128x8.F32.TF32` with `WARPGROUP.ARRIVE` and `WARPGROUP.DEPBAR.LE` ([wgmma-tf32-h100-probe.sass.gz](wgmma-tf32-h100-probe.sass.gz));
  - `MUFU.EX2`, `MUFU.RCP` and `MUFU.LG2` for the FP32 sweeps.

| Binary | Compiler | SHA-256 |
| --- | --- | --- |
| TF32 `mma.sync` probe library | CUDA 12.3.107 | `d8509ebfe8e6a35c7a1a4496dbb2b4cd4f3bc6990f0f9d70d3d53cc41f961c84` |
| TF32 `mma.sync` probe library | CUDA 13.0.48 | `df83479bf00262a4bb3464f3e17090353f3451d73f724f3d78f50b7287291dd9` |
| TF32 `wgmma` probe library | CUDA 12.3.107 | `ac74170c874daa3d7edcf514d4894bb282af1226fc1554b5adfdab2b69af24c9` |
| TF32 `wgmma` probe library | CUDA 13.0.48 | `5fc3724198bd952e54016a89c3e811dc92dbc3827783133520d36151094797e4` |
| `device_sweep` | CUDA 12.3.107 | `897cc46503214f05dff9ce732d92bc82b22f2d87b0e04a2f9b4dec49b89e02a9` |
| `determinism_sweep` | CUDA 12.3.107 | `0004388ce000d28ae17abfdfb3c1f98d8ec37a806882512172cd8498d51467c2` |

Each report records the SHA-256 of its sources, the library and the SASS, the compile command, the `nvcc` version, the GPU name and UUID, and the driver.
The raw data, the binaries, the logs and `nvidia-smi -q` snapshots are on NFS under `<outputs>/claude-h100-premises-588/` (`h100-workspace/`, about 200 MB).

## TF32 `mma.sync` (`h100_mma_tf32_numerical_conformance`)

[check_a100_mma_tf32_envelope.py](../../../test/native/check_a100_mma_tf32_envelope.py) `--profile h100@v0` builds [a100_mma_tf32_envelope.cu](../../../test/native/a100_mma_tf32_envelope.cu) for `sm_90a`.
It accepts only an H100 or H200 and checks the 11-allowance H100 envelope.
The default profile, `a100@v0`, keeps the A100 build and case set: rerun on GPU 1, it reproduces the A100 record exactly ([mma-tf32-a100-seed1-regression.json.gz](mma-tf32-a100-seed1-regression.json.gz): 530,304 outputs, worst 0.3236).

| Run | Tiles | Outputs | Violations | Worst error / budget (passing outputs) | Allowances needed |
| --- | ---: | ---: | ---: | ---: | --- |
| A100 case set, seed 20261025 ([report](mma-tf32-h100-seed1.json.gz)) | 4,143 | 530,304 | 0 | 0.158 | at most 2 of 11 |
| The same with CUDA 13.0 ([report](mma-tf32-h100-cuda13.json.gz)) | 4,143 | 530,304 | 0 | 0.158 | the same histogram |
| Plus 256 subnormal-operand tiles ([report](mma-tf32-h100-seed1-subnormal.json.gz)) | 4,399 | 563,072 | **60** | 0.987 | up to **213** |
| Seed 20261154, 16,384 random and 2,048 subnormal-operand tiles ([report](mma-tf32-h100-seed2-subnormal.json.gz)) | 18,479 | 2,365,312 | **588** | 0.9997 | up to **315** among the 256 listed |
| A100 control: A100 case set plus 256 subnormal-operand tiles ([report](mma-tf32-a100-seed1-subnormal.json.gz)) | 4,399 | 563,072 | **113** | 0.994 | up to **213** |

The other checks of the A100 record also hold on the H100:

- `cvt.rna.tf32.f32` agrees with `tf32-rna/v1` on all 2^32 non-NaN words.
- The instruction ignores the 13 low operand bits.
- All 2,048 outputs of the exactly representable tiles are bitwise exact.
- The 7 guard-rejected tiles give the same outputs as on the A100.

### The subnormal-operand violation

The A100 record's subnormal cases do not decide whether subnormal operands are handled exactly:

- in its subnormal operand, product and random families, every product with a subnormal operand is below about `2^-117`;
- an error of that size lies within the absolute noise term `2^-126` per allowance, or near it.

The probe's new `--subnormal-products N` option adds N tiles (off by default, from an independent generator, so the A100 case set is unchanged):

- one side (A for even tiles, B for odd tiles) has 60% subnormal TF32 words, with random 10-bit fractions, and 40% normal words with exponents 1 to 8;
- the other side has normal words with biased exponents 167 to 247;
- one tile in two has random normal seeds.

The products then range from about `2^-110` to `2^-6`.

On these tiles both devices exceed the envelope.
Every violating output has a subnormal operand in a product near the top of its norm.
The excess is relative: up to `3.7e-5` of the norm, about `2^-14.7`, which is 315 allowances of `2^-23` each.
The behaviour is not a flush: setting each subnormal operand to zero is far worse (see `wgmma` below).
The pattern is consistent with the hardware aligning products by their nominal exponent, as if a subnormal operand had a normalized significand, so that bits of the small terms are lost.
No such loss occurs on any tile whose operands are all zero or normal:

| Operands | H100 outputs | H100 worst / budget | A100 outputs | A100 worst / budget |
| --- | ---: | ---: | ---: | ---: |
| Zero or normal | 2,371,328 | 0.174 (at most 2 allowances) | 477,952 | 0.324 |
| Any subnormal A or B operand | 557,056 | violated, up to 315 allowances | 85,120 | violated, up to 213 allowances |

[mma-tf32-subnormal-reproducer.json](mma-tf32-subnormal-reproducer.json) has six reproducer tiles as hex words:

- A is 16 x 8, B is 8 x 8 (k, n) and C is 16 x 8;
- they come from `cases(4096, 20261025, subnormal_products=256)`;
- the file lists every violating output on each device, with its subnormal operands, its error relative to the norm and the allowances it needs.

[mma-tf32-subnormal-summary.json](mma-tf32-subnormal-summary.json) has the counts and the sorted allowances needed by every listed violation.
The two devices fail on largely the same tiles: 42 of the 52 violating H100 tiles of seed 20261025 also violate on the A100, which has 90.
The worst output on both is in `subnormal-a-large-partner-248` (213 allowances).
Only 13 violating outputs are bitwise equal on both devices, so the two datapaths differ in detail.

#### Recorded A100 KernelBench TF32 runs

[kernelbench-subnormal-scan](kernelbench-subnormal-scan/summary.md) is a CPU scan of every recorded A100 package with a TF32 `mma.sync` path, at the recorded seeds (and 20261154).
It covers the inputs, the weights and the operand intermediates (the SDPA probabilities and the depthwise output).

- **Result:** **no word is subnormal**, raw, after `tf32-rna/v1`, or as a split-TF32 low part, in 38.3 G scanned words. The smallest nonzero magnitude is `1.16e-10`.
- **Reproduced inputs:** the CUDA `torch.rand` inputs were rebuilt by a Philox mirror (`cuda_rand.py`), and 179 of 245 inputs and all 202 weight tensors match a recorded SHA-256.
- **Why no seed can produce one:** every word in `±[2^-103, 1)` was checked (`range_check.py`), and the generators' outputs lie in `{0} ∪ [2^-33, 1)`.
- **Consequence:** the recorded TF32 results did not exercise the violating inputs. Their guarantees still rest on a premise that is false as stated.

Both premises were therefore false as stated: their guards admitted subnormal TF32 operands.
The zero-or-normal restriction of the `wgmma` premise is the restriction both measurements support, and both `mma.sync` premises apply that restriction (`mma_tf32_operandb`).

## TF32 `wgmma` (`h100_wgmma_tf32_documented_conformance`)

[check_h100_wgmma_tf32_envelope.py](../../../test/native/check_h100_wgmma_tf32_envelope.py) runs [h100_wgmma_tf32_envelope.cu](../../../test/native/h100_wgmma_tf32_envelope.cu).
The kernel uses the layout and descriptors of the KCert printer ([WgmmaGemmPlan.v](../../../src/analyses/wgmma/WgmmaGemmPlan.v)):

- one warpgroup stages four cases in one 1024-byte aligned buffer of 24,576 bytes;
- A is 64 x 32 words and B is 128 x 32 words, in `Layout_K_SW128_Atom` with the 128-byte swizzle;
- case slot `st` uses the descriptors `start (base + 32*st) >> 4`, LBO 1, SBO 64, 128-byte swizzle and base offset 0;
- each slot issues one `wgmma.mma_async.sync.aligned.m64n128k8.f32.tf32.tf32`, seeded with C (scale-d true) or unseeded (scale-d false, with NaN in the accumulator registers).

The inputs are the cases of the `mma.sync` probe at 64 x 128 (`cases(..., 64, 128)`):

- the fragment basis, signed zeros and subnormal products and seeds;
- unit-seed alignment and cancellation, and term position;
- random tiles with exponent spreads 0 to 40 and three seed classes;
- the subnormal-operand tiles.

The wgmma guard (`wgmma_tf32_guardb`) admits a tile only when every A and B operand is zero or normal.

| Run | Admitted tile runs | Outputs | Violations | Worst error / budget | Allowances needed (of 20) |
| --- | ---: | ---: | ---: | ---: | --- |
| Seed 20261025, 2,048 random and 64 subnormal tiles ([report](wgmma-tf32-h100-seed1.json.gz)) | 3,782 | 30,982,144 | 0 | 0.103 | 0: 6,495,990; 1: 24,437,126; 2: 49,027; 3: 1 |
| Seed 20261154, 4,096 random and 512 subnormal tiles ([report](wgmma-tf32-h100-seed2.json.gz)) | 7,470 | 61,194,240 | 0 | 0.105 | 0: 12,394,905; 1: 48,702,115; 2: 97,217; 3: 3 |
| CUDA 13.0 build, seed 20261025, 1,024 random tiles ([report](wgmma-tf32-h100-cuda13.json.gz)) | 1,938 | 15,876,096 | 0 | 0.098 | at most 2 |

Further results:

- **Layout and descriptors:** all 122,880 outputs of the exactly representable tiles are bitwise exact in each run. This checks the fragment layout, the swizzle and the descriptors on the device.
- **Unseeded instructions:** with scale-d false, the instruction ignores the accumulator registers. On every tile with an all-zero C (775 and 1,716 tiles), the output equals the seeded output bitwise.
- **Low operand bits:** the instruction ignores the 13 low bits of each operand word.
- **Signed zeros:** the `negative-zero` tile (A = -0, B = +0, C = -0) gives +0.
- **Unsupported tiles:** NaN gives `0x7fffffff`, infinity gives infinity, and a non-TF32 word is truncated, as for `mma.sync`.
- **Subnormal operands (information only; outside the guard):** they are **not flushed**, but they are not exact either.
  - Of 15,089,664 outputs of tiles with a subnormal A or B operand (seed 2), 15,080,047 are within the envelope of the exact dot, and 9,617 are not (up to 25.8 times the budget; 29.1 times in seed 1).
  - The envelope of the dot with the subnormal operands flushed to zero is exceeded up to 419,430 times.
  - This is the same behaviour as `mma.sync`, and the guard's zero-or-normal restriction is what keeps the premise true.

## FP32 approximate instructions (`h100_fp32_approx_instructions_conformance`)

The A100 programs of [study/compiler_requests/fp32-hw-approx](../../../study/compiler_requests/fp32-hw-approx/README.md) ran unchanged.
They were built for `sm_90`, through `run_sweep.sh` and `run_determinism.sh` with `KDSL_SWEEP_DEVICES=0`, `KDSL_SWEEP_LOCK=/tmp/kdv-h100-gpu0.lock` and `KDSL_DIVA_SEEDS=16`.

- [device_sweep_summary.json](fp32-approx/device_sweep_summary.json) is the output of `summarize.py`.
  - `ex2`, `exp`, `rcp`, `lg2` and `log` have **0 violations** over all 2^32 words.
  - `div` has 0 violations over 17,200,299,584 pairs.
  - Every slot has the same count and the same maximum ratio as the A100 summary: `ex2` 0.865 x 2^-22.5, `rcp` 0.487, `lg2` 0.9815 of the declared bound, and 1.016 x 2^-22.6 on [1, 2), so the documented `lg2` bound is again exceeded only as a one-decimal rounding.
- **Determinism:** every word gave bitwise-identical `ex2`, `rcp` and `lg2` results in every run, on all 132 SMs.
  - The four chunks of the A100 record (`0x30000000`, `0xB0000000`, `0x00000000`, `0x3F800000`; 2^28 words each) ran four times each, with rotations 0, 0, 1 and 54 ([summaries](fp32-approx/determinism)).
  - All sixteen chunks (2^32 words) also ran twice, with rotations 0 and 54 ([summaries](fp32-approx/determinism-full)).
- **`div.approx.f32`:** with 16 seeds (2^34 random pairs) and the structured pairs, 2,701 of 8,430,545,594 checked pairs exceed the documented 2 ulp, and the maximum is **2.117 ulp**.
  - The A100 maximum over 2^32 pairs was 2.097 ulp.
  - The six recorded A100 reproducer pairs also exceed 2 ulp on the H100 ([div_reproducer.txt](fp32-approx/div_reproducer.txt)), by the same amounts.

## Visibility litmus tests

`KDSL_PROFILE=h100@v0` selects the H100 profile in [test_litmus.py](../../../runtime/litmus/test_litmus.py).
The programs are then assembled for `sm_90a` with PTX ISA 8.0 by the ptxas of a pins file ([litmus_pins.json](litmus/litmus_pins.json)), and the device must match the profile.
Three runs ([logs](litmus)) observed 0 forbidden outcomes in 1,000 message-passing runs with `bar.sync` and 1,000 store-load runs each.
These are finite observations, not a proof of the visibility model.

## TMA bulk-store litmus (`h100_tma_bulk_store_conformance`, passed 2026-11-16)

The user adopted the premise on 2026-11-15, pending device validation ([src/spec/target/TmaBulkStore.v](../../../src/spec/target/TmaBulkStore.v); the TMA store epilogue of the direct wgmma convolution, study/compiler_requests/h100-wgmma-conv).
[check_h100_tma_bulk_store.py](../../../test/native/check_h100_tma_bulk_store.py) runs [h100_tma_bulk_store.cu](../../../test/native/h100_tma_bulk_store.cu). It runs the epilogue's protocol in persistent blocks:
- two store groups per block, with load warps streaming memory, at 1 and 2 blocks per SM;
- with and without a second kernel streaming on another stream;
- on four tensors whose edge tiles stick out of the tensor;
- for 200 rounds of fresh patterns each.

A stream-ordered checker kernel then compares every word of the tensor and of a sentinel guard around it. For the protocol, all three counts must be 0: `stale_or_later_epoch` (reads before reuse), `other_mismatch` (completion at exit) and `guard_changed` (clipping). `--diagnostics` adds the negative control without `wait_group.read` and a mode without the final `wait_group 0`. Both are reported, not asserted. The build (CUDA 12.3.107, `sm_90a`, SASS `UTMASTG.3D`) ships with the window's compilers. No device result was recorded here; the result (passed 2026-11-16) is in [TARGET_PROFILES.md](../../TARGET_PROFILES.md).

The 2026-12-16 GH200 validation bundle ([gh200-2026-12-16/README.md](gh200-2026-12-16/README.md)) re-ran `check_h100_tma_bulk_store.py --diagnostics --rounds 40` on GH200 (CUDA 12.3.107, driver 615.71.09): all 16 protocol runs passed with 0 failures (986,350,080 words), while `control-no-wait-read` failed 2/16 runs (16,022,416 stale-epoch words) and `control-overwrite-after-issue` failed 16/16 runs (8,926,448 stale + 186,686,784 other mismatches), confirming probe sensitivity. An auxiliary sensitivity probe also observed 20,236,800/20,889,600 poison words without `wait_group.read` (vs 0/20,889,600 with `wait_group.read`) and 80 changed guard words on an over-wide map.

Vista job 1172901 subsequently ran two aligned legacy convolution
layouts with the global map and full producer and WGMMA controls.
Eight protocol records passed. [GH200 legacy bulk-store evidence](legacy-conv-bulk-store/README.md)

## Shifted-descriptor litmus (`h100_wgmma_sw128_shift_conformance`: v1 refuted 2026-11-17, v2 restated 2026-11-24)

The user adopted the premise on 2026-11-16, pending device validation ([src/spec/target/WgmmaSwizzleShift.v](../../../src/spec/target/WgmmaSwizzleShift.v); the tap-reuse form of the direct wgmma convolution, study/compiler_requests/h100-wgmma-conv, "Window 6").
[check_h100_wgmma_swizzle_shift.py](../../../test/native/check_h100_wgmma_swizzle_shift.py) runs [h100_wgmma_swizzle_shift.cu](../../../test/native/h100_wgmma_swizzle_shift.cu). One warpgroup per case places a region of 80 rows x 32 FP32 words and an `N`-row tile in the 128-byte swizzle at 1024-byte aligned addresses, by generic stores or by two `SWIZZLE_128B` TMA boxes (as the kernel stages them). It then issues one `wgmma.mma_async` `m64nNk8` TF32, `N` = 32 and 64 (the L1-078 and L1-065 instructions), with the `A` descriptor `j` rows and `q` K slices past the region's start:
- every shift `j` in 0..7 and K slice `q` in 0..3, 16 rounds of fresh data;
- words are integers in [-8, 8], so every product and every sum is exact: the expected `D` is exact.

Checked, per `N` and placement:
- **Premise** (base offset `j`): `D` equals the products of rows `j..j+63`, for every shift 0..6. Every count must be 0. Shift 7 is outside the premise and is reported.
- **Negative control, must fail:** the same outputs compared with what a device would return that applies the swizzle relative to the start and ignores the base offset (row phase `r` instead of `j + r`). The two expectations differ on the data for every `j` != 0 (checked on the host first), so on a device where the premise check passes this comparison fails. It shows the probe tells the two address maps apart.
- **Diagnostics, reported:** base offset 0 at the same shifted starts (as CuTe sets it), and a deliberately wrong base offset `(j + 1) & 7`. If the device honors the base offset field, both fail for `j` != 0; if they pass, the device swizzles on the absolute address and ignores the field at these starts, and the premise still holds as stated.

The host-side expectations were checked against a simulated shared memory with both address maps (no GPU). **Result:** on a GH200, all 24 premise rows mismatched, on about 130k of 131k elements each, while the relative map matched every output: the device swizzles relative to the start and ignores the base offset at these starts. The v1 premise is refuted ([TARGET_PROFILES.md](../../TARGET_PROFILES.md)).

**The diagnostic rows, and the v2 restatement.** The run's [report](swizzle-shift-gh200-2026-11-17/report.json) and [log](swizzle-shift-gh200-2026-11-17/run.log) (GH200 120GB, driver 615.71.09, seed 20261116, 16 rounds, CUDA 12.3.107) show, per mode over N = 32 and 64, generic and TMA placement, and shifts 0..7:

| Probe mode (base offset field) | Rows | Matches the absolute map (v1/v2 reads) | Matches the relative map |
| --- | --- | --- | --- |
| 0: `j` (v1, the PTX formula) | 32 | 4 (shift 0 only) | 32 |
| 1: `0` (as CuTe sets it) | 32 | **32** | 4 (shift 0 only) |
| 2: `(j + 1) & 7` (wrong) | 32 | 4 (shift 7 only, where it is 0) | 0 |

All 96 rows agree with a device row phase `(j + r - base offset) mod 8`. Base offset 0 at a shifted start therefore reads the absolute swizzle, which is what `wg_k_address` models. The premise is restated with base offset 0 (profile `h100-wgmma-sw128-shift/v2`), and `emit/WgmmaConvPrinter.v` no longer adds `kw` to the base offset field. On 2026-12-16 the restated v2 probe (`check_h100_wgmma_swizzle_shift.py --rounds 16`) passed on GH200 (CUDA 12.3.107, driver 615.71.09): 28/28 premise rows (5,505,024 elements, shifts 0..6) matched with 0 failures, shift 7 matched with 0 failures, and all 24/24 non-zero shift negative-control rows failed cleanly against the relative map ([gh200-2026-12-16/README.md](gh200-2026-12-16/README.md)).

## On-device GH200 resource limits (2026-12-16)

The 2026-12-16 GH200 bundle ([gh200-2026-12-16/README.md](gh200-2026-12-16/README.md), [gh200-limits.json](gh200-2026-12-16/gh200-limits.json)) also queried `cudaGetDeviceProperties` and `cuDeviceGetAttribute` on a live GH200 120GB and verified every architectural limit in `src/spec/profiles/h100_v0/Limits.v` and `Resources.v`: `multiProcessorCount = 132`, `maxThreadsPerBlock = 1024`, `maxThreadsDim = (1024, 1024, 64)`, `maxThreadsPerMultiProcessor = 2048`, `maxBlocksPerMultiProcessor = 32`, `regsPerBlock = 65536`, `regsPerMultiprocessor = 65536`, `sharedMemPerBlock = 49152`, `sharedMemPerBlockOptin = 232448`, `sharedMemPerMultiprocessor = 233472`, and `reservedSharedMemPerBlock = 1024`. Live launches confirmed opt-in dynamic SMEM at 232,448 B (succeeds) vs 233,472 B (refused with `cudaErrorInvalidValue`), and 4-sub-partition register allocation: a 199-reg/thread kernel (6,400 regs/warp) launched at 256 threads (51,200 regs) and was refused at 288 threads (`cudaErrorLaunchOutOfResources`, flat 57,600 <= 65,536 vs 4-sub-partition 76,800 > 65,536), while a 167-reg/thread control kernel (64,512 sub-partitioned regs) launched cleanly at 288 threads.

## TMA im2col litmus (`h100_tma_im2col_conformance`)

[src/spec/target/TmaIm2col.v](../../../src/spec/target/TmaIm2col.v) states the TMA im2col premise for the direct `wgmma` convolution.
[check_h100_tma_im2col.py](../../../test/native/check_h100_tma_im2col.py) runs [h100_tma_im2col.cu](../../../test/native/h100_tma_im2col.cu). For each of seven cases (k3 pad 0 at 64 and 128 channels; k3 pad 1; k5x7 with a row dilation of 2; the transposed L1-069 padding 2x4; k7 pad 3; 128 pixels per column) it encodes one `cuTensorMapEncodeIm2col` map over a tensor whose every element holds a distinct nonzero word, and issues one load per block, after `mbarrier.arrive.expect_tx` of `128 * pixels` bytes, into a destination 0..3 KB past a 1024-byte boundary:
- base pixels at the first position, inside and at the end of a bounding-box row, across an image boundary, and a box that runs past the last image (zero fill in `N`);
- every filter tap as the im2col offsets, every 32-channel chunk.

The kernel waits for the phase with a bounded poll (status 5 if it never completes: completion) and copies the box in shared-memory byte order. Every word must equal the premise's expectation (placement): the counts `misplaced`, `fill` and `unwritten` must be 0. Negative controls are computed on the host and must differ from the expectation (checked before the device phase): `linear` (no swizzle), `per_image` (no crossing into the next image) and `no_offsets`; their device matches are reported. The build (CUDA 12.3.107, `sm_90a`, SASS `UTMALDG.4D.IM2COL`) is built by the window's batch script. It passed on a GH200 on 2026-11-19 and 2026-11-24 with 0 failures ([records](../tma_im2col/README.md)).

## Reproduce

```sh
# a100-host, pinned CUDA 12.3
python3 test/native/check_a100_mma_tf32_envelope.py --profile h100@v0 --build-only \
  --nvcc <cuda-toolkit>/bin/nvcc --output BUILD_MMA
python3 test/native/check_h100_wgmma_tf32_envelope.py --build-only \
  --nvcc <cuda-toolkit>/bin/nvcc --output BUILD_WGMMA
# H100 (numpy venv)
python3 -I test/native/check_a100_mma_tf32_envelope.py --profile h100@v0 --prebuilt BUILD_MMA \
  --random-tiles 4096 [--subnormal-products 256] --lock /tmp/kdv-h100-gpu0.lock --output OUT
python3 -I test/native/check_h100_wgmma_tf32_envelope.py --prebuilt BUILD_WGMMA --random-tiles 2048 \
  --subnormal-products 64 --lock /tmp/kdv-h100-gpu0.lock --output OUT
KDSL_SWEEP_DEVICES=0 KDSL_SWEEP_LOCK=/tmp/kdv-h100-gpu0.lock KDSL_DIVA_SEEDS=16 \
  bash study/compiler_requests/fp32-hw-approx/run_sweep.sh ./device_sweep OUT
python3 test/native/check_h100_tma_bulk_store.py --build-only \
  --nvcc <cuda-toolkit>/bin/nvcc --output BUILD_TMA_STORE   # a100-host
python3 -I test/native/check_h100_tma_bulk_store.py --prebuilt BUILD_TMA_STORE --rounds 200 --diagnostics \
  --lock /tmp/kdv-h100-gpu0.lock --output OUT                                       # H100
python3 test/native/check_h100_wgmma_swizzle_shift.py --build-only \
  --nvcc <cuda-toolkit>/bin/nvcc --output BUILD_SWIZZLE      # a100-host
python3 -I test/native/check_h100_wgmma_swizzle_shift.py --prebuilt BUILD_SWIZZLE --rounds 16 \
  --lock /tmp/kdv-h100-gpu0.lock --output OUT                                       # H100
KDSL_PROFILE=h100@v0 KDSL_TOOLCHAIN_PINS=litmus_pins.json \
  flock /tmp/kdv-h100-gpu0.lock python3 -I runtime/litmus/test_litmus.py
# A100 control (GPU 1; the probe takes the lock itself)
CUDA_VISIBLE_DEVICES=1 python3 test/native/check_a100_mma_tf32_envelope.py \
  --nvcc <cuda-toolkit>/bin/nvcc --random-tiles 4096 --subnormal-products 256 \
  --lock /tmp/kdv-a100-gpu1-timing.lock --output OUT
```

This finite evidence does not prove any premise for all inputs.
