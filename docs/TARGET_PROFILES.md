# Target profiles

A target profile names one GPU target of the compiler, its backend recipe, and its device checks.
The public API, the backend, the cubin inspector, the native launchers, and the toolchain pins select a profile explicitly rather than assuming an A100.
Two CUDA GPU profiles exist (`a100@v0`, the default for wire requests, and `h100@v0`), alongside four unified scratchpad-tile accelerator profiles for AWS Trainium (`trn1@v0`, `trn2@v0`) and Google TPU (`tpu_v5e@v0`, `tpu_v6e@v0`; see [Scratchpad tile profiles](#scratchpad-tile-profiles-aws-trainium-and-google-tpu)).
`h100@v0` is [compile-only](#the-h100-profile) on hosts without a Hopper GPU: its kernels are built and inspected there.
On Hopper hosts (H100 and GH200) they are built, loaded, and run.

## Select a profile

The wire protocol accepts an optional `"profile"` field in every request.
A request without it selects `a100@v0`, so existing callers and replays are unchanged.
An unknown profile id is refused with the reason `unknown-profile`.

| Interface | Selection |
| --- | --- |
| Wire request | `{"operation": ..., "profile": "a100@v0", ...}` |
| Pipeline request | A top-level `"profile"`; every stage is admitted under it |
| Python | `Session(..., target="a100@v0")` or `Session(..., target="h100@v0")` (default `"h100@v0"`) |
| Command line | `python3 -m kcert.cli doctor --profile a100@v0` |
| Environment | `KCERT_PROFILE=h100@v0` (read by benchmark runners and `runtime/profiles.py`) |
| OCaml | `Public_source.intake_with_profile ~profile ...`; `intake` and `intake_with_policy` select the default |

`Session(..., target=...)` records `"target"` in its summary and recipe, and passes `"profile"` on every worker request.
A runner host sets `KCERT_PROFILE` in its activation script, so the existing native suites open their sessions under its profile.
Its requests are then byte-identical to earlier requests, which older compiler executables require for replay.

The operation `{"operation": "profiles"}` lists the admitted profiles.
For each profile it reports the target selection, launch limits, and resource limits of the extracted integer and floating targets.
It also reports the names of the device premises and envelopes that descriptions report for that profile.

## What the profile records

The description of every session has a `"target_profile"` field, after `"target"`.
This field is the only change to the description, and it is additive.
Thus, a replay receipt, which contains the description, records the profile.

The hand-written table in [public_source.ml](../src/extract/public/public_source.ml) maps each profile id to its extracted targets.
For `a100@v0` these are `a100_default_target` and `a100_floating_default_target` of [Baseline.v](../src/spec/profiles/a100_v0/Baseline.v).
The table also names the premises and envelopes that the numerical contract and pipeline relations report, for example `a100_mma_tf32_numerical_conformance`.
This table is trusted code ([trust boundary](TRUST_BOUNDARY.md)).
The build identity covers it, because the identity hashes `extract/public/*.ml`.
The checked limits come from the extracted target, not from the table.

A session of the default profile keeps the identity payload of earlier releases.
A session of another profile adds the profile id to that payload, so two profiles never share a handle identity.
The retained session cache of `--session` also keys on the profile.

## The runtime description

[target_profiles.json](../runtime/target_profiles.json) describes each profile for the Python runtime.
[profiles.py](../runtime/profiles.py) loads and validates it.

| Field | `a100@v0` | `h100@v0` | Used by |
| --- | --- | --- | --- |
| `selection_profiles` | `a100-core-int/v1`, `a100-core-scalar-fp/v1` | `h100-core-int/v1`, `h100-core-scalar-fp/v1` | Maps a compiler target selection to its profile |
| `sm_target` | `sm_80` | `sm_90a` | `nvvm-attach-target chip`, `ptxas -arch`, the PTX `.target` check |
| `ptx_feature` | `+ptx80` | `+ptx80` | `nvvm-attach-target features` |
| `ptx_version` | `8.0` | `8.0` | The PTX `.version` check |
| `cubin_sm` | `80` | `90a` | The `sm=` check of `cuobjdump -elf` |
| `device` | compute capability 8.0; name contains `A100` | compute capability 9.0; name contains `H100` or `H200` | Native launchers, the resident benchmark, the pipeline launcher |
| `toolkit` | CUDA 12.3, ptxas 12.3.107, recorded ptxas, cuobjdump and libdevice hashes | the same | Backend toolkit and content checks |
| `limits` | The values of `Limits.v`, `Resources.v`, and `Launch.v` | The values of the `h100_v0` files | Cubin inspector, backend launch check |

`name_contains` is one substring or a list of alternatives.

The backend chooses the profile from the binding's `target` selection.
A recorded `target_profile` must agree with it.
The legacy ReLU binding has no target and uses the default profile.

[test_target_profiles.py](../test/local/test_target_profiles.py) compares the runtime limits with the limits that the built compiler reports through the `profiles` operation.
It also compares the opt-in and per-SM shared-memory limits and the grid limits with the `Limits.v` and `Launch.v` of each profile, which the extracted target does not carry.

## Toolchain pins

A pins file has one of two forms.

- A **single-profile** file names the one profile it serves in its top-level `profile`.
  Every existing pins file has this form, including [toolchain_pins.json](toolchain_pins.json).
  Its bytes are unchanged, so existing `pins_sha256` bindings still hold.
- A **multi-profile** file has a `profiles` section.
  Each entry may set `sm_target` and override the shared `tools`, `paths`, and `sha256` sections for one profile.

```json
{
  "tools": {"llvm_mlir": "22.1.8", "cuda_driver": "580.178.04"},
  "flags": {"fp_contract": "off", "flush_to_zero": false, "fast_math": false},
  "paths": {"mlir_opt": "/opt/kcert/llvm/bin/mlir-opt"},
  "sha256": {"mlir_opt": "<sha256>"},
  "profiles": {
    "a100@v0": {"sm_target": "sm_80", "tools": {"ptxas": "12.3.107"},
                "paths": {"ptxas": "/opt/cuda-12.3/bin/ptxas"},
                "sha256": {"ptxas": "<sha256>", "cuobjdump": "<sha256>"}}
  }
}
```

A later profile, for example one that needs CUDA 13 `ptxas` for Blackwell, adds an entry with its own `ptxas` path, version, and hashes.
No such profile exists yet; `h100@v0` uses the CUDA 12.3 toolkit of `a100@v0`.

### Content pins

The backend, `source_artifact.verify`, the experimental verifier, and `scripts/check_toolchain.py --native` hash `mlir-opt`, `ptxas`, and `cuobjdump`.
A tool is `tested` when its hash equals the pins' `sha256` entry.
If the pins have no entry for a tool, it is `tested` when its hash is one that `target_profiles.json` records:
`mlir-opt` by LLVM version, and `ptxas` and `cuobjdump` by profile.
Otherwise it is `untested`.
The recorded hashes are those of the reference A100 host tools.
A host with other binaries adds a `sha256` section to its pins; `scripts/install_toolchain.sh` writes one.

Contents are recorded, not enforced by default ([toolchain policy](TRUST_BOUNDARY.md#toolchain-policy)).
By default, a build with `untested` tools succeeds.
The receipt's `toolchain` section records the label, path, version, and sha256 of each tool.
The required version checks are LLVM 22.x and `ptxas` 12.3 or later.
With `KCERT_STRICT_TOOLCHAIN=1`, an `untested` tool, or a version other than the pinned one, refuses the build.
`scripts/check_toolchain.py --native` always applies strict checking.

The pins' `paths` are hints.
A named path that exists is used first; a missing one falls through to discovery (`runtime/toolchain.py`).
Discovery uses the environment overrides (`KCERT_MLIR_OPT`, `KCERT_LLC`, `KCERT_PTXAS`, `KCERT_CUOBJDUMP`), then the pins' paths, `CUDA_HOME` / `CUDA_PATH`, NVIDIA's pip wheels, `/usr/local/cuda`, and `PATH`.

### a100-host host pins

The a100-host activation script still selects `<toolchain>/hosts/a100-host/toolchain_pins.json` through `KCERT_TOOLCHAIN_PINS`.
[hosts/a100-host/toolchain_pins.json](hosts/a100-host/toolchain_pins.json) and [hosts/a100-host/activate](hosts/a100-host/activate) are byte copies of the host files.
When the host file exists, `test_target_profiles.py` checks that the copy is identical.
The host pins file has no `sha256` section, because adding one would change its hash, which earlier receipts record.
Its tools are therefore checked against the recorded hashes.

## The H100 profile

`h100@v0` targets compute capability 9.0 with `sm_90a`.
Its limits come from NVIDIA's tables and its device premises from NVIDIA's documented bounds plus a margin.
The device premises and architectural limits (including opt-in shared memory and 4-sub-partition register allocation) were verified on Hopper hardware ([record](validation/h100_device_premises/README.md), [2026-12-16 GH200 bundle](validation/h100_device_premises/gh200-2026-12-16/README.md)).

### Limits

The Rocq instance is [src/spec/profiles/h100_v0](../src/spec/profiles/h100_v0); each file cites its source.

| Limit | Value | Source |
| --- | --- | --- |
| Shared memory per SM | 228 KB (233,472 B) | [Hopper tuning guide](https://docs.nvidia.com/cuda/hopper-tuning-guide/index.html) 1.4.1.1 |
| Shared memory per block, opt-in | 227 KB (232,448 B); CUDA reserves 1 KB per block | Hopper tuning guide 1.4.1.1, 1.4.2.4 |
| Static workgroup memory | 48 KB (49,152 B); baseline kernels have no dynamic shared memory, as on A100 | Hopper tuning guide 1.4.2.4 |
| Registers | 64K per SM, 255 per thread | Hopper tuning guide 1.4.1.1 |
| Threads | 1,024 per block (1,024 x 1,024 x 64), 2,048 per SM (64 warps) | Hopper tuning guide 1.4.1.1; [CUDA C++ Programming Guide, compute capabilities](https://docs.nvidia.com/cuda/cuda-programming-guide/05-appendices/compute-capabilities.html) |
| Blocks per SM | 32 | Hopper tuning guide 1.4.1.1 |
| Grid | 2^31-1 x 65,535 x 65,535 | CUDA C++ Programming Guide, compute capabilities |
| Local memory per thread | 512 KB | CUDA C++ Programming Guide, compute capabilities |
| Stack per thread | 64 KB, the inspector policy of A100 | Not an architecture fact |

### Capabilities

The H100 capabilities ([Capabilities.v](../src/spec/profiles/h100_v0/Capabilities.v)) are declared for the architecture `sm_90a`: `dp4a`, the readonly cache, the ordered shared tree, TF32 `mma.sync` m16n8k8, `capability_f16_mma_m16n8k16`, `capability_redux_sync`, `capability_bf16_wgmma`, `capability_fp8_wgmma`, `capability_fp16_wgmma`, `capability_stmatrix`, and the Hopper asynchronous fields `capability_wgmma`, `capability_tma_bulk_tensor`, `capability_mbarrier` and `capability_clusters`.
`capability_f16_mma_m16n8k16` is declared on `sm_90a` (`h100_f16_mma_selected`), backed by the 19-allowance H100 FP16 MMA policy `h100-mma-fp16/v1` ([H100Fp16MmaPolicyTheory.v](../src/analyses/staged/H100Fp16MmaPolicyTheory.v)), while `source_mma_policy_targetb` explicitly gates A100's tighter 18-allowance `a100-mma-fp16/v1` policy to `a100-core-scalar-fp/v1` so an A100 budget never binds on H100.
The TF32 policy `a100-tf32-mma/v1` binds under the profile `h100-core-scalar-fp/v1`; the policy name is unchanged.
`capability_native_optin_workgroup_bytes` is the 227 KB per-block budget (`max_smem_per_block`), mirroring A100's 163 KB.
A printer that emits a native dynamic arena (`gpu.dynamic_shared_memory` with `// kcert.dynamic_smem_bytes = N`) binds `smem_optin`, and the launch path sets `CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES` before the launch, as on A100.
The resource check accepts static plus dynamic bytes up to that budget, with the static part within 48 KB (`check_native_optin_workgroup`).
Every existing printer tries static geometries first, so a kernel that fits in 48 KB keeps its emission; only the padded, bias-free TF32 convolution, which had no static tile, now gets the opt-in tile on H100 too.
The opt-in limits and 1 KB reservation were verified on live GH200 hardware (232,448 B dynamic shared memory launches cleanly; 233,472 B is refused with `cudaErrorInvalidValue`; [gh200-limits.json](validation/h100_device_premises/gh200-2026-12-16/gh200-limits.json)).

### Device premises

| Premise | Instance of | Value | Status |
| --- | --- | --- | --- |
| `h100_mma_tf32_numerical_conformance` | `mma_tf32_numerical_conformance params` | The A100 parameters (denominator 2^23, flush noise 2^172) with 11 rounding allowances per instruction instead of 10 | **Validated (zero-or-normal operands):** `mma_tf32_operandb` excludes subnormal operands; with zero-or-normal operands there are 0 violations and the worst output uses 17.4% of the budget (subnormal operands can need up to 315 allowances and are excluded). |
| `h100_mma_tf32_native_responds` | `mma_tf32_native_responds_at params` | The same parameters | Every probe input returned |
| `h100_fp32_approx_instructions_conformance` | `fp32_approx_instructions_conformance` | The documented PTX permitted sets of `ex2`, `rcp` and `lg2.approx.f32` | **Validated:** exhaustive, 0 violations, deterministic |
| `h100_rsqrt_fp32_positive_normal_conformance` (`h100-rsqrt-fp32-positive-normal/v1`) | [Rsqrt.v](../src/spec/profiles/h100_v0/Rsqrt.v) | Non-FTZ `rsqrt.approx.f32` on positive normal binary32 inputs. The relative-error limit is `8990688 / 2^46`, rounded up from `2^-22.9`. | **Validated:** the [GH200 probe](../test/native/h100_rsqrt_fp32_positive_normal.cu) tested all 2,130,706,432 positive normal inputs with a maximum observed relative error of `1.2466850734845406e-7` and zero violations. |
| `h100_div_fp32_swish_conformance` (`h100-div-fp32-swish/v1`) | [Division.v](../src/spec/profiles/h100_v0/Division.v) | Non-FTZ `div.approx.f32` on finite numerators of magnitude below `2^127` and denominators in `[1, 2^126]`. The result is at most two representable steps from the nearest-even FP32 quotient. | **Validated:** the [GH200 probe](../test/native/h100_div_fp32_swish.cu) found zero violations in 18,390,116 input pairs (eight exact-real counterexamples lie outside the stated claim). See the [PTX ISA](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#floating-point-instructions-div) and [CUDA Programming Guide](https://docs.nvidia.com/cuda/cuda-programming-guide/05-appendices/mathematical-functions.html#single-precision-only-intrinsic-functions). |
| `h100_wgmma_tf32_documented_conformance` | `wgmma_tf32_numerical_conformance params` | Denominator 2^23, noise 2^-126, 20 allowances, zero-or-normal operands | **Validated:** 0 violations; the worst output uses 10.5% of the budget, at most 3 allowances |
| `h100_wgmma_sw128_shift_conformance` (`h100-wgmma-sw128-shift/v2`) | `wgmma_sw128_shift_conformance shifts` | Shifted 128-byte swizzle `wgmma` descriptors with base offset 0 read the swizzled region's shifted rows, shifts 0..6 (below) | **Validated on GH200 (v2, base offset 0); switch remains disabled (`wc_tap_reuse_adopted = false`).** The v1 form (base offset `j`) was refuted on a GH200; the restated v2 litmus passed on GH200 with 0 failures across 28/28 premise rows (5,505,024 elements, shifts 0..6, N=32/64, generic+TMA) and 24/24 non-zero shift negative-control rows failed cleanly against the relative map ([gh200-2026-12-16](validation/h100_device_premises/gh200-2026-12-16/README.md)). |
| `h100_tma_bulk_store_conformance` (`h100-tma-bulk-store/v1`) | `tma_bulk_store_conformance` | Bulk tensor stores from shared memory: reads before reuse, completion at exit, clipping (below) | **Adopted; validated on GH200 with confirmed probe sensitivity.** 16/16 protocol runs passed (986,350,080 words, 0 failures); `control-no-wait-read` failed 2/16 runs (16,022,416 stale-epoch words), `control-overwrite-after-issue` failed 16/16 runs (195,613,232 corrupted words), and auxiliary checks confirmed reads-before-reuse (20,236,800/20,889,600 poison words) and clipping guard (80 guard words changed) sensitivity ([gh200-2026-12-16](validation/h100_device_premises/gh200-2026-12-16/README.md)). Used by packed rank-3 stores with aligned inner starts (including width-128 GEMM and fused Swish/GroupNorm); `wc_tma_store_adopted = false` keeps the direct-conv epilogue store disabled. |
| `h100_tma_im2col_conformance` (`h100-tma-im2col/v1`) | `tma_im2col_conformance` | TMA im2col loads (rank-4 NHWC FP32, `SWIZZLE_128B`, 32 channels per pixel, at most 256 pixels, corners in [-16, 15], offsets in [0, 15], 1024-byte aligned destination): completion with `128 * pixels` transaction bytes, and element placement (below) | **Validated on GH200:** litmus passed with 0 failures across both the initial and expanded test suites ([tma_im2col](validation/tma_im2col/README.md)). Used by the im2col form of the direct `wgmma` convolution (`wc_im2col_adopted = true`). |
| `h100_tma_im2col_strided_conformance` (`h100-tma-im2col-strided/v1`) | `tma_im2col_strided_conformance` | The im2col claim for rank-4 maps with equal W and H element strides of 2, 3, 4, 7 or 8, 64 pixels per column, and filters of at most 9 taps per dimension ([TmaIm2colStrided.v](../src/spec/target/TmaIm2colStrided.v)) | **Validated on GH200 and discharged in Rocq:** 13 strided maps passed (13,631,488 words, 0 wrong; [tma_im2col](validation/tma_im2col/README.md)). Discharged for strided `conv_nhwc_splitk` by `wcs_strided_im2col_discharges_premise` (and `wcs_partials_maps_strided_matches_i2s_map`) in [WgmmaConvSplitK.v](../src/core/WgmmaConvSplitK.v). |
| `h100_tma_multicast_conformance` (`h100-tma-multicast/v1`) | `tma_multicast_conformance` | Two-CTA cluster, packed rank-3 FP32, box `[32, 1, rows]`, 128-byte swizzle. The claim covers placement, transaction counts, framing, and cross-CTA release of a ring stage. | **Adopted:** GH200 probe passed with 10 records and 0 failures (the local-only race control also produced 0 mismatches). |
| `a100_grid_barrier_conformance` (`a100-grid-barrier/v1`) | `grid_barrier_conformance` | A cooperative launch whose grid barriers are the sense-reversal sequence on a launch-private zeroed counter finishes with the memory of a run of the collective machine extended with the grid release (below) | **Validated on A100:** [check_a100_grid_barrier.py](../test/native/check_a100_grid_barrier.py) passed on both the standalone and emitted kernel text ([records](validation/grid_barrier/README.md)). Used by persistent RNN/GRU kernels. |
| `h100_grid_barrier_conformance` (`h100-grid-barrier/v1`) | `grid_barrier_conformance` | The same statement as `a100_grid_barrier_conformance`, on `h100@v0` (`sm_90a`) | **Validated on GH200:** `check_a100_grid_barrier.py --target gh200` passed with 0 failures across 2,160,000 premise rounds, and the negative control detects mismatches. `grid_stage_refines` assumes it at `sm_90a` (`grid_premise`). |
| `a100_ptx_shfl_sync_bfly` (`a100-ptx-shfl-sync-bfly/v1`) | `ptx_shfl_sync_bfly` | [PtxShflSync.v](../src/spec/target/PtxShflSync.v): in a one-dimensional block of whole warps, `shfl.sync.bfly.b32` with clamp 31, member mask -1 and offset 16, 8, 4, 2 or 1, executed by all 32 lanes, gives lane `l` the word of lane `l xor offset` | **Validated on A100:** [litmus](validation/ptx_shfl_sync/README.md) passed with 0 failures. |
| `h100_ptx_shfl_sync_bfly` (`h100-ptx-shfl-sync-bfly/v1`) | `ptx_shfl_sync_bfly` | The same statement on `h100@v0` | **Validated on GH200:** the same [litmus](validation/ptx_shfl_sync/README.md) passed with 0 failures. |
| `h100_tma_prefetch_conformance` (`h100-tma-prefetch/v1`) | `tma_prefetch_conformance` | A TMA L2 tensor prefetch of the in-kernel pre-split TN B map (rank 2, `SWIZZLE_128B`, box [32, 160]) is a cache hint: a run with such prefetches ends only as the run with them removed (below) | **Validated on GH200:** gated for narrow slice-batched TN B maps (rows at most 64 KiB apart); passes full stress checks with 0 mismatches and reduces converter TMA wait time. |

NVIDIA documents no accuracy bound for TF32 `mma.sync`, so the envelope reuses the reviewed A100 envelope and adds one allowance per instruction as the margin.
That margin covers every tested tile whose operands are zero or normal.
On both the H100 and the A100, a subnormal A or B operand times a large partner can exceed the envelope by more than an order of magnitude.
The hardware does not flush such operands; the pattern is consistent with products aligned by their nominal exponent ([record](validation/h100_device_premises/README.md)).
The premise therefore excludes subnormal operands (`mma_tf32_operandb`, [Tf32Numerics.v](../src/spec/target/Tf32Numerics.v)), for both profiles.
The guarded `mma.sync` routes check operand class in the kernel, as the `wgmma` guard does (`wg_operand_okb`): their guard tests `tc_okb` (`|x| < 2^56` and zero or not subnormal), so a tile with a subnormal word publishes the exact source chain, and their theorems need no caller condition on it.
The guard-free, flag-gated and packed forms, which skip the guard, still take "no operand word is subnormal" as a caller precondition (the `no-subnormal` value premise); `validate-caller` checks it only for views of at most 524,288 words.
The FP32 permitted sets are not profile parameters; their margin is the rounding up of each documented bound.
The H100 envelope is admissible for the ordered and split chains (`h100_tc_profile_admissible`, `h100_sg_profile_admissible` in [H100Tf32Profile.v](../src/analyses/split_tf32/H100Tf32Profile.v)), and [H100Profile.v](../test/profiles/H100Profile.v) instantiates the profile-parametric TF32 refinements at the H100 targets.
The FP16 MMA envelopes of `MmaNumerics.v` and `MmaSingleNumerics.v` mirror the A100 files with one extra allowance (19 allowances) and are bound on `h100@v0` by `h100-mma-fp16/v1` (`SourceH100MmaDotPolicy`, `Accuracy.H100_MMA_FP16`, disjoint from A100's 18-allowance `a100-mma-fp16/v1`).

The TMA bulk-store premise ([src/spec/target/TmaBulkStore.v](../src/spec/target/TmaBulkStore.v)) covers a sequence of epochs that reuse one shared buffer. Its litmus passed on GH200 (16 protocol runs, 986,350,080 words, 0 failures), with negative-control sensitivity confirmed (`control-no-wait-read`: 2/16 failing runs, 16,022,416 stale-epoch words; `control-overwrite-after-issue`: 16/16 failing runs, 195,613,232 corrupted words; [gh200-2026-12-16](validation/h100_device_premises/gh200-2026-12-16/README.md)). In each epoch, the threads write the buffer with generic stores, fence to the async proxy (`fence.proxy.async.shared::cta`) and meet at a barrier. One thread then issues `cp.async.bulk.tensor` (shared to global) and `cp.async.bulk.commit_group`. Before the next epoch's writes, that thread runs `cp.async.bulk.wait_group.read 0` and the threads meet at a barrier. Before the block exits, it runs `cp.async.bulk.wait_group 0`. It states three things:
- **Reads before reuse.** A store has finished reading its buffer before the next epoch's generic writes, so it stores the words its own epoch wrote.
- **Completion at exit.** Every store is complete in global memory when the kernel has exited, so the next stream-ordered kernel reads it.
- **Clipping.** A box element outside the tensor map's extents is not written.

In the model, `bulk_store_lands` covers the first two and `bulk_store_clips` the third. The direct convolution's store refinement and the width-128 GEMM's output layout use the premise as a hypothesis. The direct convolution switch is `wc_tma_store_adopted` in [WgmmaConvPlan.v](../src/analyses/wgmma/WgmmaConvPlan.v). The GEMM switch is the explicit store variant of `contraction.tf32_wgmma`.

The shifted-descriptor premise ([src/spec/target/WgmmaSwizzleShift.v](../src/spec/target/WgmmaSwizzleShift.v), profile `h100-wgmma-sw128-shift/v2`) models `wgmma` shared-memory matrix descriptors with the 128-byte swizzle, K-major, LBO 16 and SBO 1024 bytes, whose start lies `j` rows (`128*j` bytes) and `q` K slices (`32*q` bytes) past a 1024-byte pattern boundary, with the base offset field set to 0 (with the PTX formula `(start >> 7) & 7`, Hopper swizzles relative to the start address instead). It states that such a descriptor reads element `(r, k)` at the machine's address `wg_k_address`: the word the 128-byte swizzle places at row `j + r`, word `8*q + k` of the region (`wg_sw128_descriptor_reads`). The `h100@v0` instance lists only the shifts `j` in 0..6 that the kernel uses; shift 0 with base offset 0 is the documented case the machine already models.
- **Who uses it.** The tap-reuse form of the direct `wgmma` convolution stages one input region per filter row and reads tap `kw` through the `A` descriptor shifted by `kw` rows. [WgmmaConvTapReuse.v](../src/analyses/numerics/WgmmaConvTapReuse.v) runs the machine on the device's address map (`wc_run_read read`) and shows that, under the premise, such a run is a machine run (`wc_tapreuse_device_run_model`), so every published word is related by `tf32-wgmma-conv-output-budget/v1` (`wc_tapreuse_outputs_related_at` and `_documented`). The premise is a hypothesis of those theorems, of `wc_tapreuse_plan_reads` and `wc_tapreuse_a_reads`, and of `wgmma_sw128_shift_reads`; it is never an axiom.
- **Switch.** `wc_tap_reuse_adopted` in [WgmmaConvPlan.v](../src/analyses/wgmma/WgmmaConvPlan.v) is currently `false`: `wc_tapreuseb` is false for every shape, the standard one-ring form is emitted, and no emitted kernel currently rests on this premise.
- **Validation.** [check_h100_wgmma_swizzle_shift.py](../test/native/check_h100_wgmma_swizzle_shift.py) runs `m64n32k8` and `m64n64k8` at every shift and K slice over exact small-integer data, with generic-store and TMA placement, and asserts the base-offset-0 rows; see [h100_device_premises](validation/h100_device_premises/README.md).

The width-128 GEMM uses the multicast premise for each CTA’s half of one weight tile. It views the same packed weights as `[32, K/32, N]`, uses box `[32, 1, 64]`, and rounds the copied FP32 words with the existing RNA graph before WGMMA. The bulk-store variant uses a packed `[N, M, 1]` output and an unswizzled `[128, 64, 1]` box. Each consumer waits for previous reads before reusing its own shared buffer and waits for completion before exit. The placement, release, and output address proofs are in [WgmmaWideHopper.v](../analyses/wgmma/WgmmaWideHopper.v).

The TMA im2col premise ([src/spec/target/TmaIm2col.v](../src/spec/target/TmaIm2col.v)) covers one `cp.async.bulk.tensor.4d.shared::cluster.global.im2col.mbarrier::complete_tx::bytes` load through a map encoded by `cuTensorMapEncodeIm2col`, in the narrow class the kernel uses: rank-4 packed NHWC FP32, element strides 1, `SWIZZLE_128B`, 32 channels per pixel (one 128-byte row per pixel), at most 256 pixels per column, corners in [-16, 15], offsets in [0, 15], a channel start that is a multiple of 32, and a destination that is a 1024-byte multiple. It states two things (`i2_completes`, `i2_places`):
- **Completion.** The load signals exactly `128 * pixels` bytes on its mbarrier, so a phase whose `expect_tx` counts the box completes only after the load.
- **Placement.** Element `(i, c)` of the box lies at `wg_xor_swizzle 3 (dst + 128 i + 4 c)` (the `wgmma` model's 128-byte swizzle; with a 1024-byte aligned `dst` this is the documented row phase) and holds channel `c_start + c` of the `i`-th pixel of the bounding box after the base pixel, `W` fastest, then `H`, then `N` (crossing rows and images), shifted by the im2col offsets, or +0 when that pixel is outside the tensor.

Nothing is claimed about other destinations: when base offset is nonzero (`j`), Hopper swizzles relative to the start address.
- **Who uses it.** The im2col form of the direct `wgmma` convolution (`wc_im2colb`): linear 128-position machine tiles and one 256-pixel im2col box per chunk of a super tile. [WgmmaConvIm2col.v](../src/analyses/numerics/WgmmaConvIm2col.v) shows that under the premise the word at every address the plan's `A` descriptors read is the machine's raw `A` word (`wc_im2col_a_reads`), so with the machine guard the image is the `A` part of `wc_staged` (`wc_im2col_a_staged`, `_h100`): the operand tile of the existing stage, and the stage relation `tf32-wgmma-conv-output-budget/v1` is unchanged. The premise is a hypothesis of those three theorems only.
- **Switch.** `wc_im2col_adopted` in [WgmmaConvPlan.v](../src/analyses/wgmma/WgmmaConvPlan.v) controls this path; setting it to `false` disables `wc_im2colb` for every shape and falls back to the rectangular form.
- **Validation.** [check_h100_tma_im2col.py](../test/native/check_h100_tma_im2col.py); see [tma_im2col](validation/tma_im2col/README.md).

The TMA L2 prefetch premise ([src/spec/target/TmaPrefetch.v](../src/spec/target/TmaPrefetch.v)) models `cp.async.bulk.prefetch.tensor.2d.L2.global.tile` (MLIR `nvvm.cp.async.bulk.tensor.prefetch`): no destination, no mbarrier, no bulk group.
- **Claim.** A cache hint only: a run with admitted prefetches can end only as the same run with every prefetch removed (`tma_prefetch_conformance`). So it writes no shared or global word, changes no mbarrier phase or transaction count, and changes no word a later load returns. Under it, `tma_prefetch_transfer` carries every property of the prefetch-free program to the program with the prefetches.
- **Who uses it.** The in-kernel pre-split TF32 `wgmma` GEMM (`emit/WgmmaPresplitGemmPrinter.v`), only for a slice-batched TN B whose rows are at most 64 KiB apart (`wpi_pf_max_pitch`). Its converter's lead thread prefetches the raw B box of chunk `g + 4`. Shapes with larger row strides emit the non-prefetched form unchanged.
- **Scope checks.** `runtime/backend/mlir_nvvm.py` refuses any other TMA prefetch opcode, and any prefetch that is not on `%kwp_tmbp` of a description with the `[32, 160]` 128B B map.
- **Switch.** Setting `wpi_pf_max_pitch` to 0 disables prefetch emission for every shape.
- **Validation.** Verified on GH200 with full stress checks (`--full-checks --stress 4 --stress-only`, 0 mismatches).

The grid-barrier ordering premise P1 ([src/spec/target/GridBarrier.v](../src/spec/target/GridBarrier.v)) models a cooperative launch on `a100@v0` with a one-dimensional grid of `n` blocks, `1 <= n < 2^31`, whose grid barriers are each the fixed sequence `bar.sync 0`; thread 0 of each block: `inc = (%ctaid.x == 0) ? 0x80000001 - n : 1`, `old = atom.add.release.gpu.global.u32 [ctr], inc`, spin on `ld.acquire.gpu.global.u32 v, [ctr]` until bit 31 of `v xor old` is set; `bar.sync 0`, on a launch-private 32-bit counter that is 0 at launch, and whose threads execute the same grid-barrier occurrences, finishing only with the global memory of a finished run of the reference collective machine extended with the grid release ([src/spec/machine/GridRelease.v](../src/spec/machine/GridRelease.v), `execute_grid`).
- **Model reading.** The device behaviour `device launch init final` is a parameter, never an axiom. The counter has its own 128-byte-aligned allocation outside the model memory (`grid_counter_separated`). "The same occurrences" is read on the machine (`grid_occurrences_aligned`). Only global allocations are compared (`global_memory_equiv`). The ordering clause of P1 is a fact of the machine: `ReleaseGrid` needs every thread of the launch waiting at one grid occurrence (`release_grid_all_waiting`), and a waiting thread takes no step until a release resumes it (`advance_grid_waiting`).
- **Counter arithmetic, proved without a premise.** One round adds exactly `2^31` (`grid_round_sum`); before the round's `n`-th arrival the generation bit is unchanged (`grid_generation_prefix`, where `n < 2^31` is used); at the `n`-th it toggles and bits 0..30 are 0 again (`grid_generation_round`), so the counter is periodic and needs no bound on the number of rounds.
- **Obligation of every kernel that uses it.** `grid_occurrences_aligned` is a hypothesis of the device relation only and is never assumed at the admission or compiler theorem level. For every kernel the persistent pass emits, `grid_barrier_launch_ok` (alignment, counter separation and alignment, `n < 2^31`) must be proved from the source structure by the theorem `grid_structure_launch_ok` (proved in analyses/grid/GridStructure.v, no premise, for every body of the persistent shape `persistent_body spec` with `persistent_spec_check spec = true`, under the runtime contract `grid_runtime_contract`): grid barriers only at the top level of a block-uniform loop with a launch-uniform trip count, no early return or exit before the last barrier, and no other instruction touching the counter. The end-to-end refinement compares global allocations only and must not rely on shared or private contents surviving a grid barrier.
- **Co-residency (P2)** occurs in no statement. It is a runtime contract: an occupancy check at plan time, the `.minnctapersm` hint at build time, the driver's refusal treated as a plan failure, and a launch watchdog.
- **Confluence.** [GridConfluence.v](../src/analyses/grid/GridConfluence.v) proves, with no premise, that every two finished runs of the grid machine from a common state are equivalent (equal threads, byte-equivalent memory) when every reachable state satisfies the collective frontier condition `frontier_nonconflicting` (`grid_race_free_runs_join`, `execute_grid_deterministic`). A grid release is enabled only when every thread waits at it, so that condition is per-phase race freedom; the one-step diamond holds for every pair of enabled grid actions, and no progress certificate is used. [GridKernel.v](../src/analyses/grid/GridKernel.v), `grid_device_canonical`, connects this to P1: for a persistent-shape body under the runtime contract and per-phase race freedom, the device's final global memory is that of every finished grid run. A kernel theorem then still owes race freedom and the canonical run against the source.
- **Phases as collective launches.** [GridPhases.v](../src/analyses/grid/GridPhases.v) relates phase `G` of a persistent kernel to the ordinary collective launch `phase_body G` (the prologue, the bound constants, `t = c_G`, the segment, `return`) started from the memory the earlier phases left: every grid action other than the release is one phase-launch action and conversely, with the same memory accesses (`phase_forward`, `phase_backward`, `phase_frontier`). From per-phase obligations on the phase launches (race freedom, a progress certificate, a kernel invariant `Ok G` on phase-start memories carried by every finished run, and the prologue rebuilding the phase-0 environment), `grid_phases_race_free` discharges the race-freedom hypothesis of `grid_device_canonical` and `grid_phases_canonical` builds a finished grid run whose memory satisfies `Ok trip`. [GridPhaseKernel.v](../src/analyses/grid/GridPhaseKernel.v), `grid_device_phases`, composes them with P1: every final global memory of the device is `global_memory_equiv` to a memory satisfying `Ok trip`. Shared and private contents are never carried across a grid barrier: each phase launch's obligations hold from every phase-start memory satisfying `Ok G`, whatever it holds there.
- **The GH200 instance and the target's premise.** `h100_grid_barrier_conformance` (profile `h100-grid-barrier/v1`) is the same definitional instance of `grid_barrier_conformance` on `h100@v0`. The trusted `grid_stage_refines` ([GridSourceRefinement.v](../src/spec/problem/GridSourceRefinement.v)) assumes `grid_premise target`: the h100 instance when the target's architecture is `sm_90a`, the a100 instance otherwise. The kernel theorems (`grid_device_canonical`, `grid_device_phases`, the RNN and GRU pass and kernel theorems) state the generic `grid_barrier_conformance`, so both instances instantiate them, and `grid_premise_conformance` ([RnnGridRefinement.v](../src/forms/rnn_persistent/RnnGridRefinement.v)) turns either into it. `rnn_terminal_extension` admits `sm_80` and `sm_90a`.
- **Validation.** [check_a100_grid_barrier.py](../test/native/check_a100_grid_barrier.py) runs rounds of message passing through the barrier (every block loads every block's words of the round; the buffer is reused two rounds later) at 1 to 432 blocks, checks the final counter is `(rounds mod 2) * 2^31`, and runs a negative control (`bar.sync` only) that must report mismatches.

An `h100@v0` description names these premises, `h100-mma-f32-tf32-m16n8k8-envelope/v1`, 11 allowances per instruction, and the profile theorems (`..._at`) of its TF32 results.
The mixed-pipeline stage theorems of the `mma.sync` budget stages (`numerics/output/Tf32PipelineStage.v`) are profile theorems as well: `tc`, `sg`, `tg`, `tr`, `tn`, `tq`, `tqe`, `tre`, `tri` and `t3_mixed_stage_sound_at` relate each stage to its source chain within the profile budget, under the premises at the profile.
An `h100@v0` pipeline reports them at `h100_mma_tf32_envelope_parameters` with the H100 premises, and composes by `source_mixed_pipeline_bound_check_sound_h100`, the H100 instance of `source_mixed_pipeline_bound_check_sound_profile` (the `mma.sync` stages at the H100 envelope, the pre-split `wgmma` stage at the documented parameters).
The direct TF32 `wgmma` convolution stage (`contraction.tf32_wgmma [grid] ["conv"]`, `emit/WgmmaConvPrinter.v`) composes the same way: its relation `tf32-wgmma-conv-output-budget/v1` is the convolution's declared chain `tg_source_chain` within `tg_output_budget_at` at the documented `wgmma` parameters (20 allowances per instruction), stated by `wc_mixed_stage_sound` and `wc_mixed_stage_progress` under `h100_wgmma_tf32_documented_conformance`; `wc_pipeline_plan` is `None` without the `wgmma` and TMA capabilities, so every `a100@v0` statement is unchanged.
The same request on a convolution source with a scalar epilogue between its fold and its store (the template of `contraction.tf32_row_conv_epilogue`) prints the im2col form with the epilogue at its accumulator store (`emit/WgmmaConvEpiloguePrinter.v`, tried after the plain `wgmma` convolution): its relation `tf32-wgmma-conv-epilogue-output-budget/v1` is the exact epilogue of logged words within the same budget, stated by `wce_mixed_stage_sound` and `wce_mixed_stage_progress` under the same premise, with the im2col load premise as for the plain im2col stage; `wce_pipeline_plan` is `None` without the `wgmma` and TMA capabilities.
The pre-split request (`contraction.tf32_wgmma [grid] ["presplit"]`) on a pre-split source with such an epilogue (the template of `analyses/ordered_gemm/GemmPresplitEpilogueTemplate.v`, e.g. a Linear bias and its activation) prints the pre-split kernel with the epilogue at its accumulator store, both the voted registers and the fallback (`emit/WgmmaPresplitEpiloguePrinter.v`): its relation `presplit-tf32-wgmma-epilogue-output-budget/v1` is the exact epilogue of logged words within the pre-split budget, stated by `wpe_mixed_stage_sound` and `wpe_mixed_stage_progress` under the same premise; `wpe_pipeline_plan` is `None` without the `wgmma` and TMA capabilities, and a stage without an epilogue recipe prints as before.
These are the premises the single-stage `h100@v0` TF32 refinements already state, so a mixed pipeline relies on nothing its stages do not.
The phase epilogue stage (`tqe`, over `source_api_tf32_phase_epilogue_refinement_views_at`) and the three-component split convolution (`t3`, over the profile split-chain bounds of `analyses/numerics/SplitTf32Conv*.v`, which also need `sg_profile_admissible`) are stated the same way, so the H100 theorem covers every mixed pipeline and the policy gate of `runtime/compiler/pipeline.py` accepts each of these stages on `h100@v0` only with its stated stage theorem and the H100 premise.
The `contraction.split_tf32_conv` request is selected on a target that declares the TF32 m16n8k8 instruction (`capability_tf32_mma_m16n8k8`: `t3_targetb` in `core/SplitTf32SourcePlan.v` and the form in `forms/split_tf32_conv/Extension.v`), as the other TF32 gates are. An `h100@v0` description reports its stage theorem as `t3_mixed_stage_sound_at` at the H100 envelope with the 11-allowance native budget, and the exact-real bound `l2t3_published_exact` (`bench/problems/kernelbench_l2_common/SplitConvPolicy.v`), stated for the A100 envelope only, as `not-stated-for-h100@v0`.

### Runner host pins

[hosts/h100-host/toolchain_pins.json](hosts/h100-host/toolchain_pins.json) is the single-profile `h100@v0`
pins file for an H100 runner: the pinned tool versions at the
runner's paths, and the runner's driver `580.196.07`.
The pinned driver is a pins value, not a profile constant: every launcher compares the device's driver with the
`cuda_driver` of the receipt's pins (`profiles.pinned_driver`), so the A100 compile-only pins keep `580.178.04`.
The runner's tools have the recorded contents, so its pins have no `sha256` section.
[hosts/h100-host/activate](hosts/h100-host/activate) also sets `KCERT_PROFILE`, the bench device and the lock
`/tmp/kdv-h100-gpu0.lock`. The device check of `h100@v0` (compute capability 9.0, a name containing `H100` or
`H200`) admits `NVIDIA H100 80GB HBM3` and GH200; it refuses an A100.

### Compile-only builds

Hosts without a Hopper GPU cannot load `sm_90a` code.
`kcert.Session.build(..., target="h100@v0")` runs every backend step without a device: replay, lowering, the PTX check, `ptxas -arch=sm_90a`, the `sm=90a` cubin check, the inspector's `h100@v0` bounds, and the extracted resource check.
Local toolchain pins can select the `h100@v0` profile and `sm_90a` target via `KCERT_TOOLCHAIN_PINS` (see [hosts/example/](hosts/example/)).

## Scratchpad tile profiles (AWS Trainium and Google TPU)

Four non-CUDA accelerator profiles share KCert's unified `scf.for -> ScratchpadTileIR` compiler (`tile.compile` / `kcert.lower_tile`) with the minimal two-state numerical policy (`"exact"` or `"bounded"`):

| Profile | Architecture | Backend & Artifact | Systolic / MXU Geometry | On-Chip Scratchpad & Sync | Target-Gated `TileSchedule` Extensions |
| --- | --- | --- | --- | --- | --- |
| `trn1@v0` | `nc_v2` (AWS Trainium1) | `neuron-nki` (`.nki.py` via `NkiAtomicPrinter.v`) | `128x128` stationary x `128x512` moving BF16 -> FP32 Tensor Engine | SBUF: `128` partitions x `196,608` B (`192 KiB/part`); PSUM: `8` banks (`128x512` FP32) | `superblock_m/n`, `double_buffer`, `psum_banks`, `hoist_readonly`, `dual_engine_split`, `offload_ve_to_se`, `pack_128`, `fuse_exp_scale`, `sbuf_ssa_unpin` |
| `trn2@v0` | `nc_v3` (AWS Trainium2) | `neuron-nki` (`.nki.py` via `NkiAtomicPrinter.v`) | `128x128` BF16 & `256`-deep OCP `float8_e4m3fn` `double_row` Tensor Engine | SBUF: `128` partitions x `229,376` B (`224 KiB/part`); PSUM: `8` banks; `LNC=2` `nisa.core_barrier` | All `trn1@v0` options plus `spmd_lnc2` (`LNC=2` SPMD) and `fp8_double_row` (`K_p <= 256` FP8) |
| `tpu_v5e@v0` | `tpu_v5e` (Google TPU v5e) | `mosaic-tpu` (`.tpu.mlir` via `MosaicAtomicPrinter.v`) | `128x128` BF16 -> FP32 MXU, `8x128` XLU transpose | VMEM: `16 MiB` (`16,777,216` B, 4 KiB-aligned); `8` async DMA semaphores (`0..7`) | Generic tile scheduling (`superblock_m/n`, `double_buffer`, `hoist_readonly`); Trainium-only flags rejected fail-closed |
| `tpu_v6e@v0` | `tpu_v6e` (Google TPU v6e) | `mosaic-tpu` (`.tpu.mlir` via `MosaicAtomicPrinter.v`) | `256x256` BF16 -> FP32 MXU, `8x128` XLU transpose | VMEM: `32 MiB` (`33,554,432` B, 4 KiB-aligned); `8` async DMA semaphores (`0..7`) | Generic tile scheduling; wider `256x256` MXU & `d_head <= 256` SDPA; Trainium-only flags rejected fail-closed |

- **Fail-closed target isolation:** CUDA targets (`a100@v0`, `h100@v0`) reject `tile.compile`, and Trainium/TPU targets reject CUDA/Hopper passes (`contraction.tf32_wgmma`, `contraction.tf32_mma_bmm`, etc.) as well as target-illegal `TileSchedule` flags (enforced in Rocq by `TileSchedulePasses.tile_schedule_target_legalb`).
- **Build-time translation validation:** `kcert/build.py` automatically passes Rocq's emitted `lifecycle_manifest` to `compile_nki_source` (`verify_nki_lifecycle_manifest` in `runtime/backend/neuron_nki.py`) or `compile_mosaic_mlir` (`verify_mosaic_dma_manifest` in `runtime/backend/mosaic_tpu.py`) and records the parsed manifest in each stage's build receipt.
- **Compile-only hosts:** On hosts without `neuronx-cc` or a live JAX TPU runtime, `Session.build()` validates syntax, hardware limits, and manifest correspondence and returns `compile_status = "compile_only_host"`, while `test/trainium/nki_isa_sim.py` and `test/tpu/mosaic_sim.py` provide full physical ISA simulation for `--sim` verification.

## What remains A100-specific

- `h100@v0` is the second Rocq profile instance; its `fp32_approx` and `wgmma` premises are validated on Hopper hardware, and TF32 `mma.sync` excludes subnormal operands on both profiles (`mma_tf32_operandb`). TF32 device premises are parameterized per profile (`mma_tf32_numerical_conformance params`, `mma_tf32_native_responds_at params`), static workgroup limits are read from the target, and capability gates use declared capabilities (`capability_tf32_mma_m16n8k8`, etc.). The A100 theorems keep their names and statements, so `a100@v0` reports `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds`.
- The register allocation rule of the cubin inspector and of `source_artifact.resource_request` (256-register warp granules, warp count rounded up across `register_sub_partitions := 4` sub-partitions of 16,384 registers in [Resources.v](../src/spec/target/Resources.v) `launch_registers_block` and both profiles' `Limits.v`) applies to both `sm_80` (`a100@v0`) and `sm_90a` (`h100@v0`). Live launch refusal for a block that fits the flat 65,536 budget but exceeds the 4-sub-partition budget has been verified on both A100 (288 threads at 200 regs) and GH200 (288 threads at 199 regs -> 57,600 flat vs 76,800 sub-partitioned, refused with `cudaErrorLaunchOutOfResources`; [gh200-limits.json](validation/h100_device_premises/gh200-2026-12-16/gh200-limits.json)).
- The FP16 MMA policy budget (`spec/problem/MmaNumericalProfiles.v`) and the exact-real three-component convolution bound (`bench/problems/kernelbench_l2_common/SplitConvPolicy.v`) are stated for the A100 envelopes only.
- `runtime/search/kernelbench_relu.py` is an experiment bound to the default profile and the CUDA 12.3 `nvcc` path.
- `runtime/litmus/test_litmus.py` targets the default profile unless `KCERT_PROFILE` selects another; it passes under both `a100@v0` and `h100@v0`.
- The `ci/run_all_ci.py` step names say "A100"; the steps run the differential suites on the selected device.
- In the bench harness, only the defaults of [bench/common/target.py](../bench/common/target.py) name the A100; `KCERT_PROFILE`, `KCERT_BENCH_DEVICE` and `KCERT_BENCH_LOCK` select others ([bench README](../bench/README.md#target-and-device)).
  Recorded evidence, the scripts that retain or verify it, the generated reproduction commands of the transposed-convolution packages, docstrings, plot titles, and the `nvcc` paths of a few baseline builds still name the A100 or CUDA 12.3.
  The A100 envelope probes under `test/` are unchanged.
