# Trust boundary

This chapter identifies the parts of a KCert result that Rocq proves and the parts that it does not prove.
Read [source refinement](SOURCE_REFINEMENT_MODEL.md) for the guarantee and [numerical foundations](FLOATING_FOUNDATIONS.md) for the axiom policy.

## Evidence kinds

This chapter uses four evidence kinds.

| Kind | Meaning |
| --- | --- |
| Proved | A Rocq theorem. Its premises remain part of its statement. |
| Checked by CI | A script in `ci/` examines the result. The local merge gate `scripts/merge_gate.py` runs it before a merge. |
| Checked on data | Python or native code examines a finite set of recorded inputs or outputs. |
| Assumed | A premise, hypothesis, or correspondence that no proof or check establishes. |

The merge gate is `scripts/merge_gate.py` (see [Integrity checks](#integrity-checks)).
A maintainer runs it locally before a merge, because the proof build needs the pinned Rocq toolchain and the shared proof cache.
GitHub does not require it to pass.
The workflow `.github/workflows/ci.yml` runs only the checks that need no proof compiler and no GPU, and is triggered manually via `workflow_dispatch`.
Thus, "checked by CI" identifies a check that the local gate runs, though GitHub CI does not enforce running it automatically before every merge.

## Summary

The development declares no axioms.
The strict audit closes `22,133` listed statements (`22,123` in `test/check_statement_assumptions.v` and `10` in `test/check_division_assumptions.v`) under the global context.
Numerical results use at most four standard library axioms from the Rocq real numbers and Flocq 4.2.2 (including `src/spec/profiles/h100_v0/Tanh.v`, which imports classical `Stdlib.Reals.Reals` within this same set of four axioms):

- `ClassicalDedekindReals.sig_forall_dec`
- `ClassicalDedekindReals.sig_not_dec`
- `Classical_Prop.classic`
- `FunctionalExtensionality.functional_extensionality_dep`

The trusted base is not in axioms.
It is in four other areas:

1. Named hypotheses about device instructions. Each has a profile-parametric form and a named instance per profile: both the A100 instances and the Hopper (`h100@v0`) instances have live device evidence ([record](validation/h100_device_premises/README.md)), as does the Hopper TF32 `wgmma` premise. **The TF32 `mma.sync` premise excludes subnormal operands on both profiles**: both devices exceed the envelope on tiles where a subnormal operand multiplies a large partner (see the table). The guarded routes check operand class in the kernel (`tc_okb`), so their theorems need no caller condition on it; the guard-free forms take it as a caller precondition (the `no-subnormal` value premise). Theorems state these hypotheses as premises.
2. The correspondence between printed MLIR text and its model. No theorem gives the meaning of printed text.
3. The external parser, LLVM, `ptxas`, the CUDA driver, and the device.
4. Python code: the source converter, launch glue, native comparators, and certificate arithmetic.

## What Rocq proves

| Result | Statement | Where |
| --- | --- | --- |
| Source-stage refinement | Safety refinement implication: every complete run of an accepted candidate stage produces a caller-visible memory that some complete run of the previous stage produces (exact byte equivalence, distinguishing `+0.0` and `-0.0`). | `source_refines` in [SourceGuarantee.v](../src/spec/contract/SourceGuarantee.v); `source_stage_refines_spec` |
| Numerical refinement | Safety refinement implication: each output slot of a complete candidate run is NaN-class equal to a source outcome or within a stated unit budget (`floating_budget_equiv`); other memory is framed. At `budget = 0`, `floating_budget_equiv` identifies `+0.0` and `-0.0` (both map to `0` finite units) as well as NaN payloads, whereas exact `source_refines` distinguishes signed zeros. | `source_numerical_refines` in [SourceGuarantee.v](../src/spec/contract/SourceGuarantee.v); [FloatingNumericalBudget.v](../src/spec/ir/FloatingNumericalBudget.v) |
| Stage completion | For standard stages, completeness and termination are proved separately from `source_refines`: a complete run exists, no infinite execution exists, and every maximal finite execution is equivalent to it. Cooperative grid stages (`grid_stage_refines`) are safety-only without a termination proof because co-residency (P2) is excluded. | `admitted_source_family` (`admitted_family_complete`, `admitted_family_no_infinite_execution`) in [BaselineSource.v](../src/spec/problem/BaselineSource.v); `phase_source_reference_exists` in [PhaseAdmission.v](../src/spec/machine/PhaseAdmission.v); [GridSourceRefinement.v](../src/spec/problem/GridSourceRefinement.v) |
| Caller checks | The input-contract, value-premise, launch, and resource checkers are sound. | `check_input_contract_spec`, `check_value_premises_sound` |
| IEEE FP32 semantics | Add, multiply, FMA, subtract, divide, square root, conversions, and comparisons are bit-exact. Subnormals are kept; FMA occurs only as `math.fma`. | [FloatingCompute.v](../src/spec/ir/FloatingCompute.v) |
| Declared software functions | `fp32-exp-approx/v1`, `fp32-erf-approx/v1`, the log profiles, and `fp32-div-approx/v1` are fixed graphs of strict operations with proved accuracy bounds. | [FP32 erf guide](FP32_ERF_GUIDE.md) and related guides |
| TF32 accumulation | The chain of MMA steps composes per-step allowances into a stage budget. | `mma_tf32_chain_error` |
| Numerical chain bounds | Per-stage lemmas bound each output against the exact real result, under stated premises. | Package `ChainPolicy.v` files, for example `l2ph2_aligned_original` |

## Hardware hypotheses

Theorems state device behavior as hypotheses, not as axioms.
A theorem that uses a hypothesis includes it in its statement.

| Hypothesis | Claim | Where | Evidence | Tracked by CI |
| --- | --- | --- | --- | --- |
| `a100_fp32_approx_instructions_conformance`, the A100 instance of `fp32_approx_instructions_conformance` | `ex2.approx`, `rcp.approx`, and `lg2.approx` results are in declared sets. The device is deterministic and equal to the model `hw`. | [HardwareArithmetic.v](../src/spec/target/HardwareArithmetic.v) | Exhaustive sweeps on the selected A100 (2^32 inputs; 2^29 for the `ex2` determinism check). A witness proves satisfiability. | Yes: `ci/hardware_axioms.py` lists the statements of both names. |
| `a100_mma_tf32_numerical_conformance`, the A100 instance of `mma_tf32_numerical_conformance params` | Each scalar result of `mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32` is finite and within the stated envelope of the exact result. | [Tf32Numerics.v](../src/spec/target/Tf32Numerics.v), [MmaTf32Numerics.v](../src/spec/profiles/a100_v0/MmaTf32Numerics.v) | **Validated for zero-or-normal operands (subnormal operands excluded).** The 530,304 outputs of the recorded case set hold, and the largest uses 32.4% of the budget ([envelope](A100_TF32_MMA_NUMERICAL_ENVELOPE.md)). Of 32,768 added outputs whose dot has a subnormal A or B operand times a large partner, 113 exceed the envelope, needing up to 213 allowances instead of 10 ([record](validation/h100_device_premises/README.md)). | Yes: `ci/hardware_axioms.py` |
| `mma_tf32_native_responds`, the A100 instance of `mma_tf32_native_responds_at params` | The instruction returns for every guarded input. | [Tf32MmaChain.v](../src/analyses/tf32mma/Tf32MmaChain.v) | Native execution | Yes: `ci/hardware_axioms.py` |
| `a100_mma_tf32_operand_bits_conformance`, the A100 instance of `mma_tf32_operand_bits_conformance` | `mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32` reads only bits [31:13] of each A and B operand register: a result of an input is a result of the input with the 13 low operand bits cleared. The single-pass TF32 GEMM's guarded and guard-free kernels (`contraction.tf32_mma_gemm`), the same kernels printed by `contraction.tf32_mma_bmm` (excluding its guarded small tile), and the guard-free kernel of `contraction.tf32_mma_gemm_epilogue`, feed `w + 0x1000` instead of `(w + 0x1000) & 0xffffe000`; on the non-NaN words its guard admits the two agree in bits [31:13] (`tm_printed_word_keep`), so under the premise every printed chain of a guarded tile is a machine chain (`tm_printed_chain_transfer`; for the guard-free kernel of an in-range caller `tm_printed_chain_transfer_in_range`, [Tf32MmaGemmOperandBits.v](../src/analyses/split_tf32/Tf32MmaGemmOperandBits.v)). | [MmaTf32OperandBits.v](../src/spec/target/MmaTf32OperandBits.v) | **Validated on A100 80GB PCIe:** 34,359,738,368 outputs over four word families (every bit pattern, the GEMM range, the printed words `w + 0x1000`, subnormals, infinities and NaNs) are bitwise equal, NaN payloads included, for raw and cleared operands; flipping bit 13 instead changes 99.6% of the outputs (negative control) ([test/native/check_a100_mma_tf32_operand_bits.py](../test/native/check_a100_mma_tf32_operand_bits.py), [record](validation/a100_mma_tf32_operand_bits/operand_bits.json)); the envelope probe's one-tile check agrees | Yes: `ci/hardware_axioms.py`, profile `a100-mma-tf32-operand-bits/v1` |
| `h100_fp32_approx_instructions_conformance`, the H100 instance of `fp32_approx_instructions_conformance` | As for A100, on `sm_90a`: results in the documented PTX permitted sets | [h100_v0/HardwareArithmetic.v](../src/spec/profiles/h100_v0/HardwareArithmetic.v) | **Validated on Hopper hardware:** exhaustive sweeps of 2^32 inputs per instruction with 0 violations; the maximum ratios equal the A100 ones (`ex2` 0.865, `rcp` 0.487, `lg2` 0.9815 of the bound); all 2^32 words are bitwise deterministic across runs and SMs ([record](validation/h100_device_premises/README.md)) | Yes: `ci/hardware_axioms.py` |
| `h100_mma_tf32_numerical_conformance`, the H100 instance of `mma_tf32_numerical_conformance params` | As for A100 on `sm_90a`, with 11 allowances per instruction (the A100 envelope plus one) | [h100_v0/MmaTf32Numerics.v](../src/spec/profiles/h100_v0/MmaTf32Numerics.v) | **Validated for zero-or-normal operands (subnormal operands excluded).** On Hopper hardware, 588 of 2,365,312 outputs with subnormal A/B operands times a large partner exceed the envelope (needing up to 315 allowances instead of 11); on zero-or-normal tiles, 0 violations in 2,371,328 outputs, with the largest using 17.4% of the budget (at most 2 allowances) ([record](validation/h100_device_premises/README.md)) | Yes: `ci/hardware_axioms.py` |
| `h100_mma_tf32_native_responds`, the H100 instance of `mma_tf32_native_responds_at params` | The instruction returns for every guarded input. | [H100Tf32Profile.v](../src/analyses/split_tf32/H100Tf32Profile.v) | Native execution on Hopper hardware: every probe input returned ([record](validation/h100_device_premises/README.md)) | Yes: `ci/hardware_axioms.py` |
| `h100_wgmma_tf32_documented_conformance`, the documented-derived instance of `wgmma_tf32_numerical_conformance params` | Each scalar result of `wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32` with zero-or-normal operands is finite and within the stated envelope of the exact result. | [WgmmaTf32Numerics.v](../src/spec/target/WgmmaTf32Numerics.v) | Derived from the PTX ISA wording. **Validated on Hopper hardware:** 107,176,960 outputs of `m64n128k8` with the printer's descriptors, 0 violations; the largest uses 10.5% of the budget, at most 3 of the 20 allowances. Subnormal operands, outside the guard, are not flushed and can exceed the envelope ([envelope](H100_WGMMA_TF32_ENVELOPE.md), [record](validation/h100_device_premises/README.md)) | Yes: `ci/hardware_axioms.py`, profile `h100@v0` |
| `a100_mma_bf16_numerical_conformance`, the A100 instance of `mma_numerical_conformance bf16_mma_normal_spec bf16_mma_k16_parameters` | Each scalar result of `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32` with zero-or-normal BF16 operands that pass the guard is finite and within 18 allowances of the exact result. | [MmaBFloatNumerics.v](../src/spec/target/MmaBFloatNumerics.v), [a100_v0/MmaBFloatNumerics.v](../src/spec/profiles/a100_v0/MmaBFloatNumerics.v) | **Validated on A100:** 0 violations in 104,275,550 outputs with zero-or-normal operands (33,403,614 of them from a run with zero operands), at most 49.4% of the budget ([record](validation/mma_edge_operands/README.md)). Subnormal operands exceed the budget by up to 28×, so the premise excludes them and the caller check refuses them | Yes: `ci/hardware_axioms.py` |
| `h100_wgmma_bf16_numerical_conformance`, the H100 instance of `mma_numerical_conformance bf16_mma_normal_spec bf16_mma_k16_parameters` | Each scalar result of `wgmma.mma_async.sync.aligned.m64n8k16.f32.bf16.bf16` with zero-or-normal BF16 operands that pass the guard is finite and within 18 allowances of the exact result. | [MmaBFloatNumerics.v](../src/spec/target/MmaBFloatNumerics.v), [h100_v0/MmaBFloatNumerics.v](../src/spec/profiles/h100_v0/MmaBFloatNumerics.v) | **Validated on GH200 (subnormal operands excluded; not yet tested on PCIe/SXM H100):** 0 violations in 43,711,648 outputs with zero-or-normal operands (8,348,760 of them from a run with zero operands), at most 26.2% of the budget ([record](validation/mma_edge_operands/README.md)). Subnormal operands exceed the budget by up to 28×, so the premise excludes them and the caller check refuses them | Yes: `ci/hardware_axioms.py` |
| `h100_wgmma_e4m3_numerical_conformance`, `h100_wgmma_e5m2_numerical_conformance`, the H100 instances of `fp8_mma_numerical_conformance` | Each scalar result of `wgmma.mma_async.sync.aligned.m64n8k32.f32` with finite E4M3 (or E5M2) operands that pass the guard is finite, and its error is within both of these bounds (`fp8_mma_error`): 34 allowances of 2^-13 of `max(norm, 2^E)`, where `2^E` is the binade of the nonzero product or seed of largest nominal exponent (a subnormal operand counts as exponent 1); and 34 allowances of 2^-10 (E4M3) or 2^-11 (E5M2) of the norm. With zero or normal operands `2^E` is at most the norm, so the first bound reduces to the standard norm bound. This is an error bound, not a model of the device. | [MmaFp8Numerics.v](../src/spec/target/MmaFp8Numerics.v), [h100_v0/MmaFp8Numerics.v](../src/spec/profiles/h100_v0/MmaFp8Numerics.v) | **Validated on GH200 (not yet tested on PCIe/SXM H100):** live GH200 sweeps across nine families produced E4M3 300,941,688 and E5M2 300,939,198 guarded outputs with 0 violations, largest ratio 0.8355 (E4M3, `pileup`) and 0.7326 (E5M2, `pileup`) ([record](validation/mma_edge_operands/gh200-option-c.json)). Offline checks of worst recorded words (`c_ratio.py`) reach at most 85.3% (E4M3) and 79.6% (E5M2) of the bound, and the device model bounds the error by 1/33 (E4M3) and 1/65 (E5M2) of the norm. Zero-or-normal operands: 0 violations in 72,280,256 outputs, at most 83.6% of the budget ([record](validation/mma_edge_operands/README.md)) | Yes: `ci/hardware_axioms.py` |
| `a100_mma_half_numerical_conformance`, the A100 instance of `mma_half_numerical_conformance` (`a100-mma-f16-m16n8k16-envelope/v1`) | Conditional FP16-input, FP16-accumulator envelope for `mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16` on zero-or-normal FP16 operands that pass the guard (denominator 1024, 18 rounding allowances). The H100 mirror (`h100_mma_half_numerical_conformance`, 19 allowances) backs `h100-mma-fp16/v1` (`H100Fp16MmaPolicyTheory.v`) with `capability_f16_mma_m16n8k16 := true` on `h100@v0`, while `source_mma_policy_targetb` keeps `a100-mma-fp16/v1` gated to `a100-core-scalar-fp/v1`. | [MmaNumerics.v](../src/spec/target/MmaNumerics.v), [a100_v0/MmaNumerics.v](../src/spec/profiles/a100_v0/MmaNumerics.v), [h100_v0/MmaNumerics.v](../src/spec/profiles/h100_v0/MmaNumerics.v) | Conditional specification envelope; A100/H100 policy separation and budget soundness proved in [H100Fp16MmaPolicyTheory.v](../src/analyses/staged/H100Fp16MmaPolicyTheory.v) and verified by `test_passes_and_policies.py`. | Axiom-closed in `test/check_statement_assumptions.v`; not listed in `ci/hardware_hypothesis_policy.json` |
| `a100_mma_single_numerical_conformance`, the A100 instance of `mma_single_numerical_conformance` (`a100-mma-f32-f16-m16n8k16-envelope/v1`) | Conditional FP16-input, FP32-accumulator envelope for `mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32` on zero-or-normal FP16 operands and zero-or-normal FP32 accumulator that pass the guard (denominator 2^23, 18 rounding allowances). The H100 mirror (`h100_mma_single_numerical_conformance`, 19 allowances) has no policy binding it. | [MmaSingleNumerics.v](../src/spec/target/MmaSingleNumerics.v), [a100_v0/MmaSingleNumerics.v](../src/spec/profiles/a100_v0/MmaSingleNumerics.v) | Conditional specification envelope with native probe (`test/native/check_a100_mma_single_envelope.py`; no recorded sweep in `docs/validation/`). | Axiom-closed in `test/check_statement_assumptions.v`; not listed in `ci/hardware_hypothesis_policy.json` |
| `h100_tanh_fp32_permitted`, `h100_scalar_epilogue_unary_conformance` | Non-FTZ `tanh.approx.f32` (`h100_tanh_fp32_permitted`) maps NaN to NaN, ±∞ to ±1.0, signed zeros and subnormals to themselves, and finite normals to finite results within relative error 2^-11 (1/2048) of exact real `tanh` (`Stdlib.Reals.Reals`, using the four standard Reals/Flocq axioms). `h100_scalar_epilogue_unary_conformance` combines this documented unary envelope (for `HopperFP32Tanh` or `HopperFP32Rsqrt`) with NaN-class agreement between the model `hw` and the device. | [h100_v0/Tanh.v](../src/spec/profiles/h100_v0/Tanh.v), [h100_v0/ScalarEpilogueArithmetic.v](../src/spec/profiles/h100_v0/ScalarEpilogueArithmetic.v) | **Validated on GH200:** survey covered every subnormal, both signed zeros, both infinities, 12 quiet/signaling NaNs, and 4,161,536 normal words across every binade with 0 violations (largest normal relative error 9.9124 × 10^-6 < 2^-11; [record](validation/h100_device_premises/scalar-epilogue-gh200-2026-11-26/README.md)). | Yes: `ci/hardware_axioms.py`, profiles `h100-tanh-fp32/v1`, `h100-rsqrt-fp32-positive-normal/v1` |
| `h100_rsqrt_fp32_positive_normal_conformance` | Non-FTZ `rsqrt.approx.f32` on positive normal binary32 inputs (`0x00800000 <= x < 0x7f800000`) returns a positive normal binary32 output within relative error `8990688 / 2^46` (rounded up from 2^-22.9), stated in exact integer units via `(1 - e)^2 <= x * y^2 <= (1 + e)^2`. Inputs outside the positive normal range are not covered. | [h100_v0/Rsqrt.v](../src/spec/profiles/h100_v0/Rsqrt.v) | **Validated on GH200:** exhaustive sweep of all 2,130,706,432 positive normal binary32 inputs with 0 violations (largest relative error 1.2467 × 10^-7; [record](validation/h100_device_premises/scalar-epilogue-gh200-2026-11-26/README.md)). | Yes: `ci/hardware_axioms.py`, profile `h100-rsqrt-fp32-positive-normal/v1` |
| `h100_div_fp32_swish_conformance` | Non-FTZ `div.approx.f32` on finite binary32 numerators with `|a| < 2^127` and positive denominators in `[1, 2^126]` returns a finite value at most 2 representable FP32 steps from the nearest-even FP32 quotient (identifying signed zeros in the ordered word lattice). Does not claim 2 ulps from the exact real quotient (counterexamples exist on GH200, proved as `h100_div_fp32_vista_exact_real_counterexample`). | [h100_v0/Division.v](../src/spec/profiles/h100_v0/Division.v) | **Validated on GH200:** 18,390,116 input pairs checked with 0 violations ([TARGET_PROFILES.md](TARGET_PROFILES.md#device-premises)). | Yes: `ci/hardware_axioms.py`, profile `h100-div-fp32-swish/v1` |
| `h100_tma_tfloat32_rne_conformance`, `h100_tma_tfloat32_rne_deep_conformance` | For an in-bounds packed rank-3 `[32, K/32, rows]` map (`K/32 <= 512`, or `K/32 = 1024` for `_deep_conformance`) with `SWIZZLE_128B`, unit element strides, non-FTZ TFloat32 selector, `[32, 1, 128]` box, and valid unicast/multicast receiver mask, every qualifying signed-zero or finite-normal FP32 word that rounds finitely (`tma_rne_inputb`) lands as its exact 10-fraction-bit nearest-even encoding (`tf32_rne_word`). | [TmaTfloat32Rne.v](../src/spec/target/TmaTfloat32Rne.v) | **Validated on GH200:** unicast and multicast probes checked input/weight fixtures and tie/sign edge cases; `_deep_conformance` checked 147,456 words across 18 unicast and multicast cases (including chunks 511, 512, 1023) with 0 mismatches ([record](validation/h100_device_premises/tfloat32-rne-deep/README.md)). | Yes: `ci/hardware_axioms.py`, profiles `h100-tma-tfloat32-rne/v1`, `h100-tma-tfloat32-rne-deep/v1` |
| `tma_im2col_conformance`, `tma_im2col5_conformance` (H100 instances `h100_tma_im2col_conformance`, `h100_tma_im2col5_conformance`) | Rank-4 NHWC (`tma_im2col_conformance`) and rank-5 NDHWC (`tma_im2col5_conformance`) unit-stride FP32 TMA im2col loads (`SWIZZLE_128B`, 32 channels/pixel, at most 256 pixels, corners in `[-16, 15]`, offsets in `[0, 15]`, 32-aligned channel start, 1024-byte aligned destination) signal exactly `128 * pixels` transaction bytes on the mbarrier (`i2_completes` / `i5_completes`) and place element `(i, c)` at `wg_xor_swizzle 3 (dst + 128 i + 4 c)` with `+0` out-of-bounds fill (`i2_places` / `i5_places`). (Proposed strided rank-4 form: `h100_tma_im2col_strided_conformance` in [TmaIm2colStrided.v](../src/spec/target/TmaIm2colStrided.v), unused by Rocq theorems yet.) | [TmaIm2col.v](../src/spec/target/TmaIm2col.v), [TmaIm2col5.v](../src/spec/target/TmaIm2col5.v) | **Validated on GH200:** 57,671,680 production words (11 rank-4, 5 rank-5 maps) and 474,472,448 random words (761 rank-4, 739 rank-5 maps) with 0 wrong words, 0 incomplete loads, and 0 completions when expecting 16 extra bytes; expecting 16 fewer bytes trapped as a negative control ([record](validation/tma_im2col/README.md)). | Yes: `ci/hardware_axioms.py`, profiles `h100-tma-im2col/v1`, `h100-tma-im2col5/v1` |
| `h100_tma_multicast_conformance`, `h100_tma_bulk_store_conformance`, `h100_tma_prefetch_conformance` | Scoped Hopper TMA transport premises: 2-CTA multicast rank-3 packed FP32 loads (`SWIZZLE_128B`, completion, placement, framing, and cross-CTA ring release); rank-3 bulk tensor store epochs (reads before reuse, completion at exit, extent clipping); and L2 tensor prefetch as a pure cache hint for the pre-split TN B map (`[32, 160]`, `SWIZZLE_128B`). | [TmaMulticast.v](../src/spec/target/TmaMulticast.v), [TmaBulkStore.v](../src/spec/target/TmaBulkStore.v), [TmaPrefetch.v](../src/spec/target/TmaPrefetch.v) | **Validated on GH200:** multicast probe passed (10 records, 0 failures; local-only race control also gave 0 mismatches); bulk-store litmus passed (16 protocol runs + 8 legacy conv records, 0 failures; negative controls did not fail); prefetch passed 4 stress rounds with 0 mismatches ([record](validation/h100_device_premises/README.md), [TARGET_PROFILES.md](TARGET_PROFILES.md#device-premises)). | Yes: `ci/hardware_axioms.py`, profiles `h100-tma-multicast/v1`, `h100-tma-bulk-store/v1`, `h100-tma-prefetch/v1` |
| `grid_barrier_conformance`, `grid_barrier_term_conformance` (instances `a100_grid_barrier_conformance`, `h100_grid_barrier_conformance`) | Cooperative launch with a **1D grid** (`dim_y = dim_z = 1`, `1 <= n < 2^31`) and **1D block** (so `%tid.x == 0` selects one leader per block in `grid_barrier_term`) whose grid barriers are the fixed sense-reversal sequence on a launch-private, 128-byte-aligned, zeroed 32-bit counter (`grid_barrier_launch_ok`), where all threads execute the same barrier occurrences, finishes only with the global memory of a finished run of `GridRelease.execute_grid`. **Safety-only:** co-residency (P2) is excluded from all statements and remains a runtime contract (`runtime/launch/cooperative.py`); a non-co-resident launch can hang rather than produce invalid global memory. `grid_barrier_term_conformance` specializes this to `grid_barrier_term` (paired with `bar_sync_counts_block` for inline `bar.sync 0`). | [GridBarrier.v](../src/spec/target/GridBarrier.v), [GridBarrierTerm.v](../src/spec/target/GridBarrierTerm.v) | **Validated on A100 and GH200:** A100 ran 780,000 rounds at 1 to 432 blocks with 0 mismatches (`bar.sync`-only control mismatched at >= 2 blocks; relaxed-atomics diagnostic showed no mismatch, so release/acquire detection is unshown; [record](validation/grid_barrier/README.md)); GH200 ran 2,160,000 rounds with 0 mismatches ([TARGET_PROFILES.md](TARGET_PROFILES.md#device-premises)). | Yes: `ci/hardware_axioms.py`, profiles `a100-grid-barrier/v1`, `h100-grid-barrier/v1` (plus `grid_barrier_term_conformance`, `bar_sync_counts_block`) |
| `ptx_shfl_sync_bfly`, `ptx_shfl_sync_bfly_partial` (instances `a100_ptx_shfl_sync_bfly`, `h100_ptx_shfl_sync_bfly`, `a100_ptx_shfl_sync_bfly_partial`, `h100_ptx_shfl_sync_bfly_partial`) | Full-warp (`ptx_shfl_sync_bfly`): in a 1D block of whole warps, when all 32 lanes execute `shfl.sync.bfly.b32` with clamp 31, member mask `0xffffffff`, and `delta` in `{16, 8, 4, 2, 1}`, the instruction completes and lane `l` receives lane `l xor delta`'s word. Partial-warp (`ptx_shfl_sync_bfly_partial`): in a 1D block of exactly `2^k` threads (`1 <= k <= 4`), with clamp 31, mask `2^(2^k) - 1`, and `delta` in `{1, ..., 2^(k-1)}`, lane `l` receives lane `l xor delta`'s word. Neither claims memory ordering or other modes/clamps. | [PtxShflSync.v](../src/spec/target/PtxShflSync.v) | **Validated on A100 and GH200:** all 40 `SAFE_FULL` and 50 `SAFE_PARTIAL` cases passed (`85/85` checked cases, 0 failures) in both driver JIT and `ptxas` 12.3.107 cubins, with `4/4` out-of-block-delta hazard controls detecting mismatches ([record](validation/ptx_shfl_sync/README.md)). | Yes: `ci/hardware_axioms.py`, profiles `a100-ptx-shfl-sync-bfly/v1`, `h100-ptx-shfl-sync-bfly/v1`, `a100-ptx-shfl-sync-bfly-partial/v1`, `h100-ptx-shfl-sync-bfly-partial/v1` |
| `h100_ptx_bar_sync_warp_granular`, `a100_ptx_bar_sync_warp_granular`, the H100 and A100 instances of `ptx_bar_sync_warp_granular` (P1) | **`bar.sync` is warp-granular.** A generation of `bar.sync id, count` (`id < 16`, `count` a positive multiple of 32; warp `w` is `%tid.x` 32w..32w+31) that the device released had exactly `count` distinct arrived threads in whole warps, whatever their roles, and it orders every participant's earlier shared-memory accesses before every participant's later ones. When the threads waiting at `id` are exactly `count` distinct threads in whole warps, the device releases them. The premise says nothing about threads that never arrived. Under it the epoch machine's `ActBarSync` rule is sound: if the machine accepts `ActBarSync b ps n` and the threads of `ps` are the ones waiting at `b`, they are released and ordered, and `b` stays bound to `ps` and `n` (`ptx_bar_sync_step_sound`). | [PtxBarSync.v](../src/spec/target/PtxBarSync.v) | **Validated by litmus on A100 and GH200** (ordering, release count, and a control that skips a barrier) ([record](validation/async_ptx_premises/README.md)). | Yes: `ci/hardware_axioms.py`, profiles `h100-ptx-bar-sync-warp-granular/v1`, `a100-ptx-bar-sync-warp-granular/v1` |
| `h100_ptx_gpu_barrier_is_bar0`, `a100_ptx_gpu_barrier_is_bar0`, the instances of `ptx_gpu_barrier_is_bar0` (P2) | `gpu.barrier` in a one-dimensional block of `bdim` threads (a multiple of 32, at most 1024) executes as `bar.sync 0` with count `bdim`. With P1, the machine's full-CTA barrier-0 step is sound (`ptx_gpu_barrier_step_sound`; with P5, `async_gpu_barrier_sound`). | [PtxGpuBarrier.v](../src/spec/target/PtxGpuBarrier.v) | **Validated on A100 and GH200** (`bar.sync 0` litmus; PTX and SASS lowering checked on four builds) ([record](validation/async_ptx_premises/README.md)). | Yes: `ci/hardware_axioms.py`, profiles `h100-ptx-gpu-barrier-bar0/v1`, `a100-ptx-gpu-barrier-bar0/v1` |
| `h100_ptx_smem_slot_args`, `a100_ptx_smem_slot_args`, the instances of `ptx_smem_slot_args` (P3a, slot bytes) | The unchecked kernel arguments `%kc_smem_base`, `%kc_slot_bytes`, and `%kc_mbar_base` describe the machine's layout in the CTA's shared memory. Slot `s` is at `%kc_smem_base + s * %kc_slot_bytes`, and its modelled size is at most `%kc_slot_bytes`. The 8-byte mbarriers are at `%kc_mbar_base + 8 m`, outside the slot area. So distinct slots, and slots and mbarriers, are disjoint (`ptx_smem_slots_disjoint`, `ptx_smem_slot_mbar_disjoint`). This premise is on the launch glue. | [PtxSmemSlots.v](../src/spec/target/PtxSmemSlots.v) | **Launch precondition:** unchecked until the launch glue validates these arguments. | Yes: `ci/hardware_axioms.py`, profiles `h100-ptx-smem-slot-args/v1`, `a100-ptx-smem-slot-args/v1` |
| `h100_ptx_wgmma_desc_agreement`, the H100 instance of `ptx_wgmma_desc_agreement` (P3b, descriptor/pointer agreement) | For every slot `s`, `wgmma.mma_async` starts reading the tile of the printed descriptor `%kc_desc_base + s * %kc_desc_stride` at the slot pointer `%kc_smem_base + s * %kc_slot_bytes`. With P3a, that address is inside slot `s` and no other (`ptx_wgmma_desc_reads_slot`). The premise covers only the start address, not LBO, SBO, swizzle, or extent. | [PtxWgmmaDescriptor.v](../src/spec/target/PtxWgmmaDescriptor.v) | **Validated by litmus on GH200** (start address only: 368 launches, 0 wrong; both shifted-descriptor controls detected 336 of 336 times), with test-built descriptors ([record](validation/async_ptx_premises/README.md)). | Yes: `ci/hardware_axioms.py`, profile `h100-ptx-wgmma-desc-agreement/v1` |
| `h100_ptx_tma_box_bytes`, the H100 instance of `ptx_tma_box_bytes` (P4, box bytes) | A tile-mode TMA load whose box (rank 1 to 5, extents in [1, 256], elements of 1, 2, 4, or 8 bytes) has `kcert.box_bytes = b`, equal to the element size times the extents, completes exactly `b` transaction bytes in total on its mbarrier, in however many steps. This is the completion half of `tma_im2col_conformance` for tile boxes (`tma_im2col_box_bytes`). With the validator's expect-tx check, the mbarrier's transaction count is met exactly when every load has completed (`ptx_tma_expect_tx_completes`, `async_tma_expect_tx_completes`). Nothing yet ties these box sizes to the tensor maps a kernel is launched with: staged skeleton sizes are placeholders until derived by the printer. | [PtxTmaBoxBytes.v](../src/spec/target/PtxTmaBoxBytes.v), [AsyncHardwarePremises.v](../src/analyses/staged/AsyncHardwarePremises.v) | **Validated by litmus on GH200** (600 random boxes of rank 1 to 5, out-of-bounds boxes included, with controls of 16 bytes more and fewer) ([record](validation/async_ptx_premises/README.md)). | Yes: `ci/hardware_axioms.py`, profile `h100-ptx-tma-box-bytes/v1` |
| `h100_ptx_launch_shape`, `a100_ptx_launch_shape`, the instances of `ptx_launch_shape` (P5, launch shape) | The block is one-dimensional. `blockDim.x` is the role layout total, at most 1024: wgmma 3 x 128 = 384, cp.async 2 x 64 = 128. The threads read the distinct `%tid.x` values `0 .. blockDim.x - 1`. So the role ranges partition the threads as the layout says (`ptx_launch_role_partition`, `wgmma_launch_block_x`, `cp_async_launch_block_x`). This premise is on the launch glue. | [PtxLaunchShape.v](../src/spec/target/PtxLaunchShape.v) | **Thread IDs validated by litmus on A100 and GH200** (blocks of 32 to 1024 threads); the launch block-size match remains an unchecked launch precondition ([record](validation/async_ptx_premises/README.md)). | Yes: `ci/hardware_axioms.py`, profiles `h100-ptx-launch-shape/v1`, `a100-ptx-launch-shape/v1` |
| `h100_ptx_block_uniform_branch`, `a100_ptx_block_uniform_branch`, the instances of `ptx_block_uniform_branch` (P6) | Every condition in the declared uniform list `uc` has the same value in every thread of the block at each evaluation. The protocol semantics' single-arm branch rule relies on this (`ptx_block_uniform_branch_incl`, `async_branch_conds_uniform`). This premise is on the program and its inputs. | [PtxUniformBranch.v](../src/spec/target/PtxUniformBranch.v) | **Program precondition:** unchecked until a static uniformity check is added. | Yes: `ci/hardware_axioms.py`, profiles `h100-ptx-block-uniform-branch/v1`, `a100-ptx-block-uniform-branch/v1` |
| `h100_ptx_vote_sync_all`, `a100_ptx_vote_sync_all`, the instances of `ptx_vote_sync_all` (P7, the warp vote) | When all 32 lanes of a warp execute `vote.sync all` with the full mask, each lane gets the conjunction of the 32 predicates. The result is uniform over the warp only. A decision for more than one warp goes through flag words and a barrier (`vote_decision_spec`). | [PtxVoteSync.v](../src/spec/target/PtxVoteSync.v), [AsyncVoteFlag.v](../src/analyses/staged/AsyncVoteFlag.v) | **Validated by litmus on A100 and GH200** ([record](validation/vote_flag/README.md)). | Yes: `ci/hardware_axioms.py`, profiles `h100-ptx-vote-sync-all/v1`, `a100-ptx-vote-sync-all/v1` |
| `h100_ptx_epoch_bridge`, `a100_ptx_epoch_bridge`, the instances of `ptx_epoch_bridge` (the epoch bridge) | **What the epoch machine's acceptance says about values.** Take a launch whose roles run given action lists. If the monitor accepts every schedule of the lists (`bridge_safe`), and each role's list is settled between its own threads (`thread_settled`) or the launch has a run in which every action knows the mbarrier phases and accesses it relies on (`thread_phased`, [PtxMbarPhases.v](../src/spec/target/PtxMbarPhases.v); proved sound over single threads by `phase_sound_holds`, GH200 litmus in [mbar_phases](validation/mbar_phases/README.md)), then every shared-memory word read in an execution of it is the word the ownership state assigns: the word a generic store left, a retired `cp.async` group copied, or a completed TMA box delivered. There is one clause per source (store, `cp.async`, TMA) and reader (generic load, `wgmma`, bulk store); the A100 instance has the two clauses with a generic load of stored and `cp.async` words. **WAR proxy-fence clause:** the `(TMA, generic load)` clause covers a TMA refill of a slot read generically only when the reader's `fence.proxy.async` came after its reads and before the release, and that fence is known to the issuing thread. The monitor refuses `ActMbarTmaIssue` while a generic read of the slot is unfenced (`es_unfenced`, `slot_reads_fenced`) or a generic store to it is unfenced (`slot_store_fenced`), and `thread_phased` requires the fence after the read (`kn_rf`, `knows_read_fences`). **`ldmatrix.x4` clause:** a generic load (`ActGenericRead`) includes `ldmatrix.sync.aligned.m8n8.x4.shared.b16` and its `.trans` form, with every word any lane received; the `(store, generic load)` and `(cp.async, generic load)` clauses cover it on both instances (`(TMA, ldmatrix)` is untested), without stating which lane receives which fragment word. The validator accepts only `num = 4` (`async_cfg_consistent_ldmatrix_x4`) and refuses `ldmatrix` inside an elected conditional (`elected_ldmatrix_refused`). P1 to P6 say nothing about the value of a read. **Known gaps:** P3b fixes only a `wgmma` operand's start address, not LBO, SBO, swizzle or extent, so which offsets a `wgmma` fetches is not stated; `ActBarSync` is an atomic arrival, with no partially-arrived state; a wait or proxy fence done by one elected thread is read as covering only that thread, which nothing checks; the monitor lets the role that initialised an mbarrier use it without the init fence. Registers, global memory and termination are not covered. | [PtxEpochBridge.v](../src/spec/target/PtxEpochBridge.v), [AsyncEpochBridge.v](../src/analyses/staged/AsyncEpochBridge.v) | **Validated on A100 and GH200.** Satisfiable (`ptx_epoch_bridge_satisfiable`, a flat-memory device) and refutable (`ineffective_fence_refutes`, `early_cp_async_read_refutes`, `unordered_barrier_refutes`, `early_tma_read_refutes`, `missed_bulk_store_refutes`). A100 litmus: 11 monitor rejections and 2 hazards inside a role all gave wrong words, and every control gave none. GH200 litmus: all 34 controls were clean; the hazard was observed in every test except `WG_WRITE`, `WG_TMA`, `BULK_FENCE` and the two register tests, where `ptxas` repairs the hazard ([record](validation/epoch_bridge/README.md)). WAR proxy-fence litmus (GH200, 3 processes each, [record](validation/war_proxy_fence/README.md)): `onecta_lds` with reads in flight at release gave ~82.8M wrong warp-stages vs 0 for fenced/dependent forms; unfenced store before release left ~203M POISON words vs 0 fenced; cluster litmus v3 fenced forms gave 0 vs ~25.6M unfenced ([ProxyFenceExamples.v](../src/analyses/staged/ProxyFenceExamples.v)). `ldmatrix.x4` litmus ([record](validation/ldmatrix_bridge/README.md)): on A100 and GH200, 6 tests each with and without `.trans`; every control gave 0 wrong words (of 110,592,000 and 135,168,000 thread-rounds), and every hazard (missing `cp.async.wait_group` or `bar.sync`, ring overrun, two intra-role hazards) gave wrong words. | Yes: `ci/hardware_axioms.py`, profiles `h100-ptx-epoch-bridge/v1`, `a100-ptx-epoch-bridge/v1` |
| `ptx_cluster_launch_shape` (H0, cluster launch shape) | **Launch precondition** (like P3a and P5; unchecked until the launch glue validates it). The machine runs a 2-CTA cluster as one epoch state with doubled ids: roles, slots, mbarriers and `bar.sync` ids `[0, n)` are CTA 0 and `[n, 2n)` CTA 1 ([PtxClusterWf.v](../src/spec/target/PtxClusterWf.v)). A launch of a kernel that requires 2-CTA clusters, if it runs, runs clusters of 2 CTAs ranked 0 and 1, each with the block of the one-CTA role layout. It ties a launched cluster to the doubled lists, which P5 and P6 do not. | [PtxClusterPremises.v](../src/spec/target/PtxClusterPremises.v) | GH200 litmus v3, 3 processes ([record](validation/war_proxy_fence/README.md)): clean form gave 0 errors; cluster size 1 on a kernel compiled with `__cluster_dims__(2,1,1)` was refused (`CUDA_ERROR_INVALID_CLUSTER_SIZE`); a kernel without compiled dims trapped with no cluster and aborted its waits with clusters of 4. Satisfiable (`ptx_cluster_launch_shape_satisfiable`), refutable (`ptx_cluster_launch_shape_refutes`, clusters of 4). | Yes: `ci/hardware_axioms.py` lists it with `_satisfiable` and `_refutes`; no profile instance, and no kernel theorem states it |
| `ptx_cluster_remote_arrive` (H1, remote arrive) | `mapa` of a CTA-relative mbarrier address to the peer rank, then `mbarrier.arrive.shared::cluster.b64` by each warp's lead, is one arrival per warp on the peer's mbarrier at the same offset, and on nothing else. Counting and addressing only; ordering is H4 and H5. The machine action is `ActMbarArriveWarps`. | [PtxClusterPremises.v](../src/spec/target/PtxClusterPremises.v) | GH200 litmus v3 (the H5 and `MC_TX` rings use it; clean forms 0) ([record](validation/war_proxy_fence/README.md)). Satisfiable, refutable (`ptx_cluster_remote_arrive_refutes`: arrivals counted on the arriving CTA). | Yes: `ci/hardware_axioms.py` lists it with `_satisfiable` and `_refutes`; no profile instance, and no kernel theorem states it |
| `ptx_tma_multicast_tx` (H2, multicast bytes) | A multicast tile load signals its bytes on the same-offset mbarrier of every CTA in the mask, and no other. A phase that receives the bytes before its own `expect_tx` does not complete before that `expect_tx`; this lets `cluster_ready` ([PtxClusterSched.v](../src/spec/target/PtxClusterSched.v)) list such a landing after the `expect_tx`. It extends `mc_completes` of `TmaMulticast.v` to the cluster machine's two legs. | [PtxClusterPremises.v](../src/spec/target/PtxClusterPremises.v) | GH200 litmus v3 `MC_TX` ([record](validation/war_proxy_fence/README.md)): clean form 0; the hazard (`expect_tx` of the issuer's own bytes only) gave wrong words or aborted waits. Satisfiable, refutable (`ptx_tma_multicast_tx_refutes`). | Yes: `ci/hardware_axioms.py` lists it with `_satisfiable` and `_refutes`; no profile instance, and no kernel theorem states it |
| `ptx_cluster_barrier` (H3, cluster barrier) | `barrier.cluster.arrive` (`.release`) and `barrier.cluster.wait` (`.acquire`), done by every thread of both CTAs, release only once all have arrived, and order every arrived thread's earlier accesses (`fence.mbarrier_init.release.cluster` included) before every arrived thread's later accesses, in both CTAs. After a CTA passes its last cluster barrier, no access of the peer reaches its shared memory. The machine's `ActClusterSync` is `ActBarSync` over all roles, guarded by `tma_quiet`. | [PtxClusterPremises.v](../src/spec/target/PtxClusterPremises.v) | GH200 litmus v3 `CLUSTER_INIT`, `CLUSTER_EXIT` ([record](validation/war_proxy_fence/README.md)): clean forms 0; both hazards (no barrier after init; no final barrier) trapped or aborted. Satisfiable, refutable (`ptx_cluster_barrier_refutes`, `ptx_cluster_barrier_exit_refutes`). | Yes: `ci/hardware_axioms.py` lists it with `_satisfiable` and `_refutes`; no profile instance, and no kernel theorem states it |
| `ptx_epoch_bridge_cluster` (H4, cluster bridge with `.release.cluster` remote arrives) | **Proposed (unused).** No printer emits `.release.cluster` remote arrives, and no litmus isolates H4 (cluster forms use H5's scopes). `cluster_phased` is proved sound (`cluster_phase_sound_holds`, [ClusterPhaseSound.v](../src/analyses/staged/ClusterPhaseSound.v)), it has a refuting device (`ptx_epoch_bridge_cluster_refutes`, [ClusterPremiseRefutes.v](../src/analyses/staged/ClusterPremiseRefutes.v)), and `cluster_wf` requires positive layout sizes. Restates the epoch bridge over the doubled cluster state for `(TMA, wgmma)`, `(TMA, generic)`, `(store, generic)`, and `(store, wgmma)` (no `cp.async` or bulk-store clause). | [PtxClusterPremises.v](../src/spec/target/PtxClusterPremises.v) | No litmus targets `.release.cluster` alone; cluster forms use H5's scopes. Satisfiable (`ptx_epoch_bridge_cluster_satisfiable`), refutable (`ptx_epoch_bridge_cluster_refutes`). | Audited by `ci/hardware_axioms.py` (no profile; no theorem states it) |
| `ptx_remote_release_cta` (H5, `.release.cta` remote arrive) | **Validated on GH200.** Same structure as H4 for emitted kernels whose remote arrives are `.release.cta` and whose producer waits are `.acquire.cluster`, for the TMA clauses only (write-after-read across CTAs). Relies on `ro_release` (part of `cluster_wf`): the remote edge carries only reads, each completed by `wgmma.wait_group` or, for a generic read, by the role's proxy fence. Says nothing about cross-CTA write visibility. | [PtxClusterPremises.v](../src/spec/target/PtxClusterPremises.v) | GH200 litmus v3, 3 processes ([record](validation/war_proxy_fence/README.md)): clean forms 0 in both arms; hazards observed per process: early arrive ~150M, unfenced LDS ~25.6M, no warp sync ~340M. Satisfiable (`ptx_remote_release_cta_satisfiable`), refutable (`ptx_remote_release_cta_refutes`). | Yes: `ci/hardware_axioms.py` lists it with `_satisfiable` and `_refutes`; no profile instance, and no kernel theorem states it |
| `a100_nvlink_sync_conformance` (`ClauseGenericSys`), `h100_nvlink_sync_conformance` (`ClauseGenericSys /\ ClauseTmaAsyncSys`), the instances of `nvlink_sys_conformance_clause` (`P_M1`) | Multi-GPU NVLink `.sys` sync-point conformance: whenever a launch satisfies `multigpu_signal_contract L` and a protocol satisfies semantic `protocol_semantic_ok P` (discharged by `mgpu_protocol_ok_implies_semantic_ok`), any completed device observation agrees on every symmetric payload slot with a completed coarse sync-point trace of `P`. `ClauseGenericSys` (`a100_nvlink_sync_conformance`, `protocol_no_async P`) covers generic-proxy `st.release.sys.global` / `ld.acquire.sys.global` + mid-kernel intra-GPU settlement (`SettleCta` / `SettleGrid`); `h100_nvlink_sync_conformance` adds `ClauseTmaAsyncSys` for per-CTA Hopper TMA GMEM store completion (`cp.async.bulk.commit_group` + `cp.async.bulk.wait_group 0` + `fence.proxy.async`) before settlement and `.sys` release. | [PtxMultiGpuPremises.v](../src/spec/target/PtxMultiGpuPremises.v), [CollectiveSyncModel.v](../src/spec/machine/CollectiveSyncModel.v) | **Validated on 2× A100 NV12 & GH200 (`sm_90a`).** A100 NV12 ([phase5_multigpu](validation/phase5_multigpu/README.md)): all 5 positive controls passed with 0 errors (`mp_sys_cross_gpu_u32` across 393,216 trials, 16-launch Two-Shot AllReduce, 64-tile pipelined `GEMM+RS` with `MEMBAR.ALL.GPU = 0`, cross-GPU `atom.add.sys.f32`), and all 3 negative controls triggered live hardware failures (`.gpu` scope: 1,907 stale reads on Push/Split-Push; unsettled CTA release: 158,973 stale reads; missing exit bracket: 524,288/524,288 poisoned reads). GH200 ([phase5_gh200](validation/phase5_gh200/README.md), [phase6_vista_ibgda](validation/phase6_vista_ibgda/README.md)): 32,768 positive TMA trials and 4,096 Grace-Hopper NVLink-C2C GPU→CPU rounds gave 0 stale reads; live `sm_90a` 2D TMA + BF16/TF32 WGMMA + `ClauseTmaAsyncSys` achieved `501.72` / `274.89` TFLOPS (`0.0` max error) and Rocq-emitted `sm_90a` cubins loaded live on `NVIDIA GH200 120GB`; **honest negative-control finding:** all 5 TMA negative controls observed 0 stale reads on this single-GPU GH200 stepping (despite SASS confirming `DEPBAR.LE` and `FENCE.VIEW.ASYNC.*` removal) because `st.release.sys` lowers through `MEMBAR.ALL.SYS`, which conservatively drains SM TMA traffic on the single-GPU L2 path—`ClauseTmaAsyncSys` retains `CAsyncDrain` as a mandatory PTX ISA obligation. Satisfiable (`nvlink_sys_conformance_satisfiable`), rejected-free (`nvlink_sys_conformance_rejected_free`), and refutable (`a100_nvlink_sync_conformance_refutes`, `h100_tma_clause_orthogonal_refutes`) in [MultiGpuPremiseAudit.v](../src/analyses/collective/MultiGpuPremiseAudit.v). | Yes: `ci/hardware_axioms.py`, profiles `a100-nvlink-sync/v1`, `h100-nvlink-sync/v1` |
| `multigpu_signal_contract` (`P_M2`, safety-only excluding co-residency) | Multi-GPU runtime launch & cross-launch signal-buffer lifetime contract: 128-byte signal alignment, strict signal/payload disjointness on every rank, symmetric payload extents, `CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED`, and either monotonic `launch_gen` epoch shifting (backed by premise-free `launch_gen_epoch_separation`) or all-rank host-synchronized zero-init. **Safety-only:** multi-GPU co-residency is excluded from Rocq safety theorems and enforced at launch time by per-device `cuLaunchCooperativeKernel` / `CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE` + occupancy checks + `LaunchWatchdog` (`runtime/launch/multigpu.py`, `multigpu_torch.py`, `multigpu_ipc.py`, `multigpu_graphs.py`). | [PtxMultiGpuPremises.v](../src/spec/target/PtxMultiGpuPremises.v) | **Validated on 2× A100 NV12:** 16-launch back-to-back zero-host-sync runs in [phase5_multigpu](validation/phase5_multigpu/README.md), single-process `MultiGpuTorchContext`, 2-process CUDA IPC `MultiGpuIpcProcessContext`, and CUDA Graphs + `torch.ops.kcert_mgpu.*` (`test/runtime/test_multigpu_launch.py`, `test_multigpu_build_and_torch.py`, `test_multigpu_ipc.py`, `test_multigpu_graphs.py`). | Yes: `ci/hardware_axioms.py`, profiles `a100-nvlink-sync/v1`, `h100-nvlink-sync/v1` |
| `multimem_nvls_conformance` (`P_M3`) | **Isolated deferred Layer 0 premise** (never imported by non-NVLS kernels). Models Hopper/Blackwell NVSwitch SHARP `multimem.ld_reduce` / `multimem.st` over `W` ranks with explicit format tag (`MmF32 \| MmBF16 \| MmF16 \| MmS32`), `f16` `65504` no-overflow guard (`mm_f16_no_overflow_guard`), FTZ/underflow term (`mm_ftz_bound`), and `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 1` gate (`multimem_nvls_contract_ok`). | [PtxMultimemPremise.v](../src/spec/target/PtxMultimemPremise.v) | **Deferred (no live NVSwitch SHARP silicon yet):** single-GPU GH200 node reported `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 0` ([phase5_gh200](validation/phase5_gh200/README.md)), motivating the multicast capability gate. | Yes: `ci/hardware_axioms.py`, profile `h100-multimem-nvls/v1` |
| `ibgda_rdma_proxy_conformance` (`P_M4`) | **Isolated Layer 0 multi-node RDMA/IBGDA premise** (never imported by intra-node NVLink kernels). Models multi-node GPUDirect Async / InfiniBand RDMA `ProxyRdma` ordering (`IbgdaPutNbi` + `IbgdaQuiet` + `IbgdaSignal` + `.sys` acquire), proving `rdma_proxy_distinct` (`ProxyRdma <> ProxyGeneric`), `ibgda_quiet_orders_put_before_signal`, and negative separation `ibgda_missing_quiet_leaves_put_uncommitted`. | [PtxMultimemPremise.v](../src/spec/target/PtxMultimemPremise.v) | **Validated live on 2× and 4× TACC Vista GH200 NDR 400Gb/s InfiniBand** ([phase6_vista_ibgda](validation/phase6_vista_ibgda/README.md)): positive `putmem_nbi` → `nvshmem_quiet()` → `signal_op` → `ld.acquire.sys` achieved `0` stale rounds across `4,096` rounds (16 KB, 64 KB) and `1,024` rounds (2 MB) under both `IBGDA=1` and `IBRC`. On the cross-CTA/multi-QP 2 MB negative control under `IBGDA=1`, omitting `nvshmem_quiet()` triggered **`1,024 / 1,024` (100%) stale rounds (`20.96M` stale words) even with `__threadfence_system()` (`MEMBAR.ALL.SYS`)**, directly validating `ProxyRdma <> ProxyGeneric` (while same-CTA single-QP omission showed `0/4,096` due to single-QP FIFO). Also uncovered a real upstream bug in NVSHMEM 2.11.0 `nvshmem_signal_wait_until()` (omits `ld.acquire.sys`, causing `1,020/1,024` stale rounds under `IBRC`; `0` stale with KCert's `ld.acquire.sys`). | Yes: `ci/hardware_axioms.py`, profile `gh200-ibgda-rdma/v1` |

The TF32 envelope does not assume an accumulation order, an internal width, or a rounding mode inside one instruction.
No proof shows that the two TF32 hypotheses are jointly satisfiable.
The printers select instruction families by capabilities that the target declares ([Capabilities.v](../src/spec/target/Capabilities.v)), for example `dp4a` or TF32 `mma.sync` m16n8k8, and size their workgroup staging by the target's static workgroup limit.
A capability is a selection gate, not evidence that a device implements the instruction.
The A100 visibility instance and the physical progress contract are also premises.
The visibility instance states that it is "not a proof that physical devices implement them".

## The machine models

The general target model has byte memory, interleaved threads, uniform full-block barriers, and data-race-free visibility.
It does not model atomics, interblock synchronization, or alternate virtual mappings ([minimum model](MINIMUM_A100_MODEL.md)).

The fast contraction paths use separate tile-level machines in `spec/machine/`:

- TF32 MMA, convolution, unguarded, packed, and phase-convolution machines
- the Hopper TF32 `wgmma` convolution machine, its guard-free form and its guard-free form of volumetric outputs
  (`WgmmaConvContraction.v`, `WgmmaConvUnguarded.v`, `WgmmaConvVolume.v`)
- the split-TF32 GEMM machine
- the ordered tiled GEMM, convolution, and phase-convolution machines
- the balanced last-wave ordered tiled GEMM machine (`OrderedTileGemmBalanced.v`): the ordered tiled GEMM machine on two row regions with two tiles, printed by `emit/OrderedTileGemmBalancedPrinter.v`. **Trusted printer details:** the kernel's dispatch of a block to the first or the second region by a test on its block index; the second region's absolute row origin (`R1 + (block - G1)/tiles_n*BM2`) against the machine's region-relative rows over an A view shifted by `R1*P`; the second tile's text naming the first tile's shared buffers (their element types are rewritten by a printer substitution, the buffers being no smaller than the second tile needs). Proved (`analyses/ordered_gemm/OrderedTileBalancedRuns.v`): the machine publishes each active output once with the source's word. <!-- trusted-text -->
- the Winograd convolution machine
- the Hopper TF32 `wgmma` machine, printed for `sm_90a` by `emit/WgmmaTf32GemmPrinter.v` (validated on live Hopper hardware; test evidence, not a proof)

Each machine has one action per tile or thread publication.
The TF32 machines model the PTX fragment layout.
They do not model shared memory, barriers, staging, asynchronous copies, or the warp vote. <!-- trusted-text -->

- **The staged evict-first store of the single-pass TF32 GEMM (explicit variant).**
  `contraction.tf32_mma_gemm [grid] ["staged-cs"]` (schedule `TmStagedCs`, A100 only, the plain pass only: the epilogue pass refuses it) keeps the machine, the tile and the K loop of the default schedule. Only the stores of a tile change, and only when all four of these hold: the wide 4-warp 128 × 128 tile; no mask; `N mod 4 = 0` and at least 16384 stage words, both checked by the printer; and, at run time, a fully owned tile (`row0 = rowb`, `col0 = colb`, `row0 + 128 <= rows`) with a C base aligned to 16 bytes. Such a tile stores as follows:
  - a barrier;
  - every thread writes its accumulator pairs into a 128 × 128 word image in the stage buffer: row `r` at word `128 r`, with 16-byte chunk `c` moved to `c xor 2 (r mod 4)`;
  - a second barrier;
  - each thread copies 32 rows of four words from the image to C with inline PTX `st.global.cs.v4.b32 [addr], {w0, w1, w2, w3};`.
  Every other tile, and every other schedule, prints the default stores byte for byte. Trusted printer details: <!-- trusted-text -->
  - **The staging is a permutation.** The image's addresses are a bijection onto `[0, 16384)`. The copies read each word exactly once, at the C index `(row0 + r) * N + col0 + c` that the default epilogue writes the same accumulator to.
  - **The barriers order the stores.** The first barrier follows the K loop's final `cp.async.wait_group 0`, so every shared read of the last window is done before the image overwrites the stages. The second barrier makes the image visible before the copies. The barrier that ends the tile keeps the image until every copy has read it.
  - **The cache hint.** `.cs` is the PTX ISA's cache-streaming store operator ("likely accessed once": the line is allocated with evict-first priority, so it does not displace reused data). It is a hint only. The assumption is that `st.global.cs.v4.b32` has value and memory-consistency semantics identical to `st.global.v4.b32`: a weak store of the same 16 bytes to the same address, with the same ordering against the barriers, the kernel's end and later accesses. Nothing is assumed about when the line reaches DRAM. The machine (`spec/machine/Tf32MmaGemm.v`) publishes output words and does not model caches, so it has no notion of the hint. Nothing in the proofs depends on the hint: no theorem, device premise or hypothesis-policy entry mentions it, and the refinement of `staged-cs` is the default schedule's. The inline PTX contains no arithmetic, so the lowering's numerical PTX check is unaffected.
  - **Evidence.** Outputs are bitwise equal to the default schedule's on the native small cases (`tm_small.py --schedule staged-cs`) and on KernelBench L1-007, L1-009, and L1-011.

The `wgmma` machine also models the shared-memory descriptors and addresses that each instruction reads, but not how the images are written, the async proxy, `wgmma.fence`, `commit_group`, `wait_group`, mbarriers or TMA.
By default the `wgmma` GEMM printer stages operands with plain loads and shared-memory stores (no `cp.async`, TMA or mbarrier; TMA staging is the explicit variant below), then `fence.proxy.async.shared::cta`, a barrier and `wgmma.fence`; these, `commit_group`, `wait_group`, the barriers and the block vote are printer details. Its descriptor constants and store addresses are checked on the CPU against the Rocq plan and CuTe (`test/wgmma/check_wgmma_plan_descriptors.py`). On `sm_90a` the pinned `mlir-opt` lowers `nvvm.wgmma.mma_async` through `convert-nvvm-to-llvm`, which rewrites it to inline PTX inside the existing backend boundary. <!-- trusted-text -->
The printer's staging includes these further trusted printer details outside the proofs:

- **The 128-byte swizzle and its alignment.** The plan (`analyses/wgmma/WgmmaGemmPlan.v`) proves the descriptors valid and the store addresses equal to the model's addresses for every shared base that is a multiple of 1024 bytes. That the buffer has such a base rests on the workgroup attribution's `llvm.align = 1024` and its lowering to `.shared .align 1024`. That the hardware's 128-byte swizzle is the model's `Swizzle<3,4,3>` is a PTX ISA transcription cross-checked against CuTe, not device evidence.
- **The ring of two stages.** The 24 KB buffer is reused as two half stages (K positions 0-15 and 16-31 of a chunk). A half is overwritten only after `wgmma.wait_group 1` and a barrier, when the only pending group reads the other half. The model has no notion of time: it requires only that each instruction read an image holding its operands, so the claim that `wait_group 1` and the barriers keep every instruction's image intact is trusted. The CPU check (`check_wgmma_plan_descriptors.py`) shows that the two halves' addresses are disjoint and cover the buffer once, and evaluates the printed staging arithmetic of each emission against the Rocq word indices.
- **Accumulators in flight.** A committed group's accumulator registers stay in flight while the next half is loaded and stored; ordering of the chained accumulators rests on the PTX ISA rule that accumulator accesses across `wgmma.mma_async` of the same shape are ordered, and on `ptxas` not moving those registers (its messages are recorded per build).
- **TMA staging (explicit variant).** `contraction.tf32_wgmma [grid] ["tma"]` (annotation `kcert.wgmma_tma`, gated on `capability_tma_bulk_tensor` and `capability_mbarrier`) replaces the plain loads with `cp.async.bulk.tensor` copies into a staging area of the same 1024-byte aligned buffer (words 6144-9983), completed on one mbarrier (`mbarrier.init`, `arrive.expect_tx` of 15360 bytes, or 13312 with a row-major B, `try_wait.parity`). Every box whose inner dimension is K starts at a 16-byte aligned coordinate, rounded down by `sh = (4 - pad mod 4) mod 4`, and is 20 positions wide; the rounding pass reads element `kl` of the half at inner offset `kl + sh` (proved: `wgt_shift_aligned`, `wgt_shift_coordinate`, `wgt_a_read_element`), matching the Hopper hardware alignment requirement. These FP32 maps transfer words unchanged, so every thread then reads its staged raw words, rounds them with the `tf32-rna/v1` graph and stores them to the unchanged swizzled operand slots, followed by `fence.proxy.async` and the existing `wgmma` group: the machine, its premise and the descriptors are unchanged. The copies, the mbarrier phases, the parity sequence (half `h` waits on parity `h`; a tile completes an even number of phases), the async-proxy ordering of the staging area's reuse and the visibility of the copied words after the wait are **trusted printer details**. Proved (`analyses/wgmma/WgmmaTmaStaging.v`, `source_api_tf32_wgmma_tma_staging`): each thread's staged read is the box word of the element it rounds, a half reads every box element once, the staging area is disjoint from the operand ring and inside the buffer for every shift, the rounding pass stores at the descriptor address the machine reads, the rounded tile-mode value at the printed coordinates (with out-of-bounds elements +0) is the machine's staged operand word, the boxes start 128-byte aligned and the global strides are 16-byte multiples. That TMA's tile mode lands a box row-major in shared memory without swizzle and fills out-of-bounds elements (including negative K coordinates) with +0 is the PTX ISA and CUDA driver documentation, not device evidence. A variant that feeds unrounded staged words to `wgmma` and relies on the hardware's own TF32 conversion would be a new hardware hypothesis; it is not implemented. <!-- trusted-text -->
- **Split-TF32 staging with accumulator promotion (explicit variant).**
  - **The request.** `contraction.tf32_wgmma [grid] ["split"]` (annotation `kcert.wgmma_split`) applies to the split body.
  - **The kernel.** It keeps the 24 KB ring and the descriptor constants. A half stage holds 8 K positions:
    - slot `l < 8` holds the hi word `rna(w)` of position `l`;
    - slot `8 + l` holds the lo word `rna(w - rna(w))`, computed with `arith.subf` and the `tf32-rna/v1` graph.
    - Each K step issues three `wgmma` over slices (A 2h+1, B 2h), (A 2h, B 2h+1) and (A 2h, B 2h).
    - After every 8 chunks and after the last, `wgmma.wait_group 0` ends the group, and `math.fma %one, d, acc` promotes
      every accumulator register into an FP32 register accumulator.
    - The next group starts from the zero accumulator.
  - **What is proved.** The machine is the TF32 machine on an expanded instance, in which hi slots stage the raw word
    and lo slots the FP32 difference, with the promoted fold (`spec/machine/WgmmaSplitTf32Contraction.v`). Its premise is
    the same `wgmma` envelope.
    - The expanded machine is also stated for arbitrary expanded words
      (`spec/machine/WgmmaExpandedTf32Contraction.v`), with the source step three FMAs over the rounded expanded words.
      The split machine is that machine at `(raw word, difference)` (`wsp_*_expanded`, `wsp_run_expanded`,
      `wws_run_expanded`), and the output relation is proved once for any words (`wx_tile_values_related_at`,
      `wx_run_related`, `wxw_run_related`); the split theorems are its instances.
    - The pre-split source form is the explicit variant `["presplit"]`. Its source reads the hi and lo
      planes of the pre-split workspaces and rounds every loaded word (`spec/machine/PresplitTf32Gemm.v`,
      `analyses/ordered_gemm/GemmPresplitTemplate.v`). It is mapped exactly with 384 threads and carries the split
      annotation. Its source run writes `gps_chain` (`gps_source_kernel_bytes`), which is `wx_source_value` at the
      pre-split words (`wps_source_value_chain`).
    - The pre-split kernel (`emit/WgmmaPresplitGemmPrinter.v`) prints it on an H100 target with TMA. Its
      producer copies one rank-3 `SWIZZLE_128B` box of each workspace (both planes) per 32-term chunk straight into the
      operand stages, without rounding. Its machine (`spec/machine/WgmmaPresplitContraction.v`, `wpm_run`) takes the
      native chains only under a strengthened guard `wpm_guardb`: `kact mod 4 = 0` (every box start is 16-byte
      aligned), the TF32 machine guard, and every staged word a TF32 fixed point. The kernel checks the guard at run
      time and votes per consumer warpgroup; otherwise it recomputes the tile by the scalar pre-split chain.
      - **What is proved.** Under the guard, the box placement (with the 128-byte swizzle and zero fill) is a staged
        image of the expanded instance (`wpl_staged`, `analyses/wgmma/WgmmaPresplitPlan.v`). Every published word is
        related to `gps_chain` (`wps_run_related`, from the relation for any expanded words). The source-API theorem
        is `numerics/output/WgmmaPresplitNativeRefinement.v`. The premise is the same `wgmma` envelope.
      - **Trusted.** The printed text and its correspondence to the machine are trusted, as for the other `wgmma` <!-- trusted-text -->
        kernels: the TMA box layout under `SWIZZLE_128B`, the mbarriers, the fixed-point fold and the vote, and, for
        narrow slice-batched TN B maps (KernelBench L2-068), the L2 prefetch of the B box (premise `h100_tma_prefetch_conformance`). The
        runtime encodes the rank-3 maps (`runtime/launch/tensor_map.py`).
    - **The guard-free single-pass TF32 GEMM in a mixed pipeline.** `contraction.tf32_mma_gemm` under value premises
      (power at most 54, no subnormals, on A and B) is the last premised branch of the checker
      (`core/MixedSourcePipeline.v`, `tmf_pipeline_plan`; declarations by `sg_producers_checkb`). Its stage
      (`numerics/output/Tf32PipelineStage.v`, `tmf_mixed_stage`) is a maximal run of the guard-free machine whose
      published words are within `tm_output_budget` of the declared chain `gt_chain`, the budget and run of
      `Tf32MmaGemmPremisedRefinement.source_api_tf32_mma_gemm_premised_refinement_views_at`. It adds no premise: the
      device premises are those of the single-stage theorem (`a100_mma_tf32_operand_bits_conformance` enters only
      where the printed words relate to the machine, as for the single stage), and the data condition is that
      theorem's value and no-subnormal premises, unchecked by the pipeline checker.
    - **The guard-free single-pass TF32 GEMM with a scalar epilogue in a mixed pipeline.**
      `contraction.tf32_mma_gemm_epilogue` under the same value premises follows the plain form in the checker
      (`core/MixedSourcePipeline.v`, `tmef_pipeline_plan`; declarations by `tmef_producers_checkb`, which also declares
      every view the epilogue loads). Its stage (`numerics/output/Tf32PipelineStage.v`, `tmef_mixed_stage`) is a maximal
      run of the guard-free machine; the result is the source's epilogue (`ge_word`) of the published words, and the
      relation is the epilogue of words within `tm_output_budget` of `gt_chain`, the budget and the run of
      `Tf32MmaGemmEpiloguePremisedRefinement.source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at`
      (`te_outputs_published_at`). It adds no premise and no axiom beyond those of `tmf_mixed_stage_sound`; the
      epilogue's word is shown independent of the parameter environment chosen (`tmef_word_env_free`).
    - **In a mixed pipeline.** On `h100@v0` the pre-split GEMM is a budget stage of a mixed source
      pipeline after two exact pre-split stages (`bench/problems/kernelbench_tf32_wgmma/presplit_pipeline.py`). The
      checker (`core/MixedSourcePipeline.v`, `wp_pipeline_plan`, tried after every A100 branch and only on a target
      with `wgmma` and TMA) requires the W_A and W_B views to be declared, as an untouched caller argument or the
      output of the last earlier exact stage that binds them (`wp_producers_checkb`). The stage relation
      (`numerics/output/Tf32PipelineStage.v`, `wp_mixed_stage`) is its own chain `gps_chain` over the W words the stage
      read, within `wx_output_budget`, under `wgmma_tf32_numerical_conformance params` at any admissible profile;
      `source_mixed_pipeline_bound_check_sound_at` composes it (`_documented` at the documented H100 parameters).
      Since `wgmma` has no progress premise, a stage result is any machine run and the relation constrains every
      published word; it does not state that every output is published. `runtime/compiler/pipeline.py` composes
      budget stages on `h100@v0` only as this stage. On every other target the checker and its theorem are unchanged.
    - **The caller-level theorem.** `spec/machine/PresplitStage.v` states what the exact pre-split stage
      (`bench/problems/kernelbench_tf32_wgmma/presplit.py`) writes as a function of the operand (`presplit_words`):
      the hi plane holds `gt_split_hi` and the lo plane `gt_split_lo` of every word, +0 past K up to the pitch
      `16 * ceil(K / 16)`, with A written K-major from row-major or transposed (`[K, M]`, KernelBench L1-016 and L1-018) storage and B
      from NN or TN storage.
      - **What is proved.** If the workspaces hold these words for the caller's A and B (`presplit_written`), then the
        pre-split chain over the workspaces is the split chain `gt_chain` over A and B, for `kact <= K` and every
        active output (`gps_chain_presplit`, `analyses/numerics/WgmmaPresplitCaller.v`, from `gps_step_split` and the
        idempotence of `rna`). The pre-split budget `wx_output_budget` is the split budget `wsg_output_budget`
        (`wpc_budget`), so every published word is related to the split chain within the budget of the split
        kernels (`wpc_outputs_caller`). The composed source-API theorem is
        `numerics/output/WgmmaPresplitCallerRefinement.v` (`source_api_presplit_tf32_wgmma_caller_at`). Its only
        device premise is the same `wgmma` envelope.
      - **Leading zero terms** (KernelBench L1-008). For `K mod 4 != 0` the stages write `L = (-K) mod 4` leading +0 terms per row
        (`presplit_lead`) and the GEMM runs over `L + k` terms, so that its fast path applies. A zero step keeps the
        chain's +0 start (`gpc_zero_step`), so the chain over `L + k` terms is the chain over the `k` caller terms, word
        for word (`gt_chain_lead`, `gps_chain_presplit_lead`); the budget is the split budget of the `(L + k)`-term
        GEMM over the padded operands (`wpc_outputs_caller_lead`, `source_api_presplit_tf32_wgmma_caller_lead_at`).
        Trailing zeros are not used: a zero step maps a -0 carry to +0 (`gpc_zero_step_negative_zero`).
      - **Checked, not proved.** That a run of the exact pre-split source writes `presplit_words` is a premise of the
        theorem. It is checked word for word against the host model by `test/compiler/test_tf32_wgmma_presplit_api.py`
        (special words, ties, subnormals, NaNs, K not a multiple of 16), and for the transposed A and the leading zero
        terms by `test/compiler/test_tf32_wgmma_presplit_layouts_api.py`, through the extracted checker.
      - **Fused split-K pre-pass** (KernelBench L1-006). For equal M and N and slices with no K padding, one exact stage
        writes the two operand workspaces. The mixed checker checks both producer bindings against that stage.
        `wsk_fused_indices_in_bounds` and `wsk_fused_written` (`analyses/numerics/WgmmaPresplitSplitK.v`) prove the
        fused word model's load bounds and that its writes establish both workspace premises of the split-K theorem.
        `test_tf32_wgmma_presplit_splitk_api.py` checks the generated source and both registered schedules word
        for word against the separate pre-pass references.
      - **Batched GEMMs** (KernelBench L1-003). The source may be batched: row `r` reads the W_B words of batch `r / RB`, `SB` words per
        batch (`gps_bchain`, the batched B index of the ordered template). The batched kernel's B box is rank 4
        (`[Kp, N, batches, 2]`, box `[32, 192, 1, 2]`), so a batch's column edge is zero-filled; a block tile lies in
        one batch (`RB` a multiple of 128, checked by the gates). Its machine stages each tile at the B words of its
        rows' batch (`wpm_brun`); under the guard the rank-4 box places a staged image (`wpl_bstaged`), and every
        published word is related to `gps_bchain` (`wps_brun_related`), and over the caller's batched A and B to the
        split chain of each batch within the split budget (`wpc_boutputs_caller_lead`,
        `source_api_presplit_tf32_wgmma_caller_batched_at`). The stage layout of a batched NN B or batched transposed
        A (`PresplitBatchColumns`) is checked word for word against the host model by
        `test/compiler/test_tf32_wgmma_presplit_batched_api.py`. The runtime encodes the rank-4 map
        (`runtime/launch/tensor_map.py`). Unbatched sources print unchanged.
    - `analyses/wgmma/WgmmaSplitOutput.v` proves the output relation: the source chain budget, plus each group within
      the envelope of 48 instructions, plus the fold of the group results within its sequential budget.
    - `numerics/output/WgmmaSplitNativeRefinement.v` proves the source-API refinement.
  - **Trusted printer details.** That the printed slot arithmetic lands each word at the machine's word index is shared <!-- trusted-text -->
    with the plain kernel. So are the in-register split and the guard folding over the staged word (the raw word for a
    hi slot, the difference for a lo slot). The promotion's `wait_group 0` placement and the zero restart of the
    accumulator are likewise trusted.
- **Wide kernels with a TMA producer (explicit variants).**
  - **The requests.** `contraction.tf32_wgmma [grid] ["wide"]` (single body, NT = 256) and `["wide-split"]` (split
    body, NT = 192) map the source with 384 threads; they carry the existing `kcert.wgmma_tma` or `kcert.wgmma_split`
    annotation, and selection tells them apart from the 128-thread kernels by the block size.
  - **What is proved.** The machine is the TF32 (or split) machine with the paired-warpgroup tile order
    (`spec/machine/WgmmaWideContraction.v`): the two consumer warpgroups of a block are machine units computing the two
    64-row halves of one 128 x NT block tile. `analyses/wgmma/WgmmaWidePlan.v` proves the plan's descriptors valid for
    every 1024-byte aligned ring base inside the 18-bit window, the rounding pass's word indices equal to the
    descriptors' addresses, and the printed descriptor arithmetic equal to the encodings; `analyses/numerics/WgmmaWideNumerics.v`
    and `numerics/output/WgmmaWideNativeRefinement.v` give the output relation and the source-API refinement.
  - **Trusted printer details.** Warpgroup 0 is a producer: after `setmaxnreg.dec 40`, its thread 0 issues the A and B <!-- trusted-text -->
    boxes of every K chunk into a raw ring (2 stages single, 4 split) completed on full mbarriers (the A box and the transposed B box start at the 16-byte aligned K coordinate and are `CH + 4` wide), after waiting on the
    stage's empty mbarrier with the flipped parity, and waits for the last stages before it exits. The two consumer
    warpgroups (`setmaxnreg.inc 232`) wait on the full mbarrier with parity `(g / stages) mod 2`, round the raw words
    into a two-stage operand ring, arrive on the empty mbarrier (256 arrivals), fence to the async proxy and meet at a
    named barrier (`bar.sync 1, 256`) before each warpgroup issues its chunk as one group. `wgmma.wait_group 1` and
    the named barrier at the next chunk are what keep the operand stage read by the group before last intact. The
    phase sequence, the producer's run-ahead, the per-warpgroup vote through shared words double-buffered by tile
    parity, the run-time 1024-byte alignment of the dynamic arena and the register reallocation are all trusted.
    `ptxas` allocates the kernel at 168 registers (the 384-thread bound); whether the consumer region uses the 232
    registers that `setmaxnreg` grants is not checked (the split kernel reports 112 bytes of spill stores).
- **The host tensor maps.** `runtime/launch/tensor_map.py` is a trusted runtime component (table below).
The machine files call these "printer details inside the external correspondence boundary".
Thus, the proved barrier model does not certify these kernels.

- **Direct TFloat32 nearest-even wide pointwise policy.** The Hopper native
  kernel binds an ordered FMA source and its exact same-index publication.
  The source recurrence projects the two original inputs through
  `tf32-rne/v1`, then the existing WGMMA output budget applies to those
  projected words. The epilogue acts on the actual native accumulator
  without changing its scalar word semantics. The caller must establish
  the admitted value contracts for both raw views before every launch.
  Finite inputs must be signed zero or normal with magnitude below
  `2^54`. A checked buffer generation can be reused while its producer
  maintains the contract. Rebinding storage requires a new descriptor and
  graph. Any write that may invalidate the contract requires a fresh proof
  or validation, and concurrent writes are excluded through the last
  consuming launch.

  The scoped hypothesis `h100_tma_tfloat32_rne_conformance` covers the
  in-bounds, packed K-major, rank-3 `[32, 1, 128]` boxes with SW128 and
  the CUDA non-FTZ TFloat32 selector. It relates each landed word to its
  exact 10-fraction-bit nearest-even encoding. The existing multicast
  protocol supplies visibility before stage reuse. Signed zeros and
  finite normals that round to finite normal words are in scope. The
  caller contract is stronger and supplies the WGMMA magnitude headroom.
  The direct emitter holds four 48 KiB stages and uses paired global
  publication with a live-row predicate. It has no per-call conversion
  workspace. Partial row activity stays within the padded physical map.

  PTX ISA 8.3 documents tensor element nearest-even rounding in section
  5.5.1. Live GH200 word probes exercised both transport modes and receivers
  on every input and weight word of the L2-012 fixtures, including
  thousands of words where ties differ from RNA, and synthetic sign/tie
  cases. The exact bit-layout premise is domain and target specific.
  [PTX tensor formats](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#tensor-dimension-size-and-format)

  Register-A fused epilogues use the same source recipe as ordered FP32
  tile epilogues. For rectangular NN, the accumulator is transposed into
  source coordinates before applying the bias, residual or pointwise
  expression at each of the two adjacent output words. TT retains its
  original coordinates. The caller certifies that all epilogue reads are
  separate from C, together with the existing input and activity premises.
  The emission conditions the FP32 tail on the RNE contraction result.

  **Register-A operand path (opt-in).**
  `direct-staged` with `operand_path: "register-a"` (`core/WgmmaDirectRneGemmRs.v`, `drg_bind_rs`) admits the
  two layouts whose MN-major operand TF32 WGMMA cannot read from shared memory: NN (`C = A B`, `B` `[K, N]`) and
  TT (`C = A^T B^T`). The MN-major operand X lands through an **FP32** tiled map (`[32, P/32, K]`, four 32 x 32
  SW128 boxes in the A slot), not a TFLOAT32 map, so the scoped TFLOAT32 hypothesis above is not widened. The
  other operand keeps the packed TFLOAT32 map. Each consumer thread loads its m64k8 A fragment words as pairs
  and rounds each with the integer RNE graph. It then issues the register-A `wgmma.mma_async ... m64n256k8.f32.tf32.tf32`.
  The graph is proved equal to `tf32_rne_word` on the admitted words (`wra_rne_graph_word`,
  `analyses/wgmma/WgmmaRegisterA.v`).
  - **Proved:** the row permutation is a bijection with adjacent pairs (`wra_perm_bijective`, `wra_perm_pair`,
    `wra_perm_onto`); every printed fragment word address is the SW128 box byte of the element that register holds
    under the transcribed RS fragment layout (`wra_fragment_address`); the epilogue rows invert the permutation
    (`wra_row_base_perm`).
  - **Trusted printer details:** that FP32 tile mode lands the boxes in that layout (the transfer the `tma` <!-- trusted-text -->
    staging variant already relies on); the `vector.load` pair loads and the integer graph's MLIR text; the
    register-A form taking the same products as the SS form from the same words (the documented fragment layout,
    under the unchanged `h100_wgmma_tf32_documented_conformance` envelope); the single `llvm.inline_asm` WGMMA;
    and the permuted, or for NN transposed, pair stores. For a short K (32, 64 or 96; KernelBench L1-007/L1-009, `gfr_rs_shortb`)
    the transposed pair store is a second inline PTX, `st.global.cs.v2.f32` (evict-first, after
    `cvta.to.global`), and each tile fills ring slots 0 … K/32 − 1 of four generations.
  - **Irregular NN (KernelBench L1-008, `drg_bind_pad`, opt-in `operand_pad: "residue-first"` with a declared f32
    scratch):** the `irregular_pad_operands` launch copies A and B words exactly into the zero-padded B′ [K′, P′]
    and A′ [Q′, K′] of the scratch (the K residue first; `wra_pad_a_source`, `wra_pad_x_source`,
    `wra_pad_column_cover`). The register-A kernel then reads the padded shape, A′ through the Y map P′ rows into
    the scratch, and stores only the words `p < N`, `q < M` one at a time (`wra_pad_publish_index`,
    `wra_pad_publish_injective`). Trusted: the pad kernel's MLIR text and that the zero words add exactly +0 <!-- trusted-text -->
    products before the residue, as in TF32 eager's kernel.
  - **Split K (KernelBench L1-006, `drg_bind_split`, opt-in `split_k: S` with a declared f32 scratch of S M N words):** the
    register-A kernel runs tile `w mod tiles0` over the K chunks of split `w / tiles0` (`wra_split_chunk_cover`,
    `wra_split_chunk_unique`). Each split is a K / S deep contraction within the output-budget depth limit, and it
    stores its partial into slab `s` of the scratch (`wra_split_slab_index`). The `split_k_ordered_reduce` launch
    then forms `C = ((D_0 + D_1) + D_2) + ... + D_{S-1}` per word in FP32, one fixed left fold with no atomics
    (`wra_split_order`, `wra_split_reduce_cover`). The epilogue relation is `split-k-ordered-partials/v1`. The
    result is deterministic, but its summation order is not a sequential K, so it is `allclose` to TF32 eager rather than
    bit-for-bit equal to the sequential RNE reference. Trusted: the reduce kernel's <!-- trusted-text -->
    MLIR text.
  - **Streaming 1x1 (KernelBench L3-021, `drg_bind_stream`, opt-in
    `operand_pad: "weight-stream"` with a declared f32 scratch of Q′b K′ words):** the source is the batched-B NN
    with one shared A (a 1x1 convolution's weight: the batched-A form at A batch stride 0, OC rows per image). The
    `stream_pad_weight` launch copies W words exactly into W′ [Q′b, K′] (Q′b = up OC 256, K′ = up K 128), +0 at
    `q >= OC` and `k >= K`: the K residue last (`wra_stream_w_source`, `wra_stream_w_residue`,
    `wra_stream_pad_cover`). One register-A launch then runs the flat tile space [N, B Q′b, K′]: a 256-row Q tile
    is one image (`gfr_rs_tile_one_batch`, `wra_stream_image`). X is the caller's own X [B, K, N], not copied,
    through a **rank-4** FP32 map `[32, N/32, K, B]` (box `[32, 1, 32, 1]`) whose K extent is the caller's K, and
    each pair of the rows `q < OC` is stored at `C[(b OC + q) N + p]` (`wra_stream_publish_index`,
    `wra_stream_publish_injective`). Trusted: the pad kernel's MLIR text; that the rank-4 FP32 tile mode lands <!-- trusted-text -->
    the same boxes and reads +0 out of bounds (the K residue rows `k >= K`; every register-A map already relies on
    the +0 fill); and that the residue's +0 x +0 products after the real K leave the accumulator's value (a −0
    partial sum can become +0, as in a residue-last kernel).
  - **Scope:** NN serves only an empty or complete caller (`drg_rs_caller_check`, `drg_pad_caller_check`,
    `drg_split_caller_check`, `drg_stream_caller_check`). Only the column-first K4 (or short-K) clustered wide schedule is printed. Every existing emission is unchanged.

- **The async epoch machine.**
  `spec/machine/EpochState.v` and `spec/machine/EpochStep.v` are a pure-Stdlib, axiom-free hazard monitor for
  staged, multi-role kernels. Its state is role-tagged: each role has a vector clock, and each shared-memory slot
  and register has an owner and the clock of its last accesses. One action is one role's step: `epoch_step`
  either advances the state or rejects the action, and `epoch_step_outcome` separates an incomplete `try_wait`
  (blocked) from an error.
  - **What it models:** generic shared-memory reads and writes with vector-clock WAW, WAR and RAW checks; per-role
    FIFO `cp.async` groups and their waits; mbarrier init and fence, `expect_tx`, TMA issue and completion,
    arrival counts with over-arrival rejected, and the parity `try_wait`; `wgmma` fences, async groups, their
    reference-counted shared-memory reads and in-flight accumulator registers, and their FIFO waits; the async
    proxy fence (`fence.proxy.async`); bulk async stores from shared to global memory and their queues; the warp vote
    through shared flag words (`ActVoteStore`, `ActVoteRead`, below); and named
    barriers (`bar.sync`) that join clocks only across their participants. Each barrier id is bound on first use
    to one participant set and thread count (`es_bars`, `bar_ok`, `bar_bind`), and a later use with another set or
    count is an error, since the hardware releases a barrier id on any `count` arrivals. Every action is checked
    against a warp-aligned role layout (`act_wf`, `layout_okb`): roles are consecutive, each a positive multiple
    of 32 threads, barrier ids are below 16, and `wgmma` roles are warpgroup-aligned (a positive multiple of 128 threads, starting at a multiple of 128;
    `role_wg_okb`).
  - **Proved in the machine:** that a step is taken only for a well-formed action, keeps the role layout and every
    bound barrier, and leaves the frame unchanged except for a first barrier binding (`epoch_step_wf`,
    `epoch_step_layout`, `epoch_step_bars_bound`, `epoch_step_bar_mismatch`, `epoch_step_frame`); and that the
    monitored hazards are rejected: a register read or write
    of an in-flight `wgmma` accumulator (`wgmma_reg_read_blocked`, `wgmma_reg_write_blocked`), a racy generic write
    (`generic_write_racy_blocked`), a read of a TMA slot before its `try_wait` (`tma_read_without_try_wait_blocked`),
    a bulk store without a proxy fence (`bulk_store_requires_proxy_fence`), and mbarrier over-arrival
    (`over_arrival_rejected`, `expect_tx_over_arrival_rejected`).
  - **What it does not claim:** it is a monitor of the synchronization discipline, not a semantics of PTX. It does
    not model values, the memory consistency model, or instruction timing. A named barrier is one atomic action
    (`ActBarSync`): there is no state in which only some participants have arrived, and no thread outside the
    participant set arrives at a bound id. The correspondence of its actions to the hardware rests on the
    premises P1 to P6 in the table above: `bar.sync` releases, the `gpu.barrier` lowering, the slot
    layout and descriptors, the TMA box bytes, the launch shape, and branches that are uniform across the block.
    P3a, P6 and the launch half of P5 remain unchecked preconditions, so an accepted run of the machine relies on those caller/launch obligations.
  - **Boundary with hardware.** KCert does not model byte-level Hopper PTX semantics directly; the epoch machine's
    rules are part of the trusted specification, and what acceptance means for the words a kernel reads is captured
    by the `ptx_epoch_bridge` premise in the table above.
  - **What the monitor accepts although the device races.** A role has one clock for all its threads, so the monitor
    accepts a store and a read of one slot by one role with no `bar.sync` between them (`bridge_intra_role_gap`); on
    the A100 the read misses the store. The premise therefore also requires `thread_settled`, a check of each role's
    own action list. Keeping it apart from `epoch_step` is a modularity choice: one abstract state per role is enough,
    with no tracking of individual threads. It also refuses a role that uses an mbarrier after its mbarrier-init fence
    (`bridge_init_fence_gap`), or whose elected thread arrives after the role's proxy fence
    (`bridge_elected_fence_gap`), with no `bar.sync` in between.
  - **Mbarrier phases inside a role.** The monitor counts a role's
    arrivals as one step, but its threads arrive one by one. After an arrival on an mbarrier, `thread_settled`
    therefore needs a `bar.sync` before the role waits on it or arrives on it again, and, after an arrival by all
    threads, before its elected thread arrives or issues a TMA on any mbarrier (`bridge_double_arrival_gap`,
    `bridge_old_parity_gap`, `bridge_elected_report_gap`). `expect_tx` counts as an arrival. Arrivals in a row by the
    elected thread are allowed: the printed conditional always picks the first thread of the role
    (`async_cfg_consistent_role_sound`). The rule is stricter than the hardware needs: it refuses a consumer loop
    without a `bar.sync` that arrives on a stage's mbarrier again one ring later, and an `expect_tx` by one thread
    followed by a wait of the whole role (covered instead by `thread_phased`).
  - **One thread or the whole role.** Waits and proxy fences carry an `elected` flag, like arrivals. After a wait
    by the elected thread alone, `thread_settled` refuses everything the whole role does on the strength of it until a
    `bar.sync`: accesses, arrivals, `expect_tx` and waits (`bridge_lead_wait_gap`, `lead_wait_settled`). A proxy fence by
    one thread makes no slot visible, and is refused while the role's stores are unsettled
    (`elected_fence_counts_for_nothing`). The other actions have no flag. The validator (`elected_op_ok`) keeps mbarrier
    inits, TMA loads and bulk-store ops inside an elected conditional, and everything else outside.
  - **Every schedule.**
    `ActFenceProxyAsync` and `ActFenceMbarInit` do not advance the clock, so acceptance of one
    schedule is not enough either: the premise requires acceptance of every schedule.
  - **The composites under the premise.** `cp_async_ring_reads_assigned`, `wgmma_two_ring_reads_assigned` and
    `wgmma_two_ring_epilogue_reads_assigned` (`analyses/staged/AsyncEpochBridge.v`) prove both hypotheses for every
    ring depth and trip count. Under the premise, every word an execution of the composite's role lists reads from
    shared memory is the assigned one. They do not say that a launched kernel is such an execution.
  - **Vote and flag words.** Each warp of a role
    votes and its lane 0 stores the result in the warp's word of a bank; threads AND the words. A role clock cannot
    order threads of one role, so these two actions use a log of completed barriers (`es_syncs`): a read needs a
    barrier that included the voting role and the reader, after the store of the same evaluation; the next store needs
    one after every earlier read. Then any two threads that read the same banks at the same evaluation decide the same
    (`vote_decision_uniform`; in the form of P6, `vote_decision_block_uniform`; from the device's words under
    `ptx_epoch_bridge`, `bridge_vote_word`). Both conditions are needed (`vote_unordered_diverges`,
    `vote_other_banks_diverge`). The two-consumer `wgmma` printers read different banks per consumer, so their decision
    is uniform over a warpgroup, not over the block. The validator refuses a branch on a bare `vote.sync` result or on the store's lane-0 test, and a
    non-elected role conditional inside an elected one.
  - **im2col loads.** `NvvmTmaIm2colLoad` (rank 4 and 5) has no machine action of its own: it is the
    TMA issue of a tile-mode load, with the same ownership, completion and token rules, and the bridge reads it as a
    TMA source. Its box bytes are derived, 128 per pixel, and checked against `expect_tx`. `tma_loads_mixed` extends P4
    to phases that mix tile and im2col loads under `tma_im2col_conformance` and `tma_im2col5_conformance`. Those two
    premises held on the GH200 for stride-1 maps of rank 4 and 5, and expecting 16 bytes too few traps
    ([record](validation/tma_im2col/README.md)). They give only a
    total byte count and the image a thread reads after its wait, and cover FP32, 32 channels per pixel, unit stride and
    at most 256 pixels. Nothing ties a launch's tensor map to the pixel count the kernel prints. No printer uses
    either op yet.
  - **Certificate wording.** A certificate for an async kernel must state: "Synchronisation:
    every schedule of the kernel's protocol is accepted by the epoch machine (proved). That acceptance fixes the
    shared-memory values the device reads is the hardware premise `ptx_epoch_bridge` (tested, not proved), with the
    premises P1 to P6 and their unchecked launch preconditions. The bytes a `wgmma` descriptor covers beyond its
    start address are not covered."
  - **Outside the trusted model:** the concurrent semantics over role programs and its checker
    (`analyses/staged/AsyncProtocolChecker.v`: `conc_step`, `async_check`, and `conc_complete`, which requires
    drained TMA, `cp.async`, `wgmma` and bulk-store queues) and the composite programs built on it stay in
    `analyses/staged/` as proved analyses over the machine.
  - **Emitted async composite skeletons.** The `cp.async` ring and `wgmma` two-ring skeletons, with and without
    epilogue, print through `print_async_composite` (`emit/AsyncCompositePrinter.v`). It returns text only for nine
    instances whose protocol theorems are proved (`cp.async` stages 3..5, `wgmma` R 2..4), evaluates
    `async_cfg_consistent` and `composite_settledb` (finite 0..8 iteration check), and `print_async_composite_sound`
    gives `thread_settled` for every role at every trip count (and every branch decision for `cp.async`) as well as
    proving that any text returned is the print of the exact program term quantified over by the concurrent no-error
    and completion theorems. The printed skeletons have no arithmetic and are not wired into the public API.

  - **The `Tf32MmaGemm` composite.** A TF32 session whose
    value premises select the guard-free single-pass GEMM (`tmf_native_plan_of`) emits the composite term of
    `analyses/staged/Tf32MmaComposite.v` when the plan is covered and passes its gate (`emit/Tf32MmaCompositePrinter.v`,
    `core/Tf32MmaCompositeEmission.v`). The term covers row-major A and B
    (B optionally in batch slices), no shifted batch tiles and no batched A, 128 x 128 tiles of four 64 x 64 warps, K windows of 16 positions,
    four ring stages and the default schedule, with no mask or a triangular one. Plans outside the proved composite gates
    are refused instead of falling back to unverified text ([below](#verified-emission-coverage)).
    The emission is labelled `async-sync-proved`. `tcs_emit_proved` / `tracked_tcs_emit_proved` state what the label
    means: the text is the module around the print of the term, the term passed `tmc_gateb` (`vk_gate` with the
    extension's checks, and the render checks of `emit/AsyncKernelExtPrinter.v`), and its one-role trace is
    accepted by the epoch machine for every schedule and every branch decision (`bridge_safe`) and settled
    (`thread_settled`). Under `ptx_epoch_bridge`, then, every shared-memory word the kernel reads is the word its
    `cp.async` group or its initialising store left. What is not covered, and stays trusted printer text:
    - the arithmetic: the swizzled addresses inside a slot (each one is clamped into its slot and aligned by the
      printed line, so a wrong address is a value error, not a synchronisation error), the `ldmatrix` fragment
      layout, the rounding to TF32, the `mma.sync` operand order, the guard-free fold and the epilogue stores;
    - the modelling of the tile loops: the validator reads both persistent tile loops as running from window
      position 0 with step 1 (`stmt_loop_consts`), and each tile's ring as the same one-role ring, so the theorem
      covers every tile count but says nothing about which tile a block computes;
    - the uniform branch conditions: every printed branch is on the alignment of the views, the row count and depth
      or the tile index (`tc_uc`). P6 (`ptx_block_uniform_branch`) is an unchecked program precondition; these
      values are block-uniform because they come from kernel arguments, the block id and the loop counters;
    - the copy bytes another thread's copy wrote: the ring is one role, so a word a thread reads may have been copied
      by another thread of the block; the role's `cp.async.wait_group` and `bar.sync` order them, under the premises
      P1 to P6 and `ptx_epoch_bridge`;
    - the window loops: they print as segments, and the validator reads them through `sblock_trace`
      (`analyses/staged/AsyncSchedBlock.v`). Segment i+1 starts at `arith.maxui(ub_i, lb_i)` and the last bound is the
      peel position (`print_segs`, `print_rt`, `segs_end_pos`); on one segment from 0 it is the `AsyncFor` of
      `stmt_trace` (`sb_trace_single_seg`). That an `scf.for` with step 1 runs `max(ub - lb, 0)` iterations is a
      modelling fact, as for `AsyncFor`;
    - the `llvm.intr.assume` lines before the dynamic shared memory marker: they are the caller contract's bound and
      alignment facts on block arguments (`native_bound_instruction`, `native_alignment_instruction`); the composite
      prints none (`test/nvvm_print_mlir_opt/check_op_inventory.py` checks this on the emitted text);
    - registers, global memory, and the launch: the 68,640 bytes of dynamic shared memory are checked against the
      device's opt-in limit at selection (`tmc_optinb`) and again at the resource check.
    The emitted text's op inventory is checked mechanically: every op after the composite's prelude is a primitive of
    `async_prim_names` (no workgroup `memref.load` or `memref.store`), an op the typed-op printers print, or `scf`
    control flow (`check_op_inventory.py`).

  - **The `WgmmaTf32Gemm` composite.** A TF32
    session without value premises whose `wgmma` selection picks the plain-load kernel (`wgc_plain_plan`: no outer
    `wgmma` plan, a `wg_native_plan_of` plan without TMA or split staging) emits the composite term of
    `analyses/staged/WgmmaTf32Composite.v` when the plan is covered and passes its gate (`emit/WgmmaTf32CompositePrinter.v`,
    `core/WgmmaTf32CompositeEmission.v`). The term covers a row-major A and a row-major (NN) B, no batch and no mask,
    one warpgroup per 64 x 128 output tile, persistent over tiles, with K padded in front to a multiple of 32. Its
    operand buffer is four rings of depth 2 (A and B, slices 0 and 1), each slot a 4096-byte K-major tile with the
    32-byte swizzle; each thread's words of one slot are one `NvvmSmemStoreN`, the parallel of
    `CpAsyncN`. The accumulator is an `LaWgAcc` carry, zeroed by `NvvmWgmmaAccZero` and read by `NvvmWgmmaAccRead`
    after `wgmma.wait_group 0`; the vote is the flag-bank vote. Shapes outside the proved composite gates are
    refused ([below](#verified-emission-coverage)). The emission is labelled `async-sync-proved`; `wgcs_emit_proved` /
    `tracked_wgcs_emit_proved` state that the text is the module around the print of the term, the term passed
    `wgc_gateb` (`wk_gate` with the extension's checks, the descriptor fields below, and the render checks), and its
    one-role trace is `bridge_safe` and `thread_settled` (`wc_gate_one_role`). Under `ptx_epoch_bridge` and P3b, then,
    every `wgmma` starts reading its operand slot after the stores of that slot and before the slot is restaged.
    - **The descriptor lines.** The prelude defines the two descriptor fields P3b names from the
      aligned base `%kc_dsm_al` with exactly these lines:
      `%kc_desc_mask = arith.constant 262143 : i64`, `%kc_desc_lo = arith.andi %kc_dsm_al, %kc_desc_mask : i64`,
      `%kc_desc_c4 = arith.constant 4 : i64`, `%kc_desc_addr = arith.shrui %kc_desc_lo, %kc_desc_c4 : i64`,
      `%kc_desc_hi = arith.constant -4611685949707845632 : i64`, `%kc_desc_base = arith.ori %kc_desc_hi, %kc_desc_addr : i64`,
      `%kc_desc_stride = arith.constant 256 : i64`. So `%kc_desc_base = (3<<62)|(16<<32)|(1<<16)|((addr & 0x3FFFF)>>4)`:
      the 32-byte swizzle, a stride byte offset of 256 bytes, a leading byte offset of 1, and the start address of the
      aligned base; `%kc_desc_stride` is the 4096-byte slot over 16. The gate checks the fields and the plan
      (`wc_desc_okb`: uniform 4096-byte slots, stride 256, the three fields, dynamic shared memory below 262,144 bytes
      so `slot * 256` never carries out of the 14-bit start field), and `wc_desc_hi_i64_wraps` proves the printed
      constant is that field word as a signed `i64`. That the swizzle, the byte offsets and the extent describe the
      tile the stores wrote is not proved (P3b covers only the start address): a wrong field is a value error,
      checked by native output comparison.
    - **Not covered, and trusted printer text:** the arithmetic (the staging map inside a slot, the rounding to TF32,
      the guard, the `wgmma` operand order, the epilogue's register-to-output map and the exact fallback); the tile
      loop, which the validator reads from 0 with step 1 (`wk_prog`), so the theorem covers every tile count but says
      nothing about which tile a block computes; the uniform branch condition, the vote's decision (`wc_uc`, P6); the
      words another thread stored, ordered by `fence.proxy.async`, `bar.sync` and `wgmma.fence` under P1 to P6 and
      `ptx_epoch_bridge`; the window loop, printed as one segment from `%c0` and peeled (`print_sb`); registers,
      global memory and the launch: the 37,920 bytes of dynamic shared memory are checked against the device's opt-in
      limit at selection (`wgc_optinb`).

## Outside the proofs

| Component | What is trusted | How it is checked | Risk |
| --- | --- | --- | --- |
| `mlir-opt` generic print | The generic text has the meaning of the source | LLVM 22.x is required. The tool's hash is recorded in each receipt as `tested` (it matches the pins or the recorded hashes) or `untested`. Strict mode requires 22.1.8 and a tested hash ([toolchain policy](#toolchain-policy)) | Medium |
| Source converter, `kcert/program.py` and `kcert/_mlir_parser.py` | Generic MLIR maps to the normalized JSON, including decimal literal rounding | Tests; the converter hash is recorded | Medium |
| JSON reader, `extract/public/public_source.ml` | JSON decodes to the extracted data | Public API tests; the source hash is in the build identity | Low to medium |
| Target profile table, `extract/public/public_source.ml` and `runtime/target_profiles.json` | A profile id selects the intended extracted targets, backend recipe, device checks, and limits | The default selects the targets of earlier releases; `test_target_profiles.py` compares the runtime limits with the extracted target ([target profiles](TARGET_PROFILES.md)) | Low |
| Printers, `emit/*Printer.v` | The printed text, including inline PTX and `nvvm.mma.sync`, implements the accepted candidate or the selected machine | Native fixtures, sanitizers, all-word comparisons, and byte-identical historical emissions. Replay establishes identity, not meaning. | High in scope |
| MLIR lowering, `runtime/backend/mlir_nvvm.py` | Lowering preserves strict FP32 semantics | Flags `fast=false` and `ftz=false`; a PTX check finds instructions by opcode and refuses `.approx` and `.ftz` unless declared, any `fma` of a type the source does not fuse (`math.fma`, `llvm.intr.fma`, an `nvvm` fma or inline PTX), floating `mad`, and floating division or roots without an IEEE rounding mode (such as `div.full`) | Medium |
| `ptxas` 12.3 or later (tested: 12.3.107) | PTX to SASS translation | The profile sets the flags `-arch=sm_80 -O3 --fmad=false` (`-arch=sm_90a` for `h100@v0`). The tool's hash is recorded in each receipt as `tested` or `untested`. Strict mode requires 12.3.107 and a tested hash | Low to medium |
| libdevice | The math bitcode | The libdevice of the `ptxas` toolkit. Its sha256 is recorded as `tested` or `untested`; strict mode requires the pinned hash | Low |
| CUDA driver and device | Loading, launch, memory, and instructions | Driver string, compute capability and device name checks against the profile (`cuda-arch:<profile>` targets; a `cuda-uuid:` target also checks the UUID); guard bytes | Medium |
| Extraction | `nat` maps to OCaml `int` with an overflow failure. `src/extract/public/coq_conv.ml` enforces non-negative `coq_n` and checked signed 64-bit bounds in `int64_of_z` (raising on overflow rather than wrapping). Host `exp2` and `log2` realize the hardware witness model. | `ci/check_extraction.py` allow-list; a manual 2^32 host sweep | Low to medium |
| Launch glue, `runtime/launch/` | Argument marshalling, allocation, grid and block values, and stream order | Extracted checkers examine callers at actual addresses | Medium |
| Host tensor maps, `runtime/launch/tensor_map.py` | For a `wgmma` kernel with TMA staging, the trailing `tensormap` arguments: it derives each map from the description's `tensor_maps` (the Rocq plan `wg_tma_maps`) and the caller, encodes it with `cuTensorMapEncodeTiled` (rank 2, FP32, element strides 1, no interleave or swizzle, L2 promotion 128B, out-of-bounds fill none, so +0), copies the 128 bytes to a device allocation written before the launch in stream order, and passes its address | Before encoding it refuses a map whose ABI position, box or staging offset differs from the printed layout, a view that is not an identity descriptor of a caller allocation, extents outside `[1, 2^32]`, a stride that is not a 16-byte multiple below `2^40` or shorter than a row, a box outside the encodable range, an unaligned global address, an inner extent that is not a 16-byte multiple (on Hopper a K extent that is not a multiple of 4 words faults at the bulk copy), and any in-bounds element outside the view's allocation. `test/wgmma/check_wgmma_tma_maps.py` compares its parameters with the Rocq staging constants and the printed emission, with negative controls. The driver encoding and the device's use of the map are not proved: an A100 refuses `cuTensorMapEncodeTiled`; on Hopper hardware the real driver encoded every map of the native checks, and outputs that need the out-of-bounds zero fill (the K front padding, rows and columns beyond the matrix, NaN words beyond the active extents) matched the exact source oracle within the proved budget | Medium |
| Native comparators | Byte, budget, and NaN-class comparison | Python | Medium |
| PyTorch and cuDNN | Baselines, eager references, and the FP64 reference convolution | Versions are recorded but not pinned | Medium |

The repository pins name `/usr/local/cuda-12.3/bin/ptxas`; hosts with CUDA in a different directory select their local pins through `KCERT_TOOLCHAIN_PINS`.
[hosts/example](hosts/example) provides a template host activation script and `toolchain_pins.json`.

### Emission assurance labels

Every emission carries a label. The compiler sets it; `Session.emission_assurance()` returns it, and build receipts record it as `emission_assurance`.

| Label | Meaning |
| --- | --- |
| `proved` | The proved candidate of the theorem that the label names, printed by the normalized printer or, for a warp program, by `emit/WarpProgramPrinter.v`, or, for `loop.persistent_rnn`, by `emit/GridBarrierPrinter.v` ([below](#the-grid-barrier-term); the label also names the lemmas under `supporting`). The theorem may assume named hardware premises. The theorem covers the candidate program, not the meaning of the printed text. |
| `general` | Byte for byte the text that `emit/NormalizedPrinter.v` prints for the stage source. Its packed-tree, lookup and cache macros include hand-written barrier and shuffle lines. |
| `proved+occupancy-hint`, `general+occupancy-hint` | The same text with an added `nvvm.minctasm` attribute, which neither the theorem nor the printer covers. A `min_blocks_per_sm` request adds it; `contraction.ordered_fp32_conv` adds its own for most shapes. |
| `async-sync-proved`, `async-sync-proved+occupancy-hint` | A synchronization-proved async composite: the theorem the label names proves the synchronization of its `cp.async`, TMA, `mbarrier`, or shared-memory staging protocol; its arithmetic is printer text. Reported apart from `proved`. |
| `unverified-by-design` | Text of `emit/ExperimentalPrinter.v`, which prints unchecked proposals. |

Every active synchronizing emitter routes through a formally verified emission path. `Session` unconditionally refuses any emission whose label is outside `VERIFIED_ASSURANCE` (`proved`, `general`, `async-sync-proved`, and their `+occupancy-hint` variants). The retired per-thread norm variants (`groupnorm16`, `column_batchnorm`) return `retired_variant`.

#### The grid-barrier term

`GridBarrierPrinter` prints the instruction list `grid_barrier_term` ([GridBarrierTerm.v](../src/spec/target/GridBarrierTerm.v)) one instruction at a time, matching the A100 and GH200 regression text byte for byte (`make grid-barrier-regression`).

- **Proved** ([GridBarrierProtocol.v](../src/analyses/grid/GridBarrierProtocol.v)), for fewer than 2^31 blocks and a counter that is 0 at launch: no thread leaves a round before every thread of every block has entered it, and a launch with every block resident can always complete the round. If a block never runs, no thread leaves round 1.
- **Not proved.** That machine treats the counter atomics as sequentially consistent and has no other memory. The release and acquire ordering of the kernel's own loads and stores stays in the hardware premise `grid_barrier_conformance`. So does the claim that the GPU runs the printed PTX as the machine does.
- **Premises.** `grid_barrier_term_conformance` is `grid_barrier_conformance` for the device at that term. `bar_sync_counts_block` says that an inline `bar.sync 0` without a count counts the whole block.
- **Runtime contract.** `runtime/launch/cooperative.py` checks the 1D grid and 1D block shapes, the block count, occupancy and the counter's alignment, and zeroes the counter. The protocol completion lemma (`grid_barrier_term_completes`) takes co-residency as a hypothesis, whereas `grid_stage_refines` and `grid_barrier_conformance` exclude co-residency (P2) and are safety-only.

**Label `proved`.** A `loop.persistent_rnn` emission is labelled `proved` with the theorem `grid_barrier_term_launch` and the supporting lemmas `grid_barrier_term_premise` and `bar_sync_releases_block` (with an occupancy hint, `proved+occupancy-hint`), covering the LSTM and GRU test stages and every `loop.persistent_rnn` stage across KernelBench L3 `model_35` to `model_42` (`192` stages, `32` cells across `a100@v0` and `h100@v0`).

#### Warp-shuffle programs

Warp-shuffle kernels without tensor cores emit a warp program ([src/spec/ir/WarpProgram.v](../src/spec/ir/WarpProgram.v)): normalized segments with `shfl.sync` exchanges (`bfly` on 32-bit words, member mask `-1`, clamp `31`, in a block of whole warps) between them at the top level of the kernel. Its trusted parts are the machine ([src/spec/machine/WarpExchange.v](../src/spec/machine/WarpExchange.v): the general machine plus one action for a whole warp), the printer ([src/emit/WarpProgramPrinter.v](../src/emit/WarpProgramPrinter.v)) and the premise `ptx_shfl_sync_bfly` ([TARGET_PROFILES.md](TARGET_PROFILES.md)). That LLVM and `ptxas` do not move the shuffle into divergent code is also trusted. `analyses/warpexchange/ButterflyExchange.v` proves the results of butterfly trees for an abstract exchange; it gives no printed text a meaning.

`loop.reduce_i32_subgroup` emits a warp program with `argument_metadata="contract-facts"` ([src/core/WarpSubgroupEmission.v](../src/core/WarpSubgroupEmission.v)): `subgroup_emit_proved_sound` says that, on a device with the premise, every run that stops has finished with the bytes of the original source. A program that fails `wsb_checkb` refuses emission ([below](#verified-emission-coverage)).

`loop.warp_fold_tree`, `loop.warp_row_softmax` and `loop.warp_row_layernorm` also emit a warp program with `argument_metadata="contract-facts"` ([src/core/WarpSymbolicEmission.v](../src/core/WarpSymbolicEmission.v)). One symbolic checker covers all three: [src/forms/warp_exchange/WarpSymbolicCheck.v](../src/forms/warp_exchange/WarpSymbolicCheck.v) `wsy_checkb` runs the source's row and column code over a shared table of values ([src/analyses/warpsymbolic/](../src/analyses/warpsymbolic)) and the native program's lanes of one group in lockstep, and compares the stored values. `wsy_refines` ([src/forms/warp_exchange/WarpSymbolicRefinement.v](../src/forms/warp_exchange/WarpSymbolicRefinement.v)) turns an accepted check into the conclusion of `subgroup_program_refines`, and `warp_emit_proved_sound` / `tracked_warp_emit_proved_sound` state it for the emitted text; all three are closed under the global context and use the same trusted parts and premise as the subgroup stage. A text is labelled `proved` only when the proved emitter prints it; when the builder declines or `wsy_checkb` refuses, emission is refused ([below](#verified-emission-coverage)). The builders emit vector stores with scalar loads (the normalized printer's read-only `scf.if` rule refuses a vector load there), and index LayerNorm columns as `k*pitch + lane`. A row may have width 1 (one thread per row and no exchange), and plain rows use `rb_wr_program`.

#### Verified emission coverage

Every synchronizing emitter (warp-fold, `i32` subgroup, warp-row, Ampere TF32 MMA/convolution/Winograd, sync-SMEM ordered GEMM/convolution/transpose/SDPA, dynamic-SMEM/warp-shuffle, and Hopper `wgmma`/TMA emitters) routes through a formally verified emitter:

- **No unverified fast-printer fallbacks.** Every active synchronizing emitter routes through a proved `WarpProgram` / `NestedWarpProgram`, `AsyncBarrierKernel` / `AsyncBarrierRingKernel`, `AsyncKernelExt`, `GridBarrierPrinter`, or `NormalizedPrinter` path. When a proved emitter declines a shape, emission fails instead of falling back to unverified text.
- **Unconditional refusal in `kcert.Session`.** `kcert.Session` unconditionally rejects any emission outside `VERIFIED_ASSURANCE` (`proved`, `general`, `async-sync-proved`, and their `+occupancy-hint` variants).
- **Retired variants.** The retired `cta.norm` variants (`groupnorm_rna`, `groupnorm_vector`, `groupnorm_packed32`, `groupnorm16`, `column_batchnorm`) are explicitly refused (`sg_retired_norm` in `core/SubgraphRegistry.v`, code `retired_variant`).
- **Live verification.** Full GPU sweeps verified all A100 and GH200 benchmark pipelines with `0` unverified emissions across all A100 and GH200 stages (including all `11,854` GH200 Level 3 stages recorded in `docs/results/gh200_l3.json`), `0` `ptxas` errors, and `0` CUDA or guard failures (see [results/README.md](results/README.md)). The 110-case A100 partial-mask `shfl.sync` litmus is recorded in [a100.jsonl](validation/ptx_shfl_sync/a100.jsonl).

### Toolchain policy

KCert records the toolchain and does not enforce content hashes by default.
A pip installation uses the user's LLVM 22.x and the `ptxas` of any CUDA 12.3 or later toolkit, including NVIDIA's wheels.
These tools are not the tested binaries.

- **Recorded (default).**
  KCert refuses an LLVM major version other than 22 and a `ptxas` older than 12.3.
  It accepts any other version and any tool contents.
  The receipt's `toolchain` section names each tool's path, source, version and sha256, and labels each tool `tested` or `untested`.
  A tool is `tested` when its hash matches the pins' `sha256` section or the hashes that `runtime/target_profiles.json` records.
  The policy is `recorded`.
- **Strict (`KCERT_STRICT_TOOLCHAIN=1`).**
  KCert refuses a version other than the pinned one, and an `untested` `mlir-opt`, `ptxas`, `cuobjdump` or libdevice.
  The policy is `strict`.
  Use strict mode for benchmarks and validation records.
  `scripts/check_toolchain.py --native` always applies the strict content check.

An `untested` label means only that no one has tested those tool contents.
It is not evidence that the tools are wrong.
The proofs end at the printed MLIR, so a tool, tested or not, stays outside them.
A receipt names the tools it trusted, and a reader decides whether to accept untested ones.

**Register-A `wgmma` (toolchain assumption).** A register-A (RS) `wgmma` reads its A fragment from registers while the group is in flight. The epoch machine refuses a register write between `wgmma.fence` and the `wgmma`, and a write to an in-flight group's registers, in the printed program. That those registers are not reused while the group is in flight is up to the toolchain, not the hardware: the inline-asm `"r"` inputs go through LLVM's PTX register assignment and then `ptxas`'s SASS register and scoreboard allocation; it is recorded here as a toolchain assumption and no theorem states it. A `cuobjdump --dump-sass` inspection ([record](validation/rs_register_reuse/README.md)) on the `model_21` RS kernel (`mlir-opt` 22.1.8, `ptxas` 12.3.107) confirmed that no instruction writes the A registers of a group still in flight across `wgmma.wait_group 1` (`ptxas` double-buffers the A fragments), and a negative control with that wait deleted is flagged; this is evidence for one cubin and one toolchain, not a proof.

## Numerical labels

KernelBench results use three correctness labels: exact, certified to the evaluator's tolerance, and certified to a proved bound.
Rocq proves only the symbolic bound and its premises.
Python evaluates the bound and its premises on the pinned data in FP64.

- The Python bound formulas are manual copies of Rocq definitions, such as `tf32_factor` and `exact_factor`.
- The exact reference is a PyTorch FP64 convolution with an assumed error of at most `1e-12·Σ|w||x|`. That assumption depends on the cuDNN algorithm.
- Premises such as `|x| < 2^56`, finite inputs, overflow room, and term counts are examined on the data.
- A label "certified to a proved bound (N×)" can be far weaker than the evaluator's tolerance. For example, KernelBench Level 2 problem 11 has `N = 33,321`.

The evaluator's `allclose(1e-4, 1e-4)` comparison against pinned eager PyTorch is a separate check on every output.

## Caller contract at launch

Emitted kernels carry the caller contract as optimizer facts (`llvm.noalias`, `llvm.intr.assume`), so a kernel cannot check it.
The host must establish it before each launch.

- **Record.** The `contract` field of `manifest.json` holds the buffer alignments and access modes, separations, scalar bounds, and value premises.
  Older v1 receipts without `contract` fall back to checking null pointers, tensor size and contiguity, and scratch overlap.
- **Structural checks, always on.** `CompiledPipeline.prepare()` in [launch.py](../kcert/launch.py) refuses null or misaligned pointers, tensors that are too small or not contiguous,
  overlap of separated buffers or of a buffer with the scratch arena, and scalars outside their bounds (`caller_contract_violation`).
  `PreparedLaunch.launch()` does not repeat them, because addresses and scalars are fixed.
  For a raw `int` pointer the allocation size is unknown: the launcher assumes the contract extent.
- **Value premises, opt-in.** By default `finite-magnitude`, `no-subnormal`, `split-normal`, and `tf32-flagged` are an unchecked obligation of the caller.
  `check_values=True` scans the premised tensors once, in `prepare()`, and refuses a raw pointer or an unknown premise (`value_premise_unchecked`).
  The caller is responsible for writes to these buffers after `prepare()`.
  The `split-normal` scan also refuses infinity and NaN, which the formal premise admits.
- **Other launchers.** Code that launches the cubins without `kcert.launch` must enforce the `contract` field itself.

These checks are Python code and are not proved.

## Value premises and unguarded kernels

Value premises state that every loaded FP32 word is finite and below `2^B` in magnitude.
The checker is proved sound.
`validate-caller` examines premised views of at most 524,288 words (`premise_host_budget` in [public_source.ml](../src/extract/public/public_source.ml)).
For larger callers it reports `not-checked`, and only the benchmark harness examines the premise.
The unguarded and packed TF32 kernels have no fallback, so their guarantee applies only to callers that satisfy the premises.

No-subnormal premises (`normal_premise_valid` in [ValuePremise.v](../src/spec/problem/ValuePremise.v))
state that no element of a view loads as a subnormal binary32 word; `check_normal_premises` is proved sound. With a
value premise of power 55 they are the caller premises of the guard-free H100 `wgmma` convolution
(`contraction.tf32_wgmma ["conv-premised"]`): after the two exact rounded transposes of the premised input and weight,
the stage's input-range precondition is proved in the composed pipeline theorem
(`WgmmaConvPremiseRange.source_mixed_pipeline_premised_conv_sound_documented` / `_h100`, extracted prefix check
`wcr_prefix_checkedb`). The premises themselves are hypotheses about the caller's data; at Level 2 sizes the
benchmark harness examines them (`wgmma_conv.check_model_words`). The phase routes (KernelBench L2-020, L2-034, L2-036, L2-091) are proved the same way
after its rounded transpose and phase KRSC gathers (`WgmmaPhasePremiseRange.source_mixed_pipeline_premised_phase_sound_documented`
/ `_h100`, extracted check `wpr_prefix_checkedb`). The same check covers the interleaved channel copies, flipped
weight gathers and two convolutions of L2-077. The two-transpose check covers L2-047. The pooled input of L2-038 retains
a stage hypothesis.

Flagged premises (`flag_premise_valid` in [ValuePremise.v](../src/spec/problem/ValuePremise.v)) state that when a view's flag
element loads as the word 1.0, every element of the view is a tf32-rna/v1 fixed point with |x| < 2^56. The pre-rounded,
flag-gated TF32 convolution (`contraction.tf32_window_prerounded`, [src/forms/tf32_window_prerounded](../src/forms/tf32_window_prerounded/README.md))
reads both flags (the extra word past the data of its input and weight views) and runs its round-free, guard-free fast
path only when both are set; otherwise it runs the guarded kernel. Its guarantee
(`source_api_tf32_conv_prerounded_refinement`, `tp_mixed_stage_sound`) applies to callers that satisfy the flagged
premises; `validate-caller` checks them host side within the same word budget.
- **Proved.** Under the premises its runs are runs of the guarded machine (`tf_run_iff`); over workspaces `rna(W)` and
  `rna(X)` the source chain and budget are those over the caller's words (`tp_workspace_output_related`).
- **Checked, not proved.** That the exact flag and rounding stages of
  [prerounded.py](../bench/kernelbench/l1/conv/conv_standard/prerounded.py) write `rna` of the caller's words and a flag
  that satisfies the premise, rewriting the flag (set or cleared) on every call. Their outputs are checked word for word
  against the host model, with adversarial words, as
  `presplit_written` is for the H100 pre-split stages.

The guard-free H100 `wgmma` convolution (tf32-input-precondition) is the im2col kernel requested by
`contraction.tf32_wgmma [grid] ["conv-premised"]`. It has no per-word operand guard, no vote and no source fallback.
Its machine is `spec/machine/WgmmaConvUnguarded.v` (trusted text added for it): the units, plans, descriptors, block <!-- trusted-text -->
assignment and publication of `WgmmaConvContraction.v`, with every unit publishing its native chain over the raw
staged words. Its guarantee (`source_api_tf32_wgmma_conv_premised_refinement_views_at`, and `wc_mixed_stage_sound`
and `wce_mixed_stage_sound` with `wc_stage_precondition`) applies only to inputs in range: every input and weight word
the stage reads is a TF32 word, zero or normal, below `2^56` in magnitude (`wcf_words_in_range`). Nothing is stated
for other inputs, including overflowing, infinite, NaN or subnormal ones. No hardware premise is added: in range, the
raw staged words are TF32 words, so the instruction reads exactly the operands of the guarded machine.
- **Proved.** Under the precondition every guard-free run is a run of the guarded machine with every guard true
  (`wcf_run_guarded`, analyses/numerics/WgmmaConvPremised.v), and `tf32-rna/v1` of a finite model word that is zero or
  normal and below `2^55` is in range (`wcf_rna_in_range`).
- **Checked, not proved.** The precondition is a hypothesis of the stage relation. It is not checked in the kernel or
  by the mixed-pipeline checker. The L2 runners check the model input and weight words host side
  (`wgmma_conv.check_model_words`, unverified Python) before a run that requests the guard-free kernel. That the exact
  prefix stages write `rna` of those words is their exact relation; the composition is not a theorem.

The volumetric form of the guard-free kernel (KernelBench L2-077, `WgmmaConvPrinter.wc3_volumeb`: a shape of more than one input
depth plane, requested as `["conv-premised"]`) runs the machine `spec/machine/WgmmaConvVolume.v` (trusted text): <!-- trusted-text -->
the guard-free linear machine whose slot positions are the template's full output order, its A
words the template's input words there. It loads its A operand with rank-5 TMA im2col loads (premise
`h100_tma_im2col5_conformance`, spec/target/TmaIm2col5.v; `WgmmaConv3dIm2col.wc3_im2col_a_unit_h100`), described to
the runtime as rank-5 im2col maps (`runtime/launch/tensor_map.py`). Its guarantee
(`source_api_tf32_wgmma_conv_volume_refinement_views_at`, `wc_mixed_stage_sound`) has the same input-range
precondition and the same scope as the 2D guard-free kernel (`wcv_initial_run_outputs_related_at`,
analyses/numerics/WgmmaConvVolumeNumerics.v).

## Verified Trainium NKI and TPU Mosaic tile compiler

All AWS Trainium (`trn1@v0` / `nc_v2`, `trn2@v0` / `nc_v3`) and Google TPU (`tpu_v5e@v0`, `tpu_v6e@v0`) lowering routes exclusively through the unified `"tile.compile"` subgraph lowering:

```text
"tile.compile"
  -> TileNativeRefinement.compile_verified_tile_slice
  -> TileSliceCompiler.compile_verified_tile_slice_ir
  -> TileBackendCodegen.compile_tile_program_to_artifact
```

The legacy unproved Trainium and TPU emitters (`src/emit/TrainiumNkiPrinter.v`, `src/emit/TpuMosaicPrinter.v`, `src/numerics/output/TrnNativeRefinement.v`, and `src/numerics/output/TpuNativeRefinement.v`) have been **completely deleted**; **zero unproved tile emitters remain in the codebase**.
[TileNativeRefinement.v](../src/numerics/output/TileNativeRefinement.v) is proved in Layer 7 (`Kcert.Numerics.output`, 0 TCB) with zero axioms, zero `Reals`, and zero `Admitted` proofs (`Closed under the global context`).

### What Rocq proves end-to-end

- **Layer 7 slice theorems emitted in receipts** (from [TileNativeRefinement.v](../src/numerics/output/TileNativeRefinement.v)):
  - `Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_exact_refinement` (emitted for `"exact"` policy on either Trainium NKI or TPU Mosaic; records `assurance_label = "proved"`).
  - `Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_nki_refinement` (emitted for `"bounded"` policy on AWS Trainium NKI, `cta_backend = "neuron-nki"`; records `assurance_label = "backend-proved"`).
  - `Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_mosaic_refinement` (emitted for `"bounded"` policy on Google TPU Mosaic, `cta_backend = "mosaic-tpu"`; records `assurance_label = "backend-proved"`).
- **Negative-control & isolation theorems on `compile_verified_tile_slice`**:
  - `compile_verified_tile_slice_rejects_cuda` (unconditionally rejects `a100@v0` and `h100@v0`).
  - `compile_verified_tile_slice_rejects_bad_policy` (unconditionally rejects every policy string other than `"exact"` or `"bounded"`).
  - `compile_verified_tile_slice_trn2_flags_rejected_on_trn1` (rejects Trainium2-only `spmd_lnc2` and `fp8_double_row` schedule flags on `trn1@v0`).
  - `compile_verified_tile_slice_rejects_live_intermediate` (guarantees no discarded intermediate buffer in `cta_discarded_bufs` is live after the compiled slice).
  - `compile_verified_tile_slice_rejects_discarded_arg` (lifted from `TileSliceCompiler.compile_verified_tile_slice_ir_rejects_discarded_arg`, guaranteeing no discarded intermediate buffer in `cta_discarded_bufs` can appear in `cta_arg_bufs` or `tp_hbm_decls`).
- **Single-stage, fused-pipeline, and compositional bounded source-refinement theorems** (also in [TileNativeRefinement.v](../src/numerics/output/TileNativeRefinement.v)):
  - Exact & single-stage: `source_api_tile_nki_refinement`, `source_api_tile_nki_exact_refinement`, `source_api_tile_mosaic_refinement`, `source_api_tile_mosaic_exact_refinement`, `source_pipeline_fused_tile_refinement`, `source_pipeline_sibling_fused_tile_refinement`, and `source_pipeline_exact_tile_slice_refinement`.
  - Compositional bounded source-to-backend refinement (`TileCompositionalLowering.v` lifted through `TileBackendCodegen.v`): `source_api_tile_contraction_bounded_refinement`, `source_api_tile_row_reduce_bounded_refinement`, and `source_api_tile_sdpa_bounded_refinement`. Note that these three theorems cover the compositional path in `TileCompositionalLowering.v` (`lower_normalized_to_tile_certified` / `emit_online_sdpa_tile_program`), which is **not currently dispatched by `compile_verified_tile_slice` in `"bounded"` mode**.
- **Tier 1 source preservation & stepped-loop admission**: Any serial `source_handle` produced by an arbitrary sequence of Tier 1 passes (`StrictPassCatalog`, `PipelineTileFusion`) refines `SourceGuarantee.source_outcome` of `session_original` (`final_mem`), and `ContextualValueAdmission.contextual_stepped_typed_bounded_loop` admits stepped loops (`0` to `N` with step `T`) into verified contextual bounds.
- **Tier 2A–2D compositional pipeline**:
  - **2A (`TileScalarDag.v`, `TileCompositionalLowering.v`, `TileSliceCompiler.v`)**: Affine index normalization, canonical straight-line scalar DAG extraction, compositional exact & bounded lowering (`lower_normalized_to_tile_exact_refines` across elementwise + `TsBroadcastRow`, exact 2D transpose capped to `<= 32×32` on the Trainium vector engine via `transpose_tile_size`, and exact 2D row-max; `lower_normalized_contraction_bounded_refines` proving non-vacuous input-guarded `MmaEnvelope` numerical-error bounds via `contraction_chunks_guarded` -> concrete computable `contraction_chunks_mma_error_bound`; `lower_normalized_row_reduce_bounded_refines` and wired 3-stage `lower_normalized_online_sdpa_bounded_refines` proving source operational semantics, tile operational semantics, HBM write-set containment, and per-op/per-chunk hardware conformance, plus companion exact-rational `QArith` chunk-invariance `online_sdpa_chunked_algebraic_invariance` and rescaled-sum error theorems `q_signed_rescaled_rescale`, `q_signed_rescaled_block_add`, and `online_sdpa_rescaled_signed_sum_error` for online SDPA), and unified loop-structured slice compilation (`compile_verified_tile_slice_ir`) across 4 leaf families (`Elemwise`, BF16/FP8 `Contraction` with pre-transposed `A^T @ B` transpose elision, `RowReduce` `RmsNorm` enforcing `eps >= 1e-6` & `OnlineSoftmax`, and `AffineScan`), with fail-closed `floating_to_tile_dtype` (rejecting unsupported floating formats rather than defaulting to FP32), exact-mode big-step refinement (`compile_verified_tile_slice_ir_exact_refines`), and bounded-mode HBM write-set containment and dead-intermediate / discarded-arg checks (`compile_verified_tile_slice_ir_bounded_hbm_sound`, `compile_verified_tile_slice_ir_rejects_live_intermediate`, `compile_verified_tile_slice_ir_rejects_discarded_arg`).
  - **2B (`TileTargetPasses.v`)**: Target-local ISA passes T1–T5 (first-iteration PSUM peel, PSUM/transpose bank scoping, dual-engine VE/SE drain split, VE-to-SE offload, and local ISA fusion including per-row SBUF-tensor scale T5(b) and `TsActReduce` T5(c)) preserving big-step HBM semantics (`run_tile_target_passes_sound`), policy legality, and port legality.
  - **2C (`TileProgramAlloc.v`)**: Path-sound 2D SBUF + 8-bank PSUM allocation on Trainium (`allocate_trn_tile_program_sound`, `allocate_trn_disjoint_live_tiles`) and monotonic 4096B-aligned VMEM + 8-semaphore DMA allocation on TPU (`allocate_tpu_tile_program_sound`, `allocate_tpu_disjoint_live_tiles`).
  - **2D (`TileBackendCodegen.v`, `AtomicBackendSemantics.v`, `NkiAtomicPrinter.v`, `MosaicAtomicPrinter.v`)**: Atomic lowering (`compile_tile_program_to_artifact`) to verified NKI / Mosaic ASTs with:
    - **Honest NKI HBM allocation semantics**: `EvalNkiHbmAlloc` initializes every freshly allocated output HBM buffer with arbitrary fresh memory `g_fresh`, enforced write-only via `tile_stmts_hbm_reads_disjointb` (`hbm_alloc_frame`), while read-write in-place buffers are passed as NKI kernel parameters so caller-provided initial HBM contents are preserved without `NsHbmAlloc`.
    - **Bit-exact Mosaic row broadcast & hardened dtype/layout semantics**: elimination of `mhl_add_zero_bounded` in favor of bit-exact `MsVpuUnary MunCopy` row broadcast (`mhl_uop_copy` + unconditional `mhl_bcast_row`), explicit 3D buffer leading-batch row stride (`tes_hbm_row_stride` / `slices_2d_window_strided`), explicit BF16 accumulator drain rounding (`tes_sbuf_dt` / `drain_cast_val`), per-row SBUF activation scale semantics (`eval_nki_scalar_row_opt`) and `(P, 1) TileF32` validation on `TsElemLut` tensor `scale`, `(rows <= 32 /\ cols <= 32)` enforcement on vector-engine exact `TsTranspose`, and 2D/3D slice-extent & bounds validation on sliced `TsTranspose`.
    - **Trainium SBUF use-after-free / use-before-alloc safety**: `emit_verified_nki_all_paths_live_sound` proves that every SBUF tile referenced by any NKI statement on every concrete control path is live (allocated and not yet freed).
    - **TPU multi-semaphore async DMA wait-sinking (`mosaic_pipeline_dma_stmts`)**:
      - `eval_mosaic_stmts_pipeline_dma_iff` (value preservation under `eval_mosaic_stmts`, which models synchronous DMA completion),
      - `mosaic_pipeline_dma_count_waits_sem` (exact per-semaphore `MsWaitDma` multiplicity preservation), and
      - `mosaic_pipeline_dma_stmts_async_safe` / `lower_tile_program_to_mosaic_async_safe` (proving async VMEM, semaphore, and HBM RAW/WAR/WAW non-interference and zero leaked DMAs at exit under the caller HBM non-aliasing precondition, complementing `tpu_dma_inv`'s VMEM/semaphore lifecycle check),
    plus universal all-paths lifecycle & DMA safety, engine-port / MXU geometry checks, target isolation, and big-step AST-to-TileIR refinement (`compile_tile_program_to_artifact_sound`).

### Exact (`"exact"`) vs. Bounded (`"bounded"`) mode separation

- **Exact mode (`pol_str = "exact"`)**:
  - Proves full bit-for-bit IEEE-754 binary32 **operational safety refinement** to `NormalizedStructured` (`eval_region_in_context`) end-to-end from `eval_nki_stmts` / `eval_mosaic_stmts` under `tile_hw_exact_ieee` across elementwise DAGs (including `TsBroadcastRow`), exact 2D transpose (`LrcTranspose`), exact 2D row-max (`LrcRowMaxExact`), and fused 2-stage exact pipelines (`compile_verified_tile_slice_exact_refinement`, `source_api_tile_nki_exact_refinement`, `source_api_tile_mosaic_exact_refinement`, `source_pipeline_fused_tile_refinement`, `source_pipeline_sibling_fused_tile_refinement`, `source_pipeline_exact_tile_slice_refinement`), with **zero hardware approximation premises** (`cta_premises art = []`) and **zero discarded intermediates** (`cta_discarded_bufs art = []`), under the caller buffer non-aliasing precondition (`hmsr_non_aliasing` inside `hbm_mem_state_rel`). On NKI, this holds unconditionally even under arbitrary fresh HBM contents `g_fresh` for write-only outputs (`EvalNkiHbmAlloc`), because every in-bounds cell `(r < rows, c < cols)` of each freshly allocated output is overwritten and unread buffers are preserved identically.
  - **Safety-only**: this is a safety refinement over completed tile runs (`eval_nki_stmts` / `eval_mosaic_stmts`); termination of the emitted tile AST is not separately proved.
  - Exact hardware laws (`tile_nki_hw_laws_exact_ieee`, `tile_mosaic_hw_laws_exact_ieee`, `tile_target_pass_hw_laws_exact_ieee`) are proved purely from integer IEEE-754 binary32 arithmetic with zero axioms.
  - **Negation asymmetry**: NKI exact mode fails closed on `TileUnaryNeg` (because NKI Beta 2 lowers negation via `x * (-1.0)`, which canonicalizes non-canonical NaN payloads), whereas TPU Mosaic exact mode supports native `MunNeg`.
- **Bounded mode (`pol_str = "bounded"`)**:
  - **What Rocq proves (`compile_verified_tile_slice_nki_refinement`, `compile_verified_tile_slice_mosaic_refinement`)**:
    1. **Path-sound scratchpad / PSUM / VMEM lifecycle safety**: universal all-paths SBUF/PSUM invariants, use-before-alloc / use-after-free exclusion (`emit_verified_nki_all_paths_live_sound`), and empty-PSUM exit on Trainium (`nki_all_paths_stmts`, `trn_lifecycle_inv`, `tile_program_alloc_sound_prop`) and universal all-paths VMEM/DMA invariants and idle-semaphore exit on TPU (`mosaic_all_paths_stmts`, `tpu_dma_inv`, `tile_program_alloc_sound_prop`, complemented by `lower_tile_program_to_mosaic_async_safe` for pipelined async DMA RAW/WAR/WAW non-interference).
    2. **Engine-port and geometry legality**: NKI engine-port legality (`nki_stmts_ports_legalb`), TPU MXU/VPU geometry legality (`mosaic_stmts_geom_okb`), and target-gated schedule invariants (disjoint `trn2@v0` LNC=2 SPMD slices `tile_trn2_lnc2_slice`, `trn2@v0` FP8 double-row split dot identity `trn2_double_row_split_dot`, and `pack_128` bijection `tile_pack_128_fwd` / `tile_pack_128_inv`).
    3. **Dead-intermediate & discarded-arg non-interference**: every discarded intermediate buffer in `cta_discarded_bufs` is proved disjoint from both `live_after_slice` (`dead_intermediates_okb`, `compile_verified_tile_slice_rejects_live_intermediate`) and `cta_arg_bufs` / `tp_hbm_decls` (`compile_verified_tile_slice_rejects_discarded_arg`).
    4. **HBM write-set containment & write-only allocation hygiene**: any HBM buffer outside `tp_written_hbm_names tp` is proved unmodified (`forall r c, tes_hbm tst1 nm r c = tes_hbm tst0 nm r c`), and on NKI freshly allocated write-only output buffers (`nki_hbm_alloc_names`) are never read (`tile_stmts_hbm_reads_disjointb`), while in-place read-write buffers remain kernel parameters.
    5. **Hardware-axiomatic backend codegen refinement**: every completed `eval_nki_stmts` / `eval_mosaic_stmts` execution refines `eval_tile_stmts hw st0_alloc (tp_body tp) st_t` (with `hbm_alloc_frame` on NKI and `st0_alloc = tst0` on Mosaic) with identical HBM state under explicit hardware-law hypotheses (`nki_hw_laws`, `mosaic_hw_laws`).
  - **Honest disclosure — compositional bounded proofs vs. `TileSliceCompiler.v` roofline slices**: `source_api_tile_contraction_bounded_refinement`, `source_api_tile_row_reduce_bounded_refinement`, and `source_api_tile_sdpa_bounded_refinement` cover the compositional path in `TileCompositionalLowering.v` (`lower_normalized_to_tile_certified` / `emit_online_sdpa_tile_program`), which is **not currently dispatched by `compile_verified_tile_slice` in `"bounded"` mode**. Even on that compositional path, what Rocq proves differs sharply between contractions and composite activation/attention chains:
    - For **contractions** (`source_api_tile_contraction_bounded_refinement` / `lower_normalized_contraction_bounded_refines`), Rocq proves non-vacuous, input-guarded (`contraction_chunks_guarded`) end-to-end source-to-backend `MmaEnvelope` numerical-error refinement (`contraction_chunks_mma_error_bound`, lifting into `floating_budget_equiv` and `hbm_mem_state_budget_rel` when combined with a source-side ideal error bound `src_err`) against `NormalizedStructured` (`eval_region_in_context`) under explicit per-chunk-length `trn_nc_matmul_bf16_conformance` / `tpu_mxu_bf16_conformance` hypotheses.
    - For **RowReduce** (`source_api_tile_row_reduce_bounded_refinement` / `lower_normalized_row_reduce_bounded_refines`) and **wired 3-stage Online SDPA** (`source_api_tile_sdpa_bounded_refinement` / `lower_normalized_online_sdpa_bounded_refines`), Rocq proves operational semantics and per-op/per-chunk hardware conformance (`trn_nc_matmul_bf16_conformance` / `tpu_mxu_bf16_conformance`, `trn_activation_conformance` / `tpu_vpu_conformance`), HBM write-set containment, and standalone constructive exact-rational `QArith` online-attention chunk-invariance (`online_sdpa_chunked_algebraic_invariance`, `q_signed_rescaled_rescale`, `q_signed_rescaled_block_add`, `online_sdpa_rescaled_signed_sum_error`) — **without directly comparing kernel output with source output** (no closed-form end-to-end IEEE-754 floating-point ULP error bound comparing kernel output against `NormalizedStructured` source output across composite `rsqrt`/`exp`/`recip` chains is proved).
    - For the high-throughput multi-stage roofline slice lowerers in `TileSliceCompiler.v` (actually dispatched by `compile_verified_tile_slice` in `"bounded"` mode), Rocq proves backend-only lowering (`TileKernelIR` -> NKI/Mosaic), path-sound scratchpad/PSUM/VMEM lifecycle safety, engine-port and MXU geometry legality, dead-intermediate and discarded-arg non-interference, and HBM write-set containment — they do **not** prove source-to-`TileKernelIR` equivalence against `NormalizedStructured` or formal ULP error bounds for LUT activations/BF16/FP8 contractions. Accordingly, `"bounded"` receipts honestly carry `assurance_label = "backend-proved"`, and end-to-end numerical accuracy of composite RowReduce/SDPA chains and `TileSliceCompiler.v` roofline slices is validated by the offline ISA simulators (`runtime/backend/neuron_nki.py`, `runtime/backend/mosaic_tpu.py`) and live hardware benchmarks, with every required hardware conformance premise recorded explicitly in `cta_premises`.

### Target coverage

- **AWS Trainium NKI (`trn1@v0`, `trn2@v0`)**: compiles all 4 leaf families (`Elemwise`, BF16/FP8 `Contraction`, `RowReduce` `RmsNorm` & `OnlineSoftmax`, and `AffineScan`) and multi-stage fused slices end-to-end via `tile.compile`.
- **Google TPU Mosaic (`tpu_v5e@v0`, `tpu_v6e@v0`)**: compiles 3 leaf families (`Elemwise` including Split-Half RoPE & AdamW, BF16 `Contraction` with 4-semaphore double-buffered async DMA, and `RowReduce` `RmsNorm` & `OnlineSoftmax`) plus multi-stage fused `[rmsnorm, gemm]`, `[add, rmsnorm, gemm]`, `[gemm, add, rmsnorm]`, `[bmm, softmax]`, 3-stage & 4-stage `[swiglu]`, `[lora]`, and K+V-overlapped online SDPA end-to-end via `tile.compile` (failing closed on FP8 MXU contractions and on `AffineScan`, which is Trainium-only).

### What remains outside Rocq's TCB

1. **Printed text-to-AST correspondence**: `NkiAtomicPrinter.v` prints NKI Python and `MosaicAtomicPrinter.v` prints Mosaic MLIR from the verified ASTs; the printed text string itself is not parsed back inside Rocq. It is independently translation-validated at runtime by the AST-to-manifest checkers and ISA simulators in `runtime/backend/neuron_nki.py` and `runtime/backend/mosaic_tpu.py`.
2. **Hardware instruction conformance premises**: Hardware behavioral assumptions — including `tile_hw_trn_conforms`, `tile_hw_tpu_conforms`, `trn_nc_matmul_bf16_conformance`, `tpu_mxu_bf16_conformance`, `MmaFp8Numerics` (`trn2_nc_matmul_fp8_conformance`), `TrnVectorActivation` (`trn_activation_conformance`), `TpuVpuApprox` (`tpu_vpu_conformance`), `nki_hw_laws`, `mosaic_hw_laws`, and `tile_target_pass_hw_laws` — are stated strictly as explicit theorem hypotheses, never as `Axiom` or `Parameter` declarations. Even in `"exact"` mode (where `cta_premises = []` indicates no *approximation* premises), target hardware is assumed to implement IEEE-754 binary32 arithmetic and TPU Mosaic broadcast `tpu.vpu_unary {op = "copy"}` bit-identically as modeled in `tile_hw_exact_ieee` / `EvalMosVpuUnary`, and the Mosaic MLIR frontend is assumed to parse emitted 12-decimal scientific scalar constants (`tile_scalar_mos_exact_okb`) back to the modeled binary32 bit pattern. HBM multi-dimensional slice flattening (`slices_2d_window_strided` with `hbm_row_strides_of_decls`) is proved injective for 1D, 2D, 3D `[B, M, N]`, and 4D `[B, H, M, N]` buffers (`slices_2d_window_strided_batch3d_injective`, `slices_2d_window_strided_batch4d_injective`), covering all emitted HBM buffer ranks.
3. **External downstream toolchains and runtimes**: The AWS Neuron Compiler (`neuronx-cc`), Google XLA / Pallas / Mosaic lowering, device drivers, and physical hardware execution remain outside Rocq's proof boundary.
4. **Receipt rule**: `"exact"` receipts record `assurance_label = "proved"` backed by `Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_exact_refinement` (end-to-end source-to-backend bit-exact IEEE-754 binary32 refinement, with `cta_premises = []`). `"bounded"` receipts record `assurance_label = "backend-proved"` backed by `Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_nki_refinement` (Trainium NKI) or `Kcert.Numerics.output.TileNativeRefinement.compile_verified_tile_slice_mosaic_refinement` (TPU Mosaic), honestly reflecting backend-only (`TileKernelIR`-to-NKI/Mosaic) refinement together with their explicit `cta_premises` list. Because all legacy unproved tile emitters are deleted, no unproved fallback path exists.

## The acceptance statement

`ci/check_assumptions.py` pins the SHA-256 hash of [SourceGuarantee.v](../src/spec/contract/SourceGuarantee.v) against `docs/protected_manifest.json` and requires `test/check_statement_assumptions.v` to audit `source_refines` and `source_numerical_refines` closed under the global context.
The current top-level guarantee is `source_refines` and `source_numerical_refines` (and `source_value_premised_numerical_refines`) together with the stated premises of each theorem.
Both statements are safety refinement implications over complete runs; completeness and termination for standard stages are proved separately via `admitted_source_family` in [BaselineSource.v](../src/spec/problem/BaselineSource.v), whereas `grid_stage_refines` in [GridSourceRefinement.v](../src/spec/problem/GridSourceRefinement.v) is safety-only without a termination proof because co-residency (P2) is excluded.
Note also that `floating_budget_equiv` ([FloatingNumericalBudget.v](../src/spec/ir/FloatingNumericalBudget.v)) at `budget = 0` identifies `+0.0` and `-0.0` (as well as NaN payloads), whereas exact `source_refines` distinguishes signed zeros.

## Integrity checks

`scripts/merge_gate.py` runs these checks in this order, records the time of each phase in `outputs/ci/merge_gate.json`, and stops at the first failure.
`--skip PHASE` omits one of the phases marked optional; the record then lists it and has `"complete": false`.
At the end, the gate checks that the proof sources, the proof objects, and the extracted core are byte-identical to those of the proof build.

| Phase | Check | What it examines | Limit | GitHub Actions (`workflow_dispatch`) |
| --- | --- | --- | --- | --- |
| `protected` | `ci/check_protected_paths.py` | Hashes of `src/spec`, `ci`, `src/emit`, `src/extract/public`, `runtime/launch`, and `runtime/backend` files | Pull requests can regenerate the manifest in `docs/` | Yes |
| `freeze` (optional, `--with-freeze`) | `ci/freeze_core.py` | Hashes of the frozen-core snapshot (`ci/core_snapshot.sha256`) | Pull requests can regenerate the snapshot | No |
| `admitted` (optional) | `ci/check_admitted.py` | `Admitted` commands and `admit` tactics in library sources, lexed with comments and strings removed | It matches tokens in sentences, not a parse; the strict audit independently rejects an admitted proof under a listed statement | Yes |
| `layers` (optional) | `ci/check_layers.py` | Upward layer imports against `ci/layer_allowlist.txt` | It reads `Require` lines | Yes |
| `hygiene` (optional) | `ci/check_public_hygiene.py` | Scans tracked files for internal hostnames, local filesystem paths, personal usernames, GPU UUIDs, and `.log` files | Pattern-based scan | Yes |
| `extraction` (optional) | `ci/check_extraction.py` | Extraction directives against an allow-list | It matches three directive forms | Yes |
| `declarations` (optional) | `ci/hardware_axioms.py --declarations-only` | `Axiom`, `Parameter`, `Conjecture`, and `Declare Instance` declarations with any locality prefix, and `Hypothesis`, `Variable`, and `Context` outside a section | It matches sentences, not a parse; `Print Assumptions` on listed statements remains the main check | Yes |
| `proof` | `scripts/proof_cache.py build` | The complete proof target, including the extraction | Shared content-addressed cache ([cache](MERGE_GATE_CACHE.md)) | No |
| `audit` | `ci/check_assumptions.py` | Strict closure, numerical dependency sets, and the hardware hypothesis policy (`ci/hardware_axioms.py`) | It audits listed statements, not all theorems | No |
| `public_native` (optional) | `src/extract/build_public.py --backend native` | Builds the shipped compiler `outputs/public-native/source_core` from the extraction of the proof build | It builds; it does not run the compiler | No |

The manual `workflow_dispatch` workflow (`.github/workflows/ci.yml`) also runs `pytest test/local`, without the tests that need a proof compiler, an OCaml compiler, or a GPU.

## Known gaps

| Gap | Effect |
| --- | --- |
| The satisfiability of the TF32 hypotheses is not proved | The premises could become vacuous without a CI signal |
| The PTX check matches fma by type, not by count, and the SASS is not checked | Contraction of an FP32 multiply and add in a kernel that also has a source FP32 fma, or by `ptxas`, is prevented only by the flags (`--fmad=false`) |
| The tested `mlir-opt`, `ptxas` and `cuobjdump` hashes come from the pins or from one recorded host | By default a build with other tools succeeds and labels them `untested` in the receipt; a recorded hash is trusted as named. Strict mode refuses untested tools |
| The merge gate is local and not required; the manifest certifies itself | Unchecked changes to trusted files can merge |
| Certificate arithmetic is manual Python | A transcription error can weaken a label silently |
| The step from the async epoch machine to device values is a premise, not a theorem | Accepting a staged protocol says something about a device's shared-memory reads only under `ptx_epoch_bridge` and P1 to P6. |
| Multi-GPU local payload arithmetic in `MsRawLocal` and legacy shadow manifests | In Phase 7, all multi-GPU cross-GPU `.sys` release/acquire, `SettleCta`/`SettleGrid`, `fence.proxy.async`, and exit-bracket primitives serialize exclusively through the ~90 LOC core serializer in `CollectiveSyncAtoms.v` (350 LOC total with manifest extractor & proofs). For the 9 new `CollectiveIrPrinter.v` emitters, `sync_manifest_json` is extracted directly from the actual emitted `list mlir_stmt` AST (while `extract_sync_manifest_lower_ckir_exact` proves manifest correspondence for the abstract `lower_ckir_to_stmts` lowering); for the 13 migrated Phase 5/6 kernels, all `.sys`/barrier/proxy-fence strings route through `CollectiveSyncAtoms` helpers while their `*_sync_manifest_json` definitions are companion sync-skeleton ASTs. In all 22 kernels, `runtime/backend/verify_emitted_sync.py` independently parses per-`.entry` PTX with lexical `{}` label scoping and universal CFG dataflow (+ optional SASS) to translation-validate sync counts, ordering, and zero rogue `.gpu`/`.cta` ops. Local payload arithmetic inside `MsRawLocal` remains trusted printer text. |
