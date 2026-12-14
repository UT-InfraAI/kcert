# Hopper TF32 wgmma: machine and envelope premise

Status: model, proofs, a CPU cross-check against CuTe, and live Hopper device evidence ([record](validation/h100_device_premises/README.md)).

The definitions are in:

- [WgmmaTf32Contraction.v](../src/spec/machine/WgmmaTf32Contraction.v): layouts, descriptors and the tile machine;
- [WgmmaTf32Numerics.v](../src/spec/target/WgmmaTf32Numerics.v): the envelope premise and the documented-derived parameters.

The proofs are in [WgmmaLayout.v](../src/analyses/wgmma/WgmmaLayout.v) and [WgmmaTf32Output.v](../src/analyses/wgmma/WgmmaTf32Output.v).
The [validation record](validation/wgmma_tf32_model/README.md) quotes the PTX ISA wording and reports the CuTe cross-check.

## The instruction

```text
wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32  d, a-desc, b-desc, scale-d, imm-scale-a, imm-scale-b;
```

`N` is a multiple of 8 from 8 to 256.
A warpgroup of 128 threads computes `D = A*B + D` for a 64 x N tile with K = 8.
Each thread holds `N/2` FP32 accumulator registers.
TF32 has no transpose, so A (64 x 8) and B (N x 8) are K-major in shared memory.
The machine uses the SS form, with both operands in shared memory; the register layout of A for the RS form is defined and proved, but the machine does not use it.

## The model

### Layouts

| Definition | Map |
| --- | --- |
| `wg_d_row t i`, `wg_d_col t i` | `D[16*(t/32) + (t mod 32)/4 + 8*((i/2) mod 2)][8*(i/4) + 2*(t mod 4) + i mod 2]` |
| `wg_a_row t i`, `wg_a_col t i` | `A[16*(t/32) + (t mod 32)/4 + 8*(i mod 2)][t mod 4 + 4*(i/2)]` |
| `wg_descriptor_encode`, `wg_descriptor_decode` | the 64-bit descriptor: start, LBO and SBO in 16-byte units, base offset, swizzle code |
| `wg_xor_swizzle B x` | `x XOR (((x / 128) mod 2^B) * 16)`, that is `Swizzle<B,4,3>` on byte addresses |
| `wg_k_address d r k` | the byte address of element `(r, k)` of a K-major operand, `r` its row (`m` of A, `n` of B) and `k < 8` |

With `S = 16*start`, and SBO and LBO in bytes, the address of `(r, k)` is:

| Mode | Address |
| --- | --- |
| No swizzle | `S + (r/8)*SBO + (r mod 8)*16 + (k/4)*LBO + (k mod 4)*4` |
| 32, 64, 128 bytes (row width `W`) | `Swizzle<B,4,3>(S + (r/8)*SBO + (r mod 8)*W + 4*k)` with `B = 1, 2, 3` |

`wg_descriptor_validb d R` states the constraints under which the proofs hold:

- every field is in range and the base offset is 0;
- `R` is a positive multiple of 8;
- without swizzle, the `2*(R/8)` core matrices of 128 bytes are pairwise disjoint;
- with a swizzle, the start is 32-byte aligned, the row line of the start is aligned to the repeating pattern of `8*W` bytes, and with several 8-row groups SBO is a positive multiple of `8*W`. Each 8-row group is then one swizzle atom that starts at a pattern boundary, the case in which the PTX ISA sets base offset 0;
- the footprint ends below `2^18`, the reach of `matrix-descriptor-encode`.

The constraints are conservative.
They accept every descriptor that CuTe's `make_gmma_desc<Major::K>` builds for the canonical TF32 atoms.
They exclude nonzero base offsets, whose semantics the PTX ISA gives only as a formula for the field.

### The machine

The machine models a persistent TN GEMM `D[m][n] = sum_k A[m][k]*B[n][k]` in the style of [Tf32MmaContraction.v](../src/spec/machine/Tf32MmaContraction.v):

- the output is cut into tiles of 64 rows by `NT` columns; block `bid` of `G` runs tiles `bid, bid+G, ...` with one warpgroup;
- every operand is rounded with `tf32-rna/v1`, and operands outside the matrix are staged as `+0`;
- K is a positive multiple of 8 of at most 16384, that is at most 2048 chained instructions;
- a block-uniform guard requires each raw operand word of the tile to be below `2^56` in magnitude and to round to a zero or normal TF32 word. Then each output is the result of `K/8` chained instructions from `+0`. Instruction `st` reads the image of step `st` at the descriptor addresses that the plan gives for that tile and step;
- otherwise each output is the declared source chain: K FP32 FMAs in source order.

`wg_staged` is the only requirement on staging: the image of each step holds the staged operand words at the descriptor addresses.
How the image is written (TMA, `cp.async` or plain stores), the mbarriers and pipeline stages, `fence.proxy.async`, `wgmma.fence`, `wgmma.commit_group` and `wgmma.wait_group` are printer details inside the external correspondence boundary.
This is how `Tf32MmaContraction` treats staging.
The TMA-staged GEMM kernel keeps this premise: TMA copies raw FP32 words, and a shared-memory pass rounds them with `tf32-rna/v1` before `wgmma` reads them, so the instruction still reads rounded zero-or-normal words (`source_api_tf32_wgmma_tma_staging`). Feeding unrounded words to `wgmma` would need a new hypothesis about the hardware's TF32 conversion and is not done.
A first instruction with `scale-d` false is modeled as the seed `+0`.

## The envelope premise

The PTX ISA states only:

> Accumulation of the intermediate values is performed with at least single precision. The accumulation order, rounding, and handling of subnormal inputs are unspecified.

It also states that TF32 inputs have their 13 low bits truncated; the model's operands are TF32 words, so the truncation does not change them.

One scalar output is a K = 8 dot with a seed, the same `mma_tf32_dot` as one output of `mma.sync` m16n8k8.
The premise reuses the decoder, the norm and the parametric envelope of [Tf32Numerics.v](../src/spec/target/Tf32Numerics.v):

```coq
Definition wgmma_tf32_guardb parameters input :=
  mma_tf32_guardb parameters input && wgmma_tf32_operandsb input.
Definition wgmma_tf32_numerical_conformance parameters (native:mma_tf32_dot->Z->Prop) : Prop :=
  forall input actual,wgmma_tf32_guardb parameters input=true -> native input actual ->
    mma_tf32_output_envelope parameters input actual.
```

The extra guard `wgmma_tf32_operandsb` admits only zero or normal A and B operands.
Subnormal handling is unspecified, and a flushed subnormal operand could lose a product as large as `2^2`, which no absolute noise term covers.
A subnormal seed or intermediate is within `2^-126` of zero, one noise term, so it stays admitted.

`wgmma_tf32_restricted_conformance` shows that the premise restricted to zero-or-normal operands is an instance of `mma_tf32_numerical_conformance`.
The chain theory of `Tf32Numerics` and [Tf32MmaChain.v](../src/analyses/tf32mma/Tf32MmaChain.v) therefore applies unchanged.

### Documented-derived parameters (validated on Hopper hardware)

| Parameter | Value | Reason |
| --- | --- | --- |
| Inner dimension | 8 | K of m64nNk8 |
| Denominator | `2^23` | One allowance bounds one rounding of a value of at most the running norm in any direction, including truncation: the PTX ISA fixes no rounding mode, only "at least single precision" |
| Absolute noise | `2^172` units (`2^-126`) | One flushed subnormal seed, intermediate or tiny product per allowance |
| Allowances | 20 | See below |
| Maximum | `(2^24 - 1) * 2^402` units | Largest finite FP32 magnitude, as for the A100 |

The allowance count assumes no order:

- any order of binary FP32 additions of the nine values (eight products and the seed) rounds 8 times. Each partial sum is at most the norm plus the error so far, which is what one allowance covers;
- a fused multi-term adder that aligns all nine addends to the largest exponent, truncates each addend once and rounds the sum once needs 9 + 1 = 10 allowances;
- the margin doubles the larger count: 20.

These parameters are **documented-derived**: they follow from the wording above, not from measurements.
`h100_wgmma_tf32_documented_conformance` names the premise for these parameters.

### Device evidence

[check_h100_wgmma_tf32_envelope.py](../test/native/check_h100_wgmma_tf32_envelope.py) issues `wgmma.mma_async.sync.aligned.m64n128k8.f32.tf32.tf32` with the shared-memory layout and descriptors of the printer ([WgmmaGemmPlan.v](../src/analyses/wgmma/WgmmaGemmPlan.v)).
It checks each scalar output against the exact rational dot.
The inputs are those of the TF32 `mma.sync` probe at 64 x 128: the fragment basis, signed zeros, subnormal products and seeds, alignment and cancellation, exponent spreads 0 to 40, and subnormal operands with large partners.

- **Envelope:** two seeds and a CUDA 13.0 build, with scale-d true and false, give 107,176,960 guarded outputs with **0 violations**. The largest error is **10.5%** of the budget, and no output needs more than 3 of the 20 allowances.
- **Layout and descriptors:** the outputs of the exactly representable tiles are bitwise exact, so the device agrees with the fragment layout, the swizzle and the descriptors.
- **scale-d false:** the instruction ignores the accumulator.
- **Low operand bits:** the instruction ignores the 13 low bits of each operand.
- **Subnormal A or B operands** (outside the guard, information only): they are not flushed, but up to 0.06% of their outputs exceed the envelope of the exact dot, by up to 29 times. TF32 `mma.sync` behaves the same way, on the H100 and on the A100. The zero-or-normal restriction of `wgmma_tf32_guardb` is therefore necessary, and the measurements support it.

The parameters stay as derived: the measured worst case is about a tenth of the budget.

## What is proved

| Theorem | Statement |
| --- | --- |
| `wg_d_owned_once`, `wg_d_fragment_injective`, `wg_d_fragment_in_tile` | The D map is a bijection from the `128 * N/2` thread registers onto the 64 x N tile; each output has exactly one owner |
| `wg_a_owned_once` | The same for the A register fragment (64 x 8, four registers) |
| `wg_xor_swizzle_involutive`, `wg_xor_swizzle_atom_bijective` | The swizzle is an involution and a bijection of each `128*2^B`-byte atom |
| `wg_xor_swizzle_line`, `wg_xor_swizzle_row`, `wg_xor_swizzle_chunk` | It keeps the row line, the 128-byte row and each 16-byte chunk |
| `wg_k_address_injective` | Under `wg_descriptor_validb d R`, distinct elements of an `R x 8` operand have distinct addresses, in every mode |
| `wg_k_address_bounds` | Every address is 4-byte aligned and lies in `[wg_footprint_low d, wg_footprint_high d R)`, which ends below `2^18` |
| `wg_descriptor_decode_encode`, `wg_field_encode_exact` | Decoding an encoded descriptor gives its fields back; the field encoding keeps a 16-byte aligned address below `2^18` |
| `wg_staging_exists` | A plan of valid descriptors has images that satisfy `wg_staged` |
| `wgmma_tf32_chain_error` | The analogue of `mma_tf32_chain_error`: a chain of guarded conforming instructions stays within `length steps * allowances` allowances of the exact ideal over the complete norm |
| `wgmma_documented_admissible` | The documented-derived parameters are admissible for the A100 chain limits: eight products and headroom for 576 instructions over a norm of `2^423` units |
| `wgmma_documented_machine_admissible` | They are admissible for the machine: headroom for `wg_chain_limit` = 2048 instructions (K up to 16384, the limit of `wg_shape_validb`) over a norm of `wg_norm_limit` = `2^424` units. Every machine theorem takes `wg_profile_admissible params` |
| `wg_guarded_output_error_at` | Under the guard, a chained output is finite and within `tc_budget params (K/8 * allowances) norm` of the exact dot of the rounded operands |
| `wg_tile_values_related_at`, `wg_initial_run_outputs_related_at` | Every published value is that bound or, when the guard fails, the source word |
| `wg_tile_output_once`, `wg_tile_output_complete` | A tile publishes each in-range output once, from one thread register |

With the documented parameters, `K = 4096` gives at most 10,240 allowances, a relative bound of about `1.2e-3` of the norm; `K = 8192` (KernelBench L1-002) gives 20,480, about `2.4e-3`; the limit `K = 16384` gives 40,960, about `4.9e-3`.

## Trust boundary

The premise is a hardware hypothesis like the A100 TF32 envelope, tracked by `ci/hardware_axioms.py` under the profile `h100@v0`.
It is a definition, never an axiom; every theorem that uses it states it.
The layouts transcribe the PTX ISA and agree with CuTe on every tested case; the device probe's exact tiles confirm the printer's descriptors and layout on h100-host.
