# MMA envelopes on edge operands

[run.py](run.py) tests `mma_numerical_conformance` ([MmaEnvelope.v](../../../src/spec/target/MmaEnvelope.v)): every output whose input passes `mma_guardb` must be within `mma_error` of the exact result.

## A100: subnormal operands violate the BF16 envelope
When this ran, `a100_mma_bf16_numerical_conformance` admitted every finite BF16 operand, and the A100 refuted it. The premise now covers zero-or-normal operands only. Run on 2026-12-08 on an A100 80GB PCIe (driver 580.178.04, CUDA 12.3 `nvcc`), full record in [a100.json](a100.json):

| Family | Guarded outputs | Violations | Worst error / budget |
| --- | --- | --- | --- |
| `mirror_1026`: subnormal and tiny operands times large partners | 33,554,432 | 43,279 | 10.85 |
| `one_subnormal_term`: one nonzero product | 33,554,432 | 0 | 0.00 |
| `mixed`: subnormal and normal products of similar size | 33,423,780 | 134 | 6.55 |
| `cancellation`: large products that cancel | 33,434,456 | 145 | 2.67 |
| `pileup`: one subnormal times a large partner, 15 smaller products | 33,398,199 | 3,637,560 | 28.23 |
| `seed_pileup`: the same with a dominant seed | 32,759,888 | 135,614 | 5.57 |
| `edge_of_range`: smallest and largest exponents | 17,395,971 | 0 | 0.05 |
| `uniform_words`: uniform random exponents | 33,080,428 | 8 | 3.79 |

- **Normal operands hold:** 70,871,936 guarded outputs with no subnormal operand, 0 violations, at most 49.4% of the budget. None of these dots has a zero operand.
- **Zero operands hold:** a later run ([a100-zeros.json](a100-zeros.json)) mixes normal products with zeros on either side, many of them opposite a large partner. 33,403,614 guarded outputs, 0 violations, at most 27.2% of the budget.
- **Likely cause:** the results fit a unit that aligns a subnormal operand as if it were normal, so a small subnormal product pushes the low bits of the other products out. This is an inference from the outputs.
- **Partner size:** the smallest partner of a subnormal operand seen in a violating output is 2^26. This is an observation, not a bound.
- **Positive control:** TF32 `mma.sync` under the unrestricted (subnormal-admitting) premise shows 1,389,213 violations in 64,094,931 outputs, and 0 in 19,815,102 without subnormal operands.
- **Cross-checks:** 4,096 BF16 outputs were decided again in exact integers, with no disagreement. The older probe (`test/native/bf16_mma_envelope.cu`) returned the same words for the worst case of each violating family.

The earlier sweep ([bf16_mma](../bf16_mma/README.md)) missed this because its 12 subnormal tiles give every product of a dot the same exponents.

**Fix:** the premise uses `bf16_mma_normal_spec`, and `contraction.bf16_mma_gemm` on `a100@v0` gives no budget to an input with a subnormal operand. `Session.validate_caller` and `Session.output_budgets` refuse it. The constants, the kernel text and the parallel BF16 passes are unchanged. [run.py](run.py) still tests the wider operand class. The `h100@v0` BF16 premise was changed the same way afterwards (see below).

## GH200: subnormal operands violate the BF16 and FP8 envelopes
Run on 2026-12-08 on a GH200 120GB (driver 615.71.09), full record in [gh200.json](gh200.json). The premise names in the table are as they stood for this run.

**BF16 fix:** `h100_wgmma_bf16_numerical_conformance` now uses `bf16_mma_normal_spec`, as on the A100, and `contraction.bf16_mma_gemm` on `h100@v0` refuses an input with a subnormal operand.

| Instruction | Guarded outputs | Violations | Worst error / budget | Same, no subnormal operand |
| --- | --- | --- | --- | --- |
| BF16 `wgmma` (`h100_wgmma_bf16_numerical_conformance`) | 125,285,190 | 1,532,246 | 28.23 | 0 violations in 35,362,888, at most 0.26 |
| E4M3 `wgmma` (`h100_wgmma_e4m3_numerical_conformance`) | 133,692,965 | 1,780,447 | 5.46 | 0 in 26,829,973, at most 0.84 |
| E5M2 `wgmma` (`h100_wgmma_e5m2_numerical_conformance`) | 133,693,759 | 260,089 | 2.87 | 0 in 28,673,067, at most 0.72 |
| E4M3 x E5M2 `wgmma` (no premise) | 133,693,061 | 1,646,275 | 5.49 | 0 in 28,261,889, at most 0.78 |
| E5M2 x E4M3 `wgmma` (no premise) | 133,693,451 | 1,663,654 | 5.40 | 0 in 28,370,471, at most 0.78 |
| BF16 `mma.sync` (no `h100@v0` premise) | 250,624,051 | 3,167,560 | 28.22 | 0 in 70,835,521, at most 0.26 |
| TF32 `mma.sync`, unrestricted premise (positive control) | 64,121,115 | 1,303,501 | 185.83 | 0 in 19,859,679, at most 0.25 |

- **FP8:** the violations are in `pileup`, and for every pair except E5M2 x E5M2 also in `seed_pileup`. The other families, `uniform_words` and `mirror_1026` included, have none.
- **BF16 `wgmma`:** the violations are in `mirror_1026`, `mixed`, `pileup`, `seed_pileup` and `uniform_words`.
- **Zero operands hold:** the "no subnormal operand" dots above have only normal operands. The `zeros` family of the second run ([gh200-model.json](gh200-model.json)) mixes normal products with zeros: 0 violations for every instruction. BF16 `wgmma`: 8,348,760 outputs, at most 15.3% of the budget. E4M3 and E5M2: 8,388,608 each, at most 34.8% and 35.0%.
- **Repeatable:** the second run, on another GPU, gives the same worst errors to within 2% for BF16 `wgmma` (27.8), E4M3 (5.46) and E5M2 (2.87). BF16 `wgmma` also shows one violation in `cancellation` there (1.09).

### Device model
[model.py](model.py) predicts all 56 worst-case words in the GH200 record, bit for bit:
1. `E` is the largest nominal exponent of the nonzero terms (the products and the seed). A subnormal operand counts as exponent 1 and is not normalized, so its product can be far below `2^E`.
2. Each term is cut toward zero to a multiple of `2^(E-G)`.
3. The sum is cut to `P` significant bits.

`G = 13`, `P = 14` for FP8, and `G = 25`, `P = 24` for BF16 and TF32. If the model holds for every input, the error is below `(K+1) 2^(E-G)` plus the last cut. With normal operands `2^E` is at most the norm. With one subnormal operand it can be 8 times the norm for E4M3, 4 times for E5M2 and 128 times for BF16. With two it can be 64 times for E4M3 and 16 times for E5M2, but then no product is cut.

**Checked on every output.** A second run on 2026-12-08, on another GH200 with the same driver ([gh200-model.json](gh200-model.json)), compared the model with the device in all families:

| Instruction | Words compared | Different words | Outputs over the model's error bound |
| --- | --- | --- | --- |
| BF16 `wgmma` | 55,599,319 | 0 | 0 |
| E4M3 `wgmma` | 75,154,121 | 0 | 0 |
| E5M2 `wgmma` | 75,153,607 | 0 | 0 |
| E4M3 x E5M2 `wgmma` | 75,158,436 | 0 | 0 |
| E5M2 x E4M3 `wgmma` | 75,155,979 | 0 | 0 |
| BF16 `mma.sync` | 111,083,544 | 0 | 0 |
| TF32 `mma.sync` | 28,265,454 | 0 | 0 |

Words are not compared where the cut sum is nonzero and below 2^-126. The bound is also checked on those. The model does not cover such results: for one recorded TF32 word the device returns 2^-149 where `model.py` expects 0, so the script predicts 62 of the 63 words in this record.

**Worst case under the model (paper proof over all inputs, not in Rocq).** Ignoring errors below 2^-126:
- The product that sets `E` is never cut, because all its bits lie above `2^(E-G)`. Each of the other `K` terms loses less than `2^(E-G)`, and at most its own size.
- If that product has one subnormal operand, it is at least `2^(E-f)` for a format with `f` fraction bits. When the last cut does nothing, the error is therefore below `K / (K + 2^(G-f))` of the norm. The last cut only matters when the sum is large, and then the error is within today's budget. So is the case where the seed sets `E`.
- If both operands are subnormal, every FP8 product is kept whole and only the seed can be cut, which costs less than the case above. For BF16 and TF32 such a dot is below 2^-126.

| Format | Error / norm, upper bound | Same, over today's budget | Largest seen on the device |
| --- | --- | --- | --- |
| E4M3 | 1/33 | 7.29 | 6.64 |
| E5M2 | 1/65 | 3.70 | 3.14 |
| BF16 | 2^-14 | 28.5 | 28.23 |
| TF32 | 2^-12 | 205 | 185.83 |

The two FP8 device values come from inputs found by search on the model. The expected words were computed before the run, and the GH200 returned exactly those ([gh200-worst.json](gh200-worst.json), [worst.py](worst.py)). They are above the 5.46 and 2.87 of the first run, so an allowance fitted to that run would have been wrong.

**Limits.** The model is a fit to device outputs, not documented behaviour, and it was not tested on an H100. The A100 differs: the same model with `G = 24` is close but does not hold there.

**FP8 fix (option C).** `h100_wgmma_e4m3_numerical_conformance` and `h100_wgmma_e5m2_numerical_conformance` now state `fp8_mma_numerical_conformance` ([MmaFp8Numerics.v](../../../src/spec/target/MmaFp8Numerics.v)): the error is within 34 allowances of 2^-13 of `max(norm, 2^E)`, with `2^E` as in the model above, and within 34 allowances of 2^-10 (E4M3) or 2^-11 (E5M2) of the norm. The first bound covers the model's `(K+1) 2^(E-G)` plus the last cut; the second is above the paper bound of 1/33 and 1/65. The guard is unchanged, and so is the budget of a dot with zero or normal operands. This is an error bound, not the device model. [c_ratio.py](c_ratio.py) gives the ratio to the new bound of every recorded FP8 worst word: at most 0.726 in [gh200.json](gh200.json) and [gh200-model.json](gh200-model.json), and 0.853 (E4M3) and 0.796 (E5M2) for the searched inputs of [gh200-worst.json](gh200-worst.json). `run.py` reports it per family as `option_c`.

**Live device run on a GH200 (2026-12-08).** This is a run of the instruction on the device, separate from the offline `c_ratio.py` check of recorded words above. `run.py` at scale 16 with the `option_c` check, nine families, on a third GH200 (UUID `GPU-REDACTED`, driver 615.71.09), with the same cubin as the runs above. Full record in [gh200-option-c.json](gh200-option-c.json).

| Format | Guarded outputs (9 families) | Violations of the new bound | Largest ratio to the new bound | Violations of the old norm bound |
| --- | --- | --- | --- | --- |
| E4M3 | 300,941,688 | 0 | 0.8355 (`pileup`) | 3,650,533 (`pileup` 3,544,338, `seed_pileup` 106,194, `mixed` 1) |
| E5M2 | 300,939,198 | 0 | 0.7326 (`pileup`) | 508,086 (`pileup`) |

All old-bound violations have a subnormal operand (0 in the dots with zero or normal operands). The `option_c` ratios are screened in binary64, like the other ratios of `run.py`. The exact recheck in `run.py` applies to the old bound.

PCIe/SXM H100 coverage remains open (the Hopper records here were measured on a GH200). [a100.json](a100.json) and [gh200.json](gh200.json) were produced by the initial `run.py` sweep, and the remaining records by the updated script.

```bash
nvcc -cubin -arch=sm_80 -std=c++17 litmus.cu -o litmus.cubin              # A100
nvcc -cubin -arch=sm_90a -std=c++17 -DHOPPER litmus.cu -o litmus.cubin    # GH200
python run.py litmus.cubin GPU_LOCK_FILE out.json --scale 8               # "-" for no lock; needs torch
python run.py litmus.cubin GPU_LOCK_FILE zeros.json --scale 8 --families zeros
python worst.py litmus.cubin GPU_LOCK_FILE worst.json                      # GH200
```
