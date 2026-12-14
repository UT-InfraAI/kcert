# FP8 wgmma envelope validation

`spec/target/MmaFp8Numerics.v` and `spec/profiles/h100_v0/MmaFp8Numerics.v`
state the numerical envelope of
`wgmma.mma_async.sync.aligned.m64n8k32.f32.{e4m3,e5m2}.{e4m3,e5m2}` on h100@v0.
Products of the FP8 operands and the FP32 accumulator are measured in units of
2^-149, and the guarded error is

    mma_error = accumulation_error_budget 34 (2^13) (2^23) norm   (about 4.15e-3 * norm)

where `norm` is |seed| + Σ|products|. The constants come from a GH200 sweep
(`test/native/fp8_mma_envelope.cu`, `test/native/check_fp8_mma_envelope.py`),
not from documentation.

## What the hardware does

The `--measure --dump` runs (8 runs: 4 operand pairs × 2 seeds) show a
reduced-precision accumulator:

* Catastrophic-cancellation tiles err only toward zero: dropped bits are
  truncated, not rounded.
* Truncation-pileup tiles (one large product and 31 same-sign products 2^-s
  smaller) are exact for s ≤ 9 and lose bits from s = 10 on. The loss saturates at
  31 × 0.9375 × 2^-13 of the largest term: every term other than the largest
  loses less than 2^-13 of the largest term's binade.
* The worst error over the absolute norm is 3.300e-3 (2^-8.24), reached by the
  pileup tiles for every operand pair. Random uniform, subnormal and
  mixed-exponent tiles stay at or below about 1.5e-3.

With 32 products and the seed, that model bounds the error by 32 × 2^-13 ≈
3.9e-3 of the norm. The envelope's 34 allowances of 2^-13 (one per product, the
seed and the store) give about 4.15e-3. The absolute term allows an FP32
minimum-normal amount (2^23 units) per step for flushed subnormal accumulators.

## Results

`results.json` records every run with its source, checker and library hashes:

* **check:** 16 runs (4 operand pairs × seeds 1549–1552, `--repeats 4`), 2,760,704
  guarded results, **0 failures**, every family covered.
* **tight_control:** the same inputs with a denominator of 2^14 fail (296
  E4M3 and 72 E5M2 violations, all in the truncation-pileup family). The sweep
  can tell a too-tight envelope apart.
* **measurement:** per-family error ratios of the measure runs.

Reproduce on an sm_90a device:

    python3 test/native/check_fp8_mma_envelope.py --kind e4m3 --repeats 4 --seed 1549 \
      --denominator-log2 13 --allowances 34 --flush-noise-log2 23 --output out
