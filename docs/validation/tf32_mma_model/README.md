# TF32 MMA model validation

This record keeps the native evidence for the [TF32 envelope](../../A100_TF32_MMA_NUMERICAL_ENVELOPE.md).

| File | Content |
| --- | --- |
| `native-probe.json.gz` | Report of `test/native/check_a100_mma_tf32_envelope.py`: conversion sweep, low-bit check, 4,143 accepted tiles and 7 rejected tiles |
| `native-probe.sass.gz` | SASS of the probe library, with `HMMA.1688.F32.TF32` |

## Result

- `cvt.rna.tf32.f32` agrees with `tf32-rna/v1` on every non-NaN FP32 word. For NaN words it only clears the 13 low bits.
- The instruction ignores the 13 low bits of each operand register.
- 530,304 scalar outputs satisfy the envelope. The largest error is 32.4% of its budget.
- 2,048 outputs of exactly representable tiles are bitwise exact.

## Identities

- Device: NVIDIA A100 80GB PCIe, UUID `a473e021-97fb-64b8-74ba-471825808bed`, driver 580.178.04, physical GPU 1.
- CUDA 12.3.107 (`nvcc -O2 -arch=sm_80`).
- Probe library SHA-256 `892bf2adb0f29db8810e2cca941e3ca5f93c3a4703996311bdfcca78d465012f`.
- SASS SHA-256 `0f9e2c640ca210520770b14a24abbb96e924101b9fd8778b73a446777a42ee2f`.
- The report lists the SHA-256 of each source file, including the Rocq definitions.

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 python3 test/native/check_a100_mma_tf32_envelope.py \
  --nvcc <cuda-toolkit>/bin/nvcc --random-tiles 4096 \
  --lock /tmp/kdv-a100-gpu1-timing.lock --output OUT
make mma-tf32-numerical-regression
```

The lock is held only around the device phases.
