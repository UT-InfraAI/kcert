# H100 premises on a second device

The first H100 that validated the `h100@v0` premises in the [main record](../README.md) was replaced with a second physical GPU of the same SKU, so two premises were re-run there with the first device's binaries and default coverage to confirm they hold across more than one H100.

| Item | Value |
| --- | --- |
| Device | NVIDIA H100 80GB HBM3 (SXM), UUID `GPU-REDACTED`, VBIOS 96.00.DA.00.0C, max SM clock 1,980 MHz ([nvidia-smi -q](nvidia-smi-q.txt.gz)) |
| Driver | 580.196.07 |
| Binaries | the main record's builds, made on a100-host with the pinned CUDA 12.3.107 `nvcc`: TF32 `wgmma` probe library `ac74170c…`, `device_sweep` `897cc465…` ([hashes](binaries.sha256)) |
| Scripts | main at `a150560c` ([commit](main-commit.txt)): `test/native/check_h100_wgmma_tf32_envelope.py --prebuilt`, `study/compiler_requests/fp32-hw-approx/run_sweep.sh` and `summarize.py` |
| Lock | `/tmp/kdv-h100-gpu0.lock` around each device phase or chunk |

## Results

| Premise | This device | First device | Coverage |
| --- | --- | --- | --- |
| `h100_wgmma_tf32_documented_conformance` ([report](wgmma-tf32-report.json.gz)) | **0 violations**, worst error 0.1029 of the envelope; allowances needed 0: 6,495,990, 1: 24,437,126, 2: 49,027, 3: 1 | the same counts, the same histogram and the same worst ratio (seed 20261025) | default coverage: seed 20261025, 2,048 random and 64 subnormal tiles; 3,782 admitted tiles, 30,982,144 outputs, 245,760 exact-case outputs all bitwise exact |
| `ex2.approx.f32` of `h100_fp32_approx_instructions_conformance` ([summary](ex2-summary.json), [chunks](ex2.jsonl)) | **0 violations** over all 2^32 words; worst 0.865 of the declared bound (input `0x3f88005d`) | the same maximum ratio | all 2^32 words in 16 chunks |

The subnormal-operand diagnostics of the `wgmma` probe (outside the guard) also match the first device: 4,407,296
outputs, 1,277 outside both envelopes, worst 29.13 times the exact-dot envelope. As on the first device, the
zero-or-normal restriction of the guard is what keeps the premise true.

These are finite observations on one more device, not a proof; the premises stay hypotheses.

```sh
python3 -I test/native/check_h100_wgmma_tf32_envelope.py --prebuilt BUILD_WGMMA --lock /tmp/kdv-h100-gpu0.lock --output OUT
KDSL_SWEEP_DEVICES=0 KDSL_SWEEP_LOCK=/tmp/kdv-h100-gpu0.lock \
  bash study/compiler_requests/fp32-hw-approx/run_sweep.sh ./device_sweep OUT ex2
python3 -I study/compiler_requests/fp32-hw-approx/summarize.py OUT OUT/summary.json
```
