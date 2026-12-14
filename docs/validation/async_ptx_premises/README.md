# Litmus for the PTX synchronisation premises

Device tests for the premises P1, P2, P3b, P4 and P5 in [TRUST_BOUNDARY.md](../../TRUST_BOUNDARY.md). A run with no violation is evidence, not proof; the trust-boundary table gives the scope of each premise.

Run on 2026-12-07 on an A100 80GB PCIe and a GH200 120GB (`nvcc` and `ptxas` 12.3). Full results: [a100.json](a100.json), [gh200.json](gh200.json).

| Premise | Test | A100 | GH200 |
|---|---|---|---|
| P1 ordering | Random warp sets on one or two random barrier ids; reads across the barrier | 0 violations in 343,353,600 warp-generations | 0 in 419,654,400 |
| P1 release count | All warps of a block arrive at one id whose count is part of the block | 0 early in 298,598,400 thread releases | 0 in 364,953,600 |
| P1 control | One warp skips the barrier | violations in 20 of 20 launches | 20 of 20 |
| P2 | `bar.sync 0` orders the whole block | 0 violations in 459,648,000 warp-generations | 0 in 561,792,000 |
| P5 | Each `%tid.x` occurs once per block (32, 128, 384, 1024 threads) | correct | correct |
| P4 | Random tile boxes: ranks 1 to 5, elements of 1, 2, 4 and 8 bytes, up to 39,936 bytes | Hopper only | 600 loads (313 partly or fully out of bounds): all completed exactly the box bytes, with the right data |
| P4 controls | Expect 16 bytes more; expect 16 bytes fewer (one load) | Hopper only | never completed; the launch trapped |
| P3b | `wgmma` (TF32, no swizzle) reads slot `s` through `desc + s * (slot bytes / 16)` | Hopper only | 368 launches, 0 wrong |
| P3b controls | Descriptor 16 bytes too far; descriptor of the next slot | Hopper only | wrong result detected in 336 of 336 launches each |

P2 lowering: in the four A100 and H100 `square_matmul` builds (proved and legacy), each `gpu.barrier` became one `bar.sync 0` in PTX and one `BAR.SYNC 0x0` in SASS.

## Limits
- P1 ordering and release are sampled with random delays. Absence of a violation does not exclude a rare one.
- P3b: the test builds the descriptors itself. No launch of a printed kernel has been checked.
- P5 tests only the thread ids. That a launch uses the role-layout block size is not checked: the launch glue is not written.
- P3a and P6 have no test. They are about launch arguments and program inputs, not the device.
- With no interleave, a TMA load whose innermost start offset is not a multiple of 16 bytes faults on GH200. P4 is about finished loads, so the test uses aligned offsets only.

## Run
```bash
nvcc -cubin -arch=sm_90a -std=c++17 litmus.cu -o litmus.cubin   # sm_80 on A100
python run.py litmus.cubin GPU_LOCK_FILE out.json               # "-" for no lock; needs torch
```
