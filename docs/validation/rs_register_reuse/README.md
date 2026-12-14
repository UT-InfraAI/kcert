# Register-A `wgmma`: SASS register-reuse spot-check

A register-A (RS) `wgmma` reads its A fragment from registers while its group is in flight. The epoch machine refuses
a write to those registers in the printed PTX, but whether the registers stay untouched in SASS is up to LLVM's PTX
register assignment and `ptxas`'s register and scoreboard allocation. `TRUST_BOUNDARY.md` records this as a
toolchain assumption. This is a static check of one RS cubin emitted by `WgmmaRnaDirectPrinter`; no GPU was used.

## What was checked

- Kernel: `s0_convolution` of the KernelBench model_21 RS cell (`model_21_wgmma_seg0`), built for `h100@v0`.
  - cubin sha256 `92d1c4247d35151a578a5f4f497aeb37fedd904170287aa17dd32905d6902be6`
  - PTX sha256 `3be86cef023113d1188a60455c57c0c0384dbd3a9f10acf1db995210a6516474`
- Toolchain, as the stage receipt records it (all `tested`, from the pins): `mlir-opt` 22.1.8, `ptxas` 12.3.107.
  The SASS was dumped with `cuobjdump --dump-sass` from CUDA 12.3 (V12.3.101). Dump sha256
  `ec078f39e64a5f936c73ac39b07f6ae9e11a36c54e4cc952d3401ef6996c4bb8`.
- Checker: [check_rs_regs.py](check_rs_regs.py). It walks the SASS in address order and tracks the A registers
  (`R<n>` to `R<n+3>`) of each register-A `HGMMA`. A group ends at the `HGMMA` marked `gsb0`
  (`wgmma.commit_group`). `WARPGROUP.DEPBAR.LE gsb0, N` (`wgmma.wait_group N`) retires all but the `N` most recent
  groups. Any instruction whose destination overlaps the A registers of a group still in flight is a violation.

## Results

| Range | Instructions | Register-A HGMMAs | Result |
| --- | --- | --- | --- |
| Consumer K loop, `0x2260` to `0x59e0` | 889 | 16 | PASSED |
| Whole kernel, `0x0` to `0x5ba0` | 1467 | 16 | PASSED |
| Negative control: the loop with the `WARPGROUP.DEPBAR.LE` at `0x2e50` deleted | 888 | 16 | FAILED, 49 violations (the next stage's `LDS.64` and address arithmetic into R168 to R183) |

The negative control shows that the checker detects reuse: without the wait, the next fragment loads land in the
registers of the group still in flight.

How `ptxas` keeps the registers live: it double-buffers the A fragments. Groups 0 and 2 of an iteration use R168 to
R183, groups 1 and 3 use R152 to R167, so `wgmma.wait_group 1` always retires the group whose registers are written
next. A `wgmma.wait_group 0` comes before the loop's back edge.

## Scope

This is evidence for one cubin from one toolchain, not a proof. A different `ptxas` version, a different tile shape or
a change to the RS printer needs the check again. No theorem states the assumption.

Reproduce: `cuobjdump --dump-sass s0_convolution.cubin > s0_convolution.sass`, then
`python3 -I check_rs_regs.py s0_convolution.sass 2260 59e0`.
