# Grid barrier litmus on the A100

Evidence for `a100_grid_barrier_conformance` ([GridBarrier.v](../../../src/spec/target/GridBarrier.v)). Because the probe spins without a limit (a failure could hang a shared GPU), these recorded A100 runs are retained as the reference evidence.

| Record | Committed in | Barrier rounds | Result |
| --- | --- | --- | --- |
| [a100-2026-11-17.json](a100-2026-11-17.json) | `845c7e122` | 780,000 (C++ form of the sequence) | 0 mismatches |
| [a100-printed-2026-11-18.json](a100-printed-2026-11-18.json) | `86f80b072` | 780,000 (C++ form) and 780,000 (printed text) | 0 mismatches |

In both, the control without grid synchronization (`bar.sync` only) reported mismatches at every grid of 2 or more blocks. The final counter was `(rounds mod 2) * 2^31` in every run.

Checked against the repository on 2026-12-08:
- **Text:** the `printed_asm` recorded on 2026-11-18 is identical to `grid_barrier_asm` in [GridBarrierPrinter.v](../../../src/emit/GridBarrierPrinter.v). The probe only changes CUDA's escaping.
- **Premise:** the generic statement and the A100 instance are unchanged since `86f80b072`, apart from the namespace rename.
- **Launches:** one-dimensional cooperative launches of 1, 2, 64, 108, 128, 216 and 432 blocks; a zeroed counter in its own `cudaMalloc` allocation; every thread runs the same number of barriers.
- **Toolchain:** `nvcc` from the CUDA 12.3 toolchain directory. The SASS has `ATOMG.E.ADD.STRONG.GPU`, `LDG.E.STRONG.GPU`, `CCTL.IVALL` and `MEMBAR`.
- **GPU:** the handoff notes say GPU 1 of the A100 host. The GPU UUID, driver version and library hash were not recorded: unknown.

Limits: the premise covers up to 2^31 - 1 blocks and any kernel of the stated form; the probe runs one message-passing pattern at up to 432 blocks. The relaxed-atomics diagnostic also showed no mismatch, so the probe does not show that it can detect a missing release or acquire.
