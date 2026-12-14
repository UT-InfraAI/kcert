# Hardware-model audit triage (2026-11-24)

This record triages an independent audit of the `a100@v0` (`sm_80`) and `h100@v0` (`sm_90a`; H100, H200, GH200) hardware models.
Every claim was checked against `origin/main` at `81f8d3afd`.
The A100 measurements ran on a100-host, GPU 1, under `flock /tmp/kdv-a100-gpu1-timing.lock`.
No GH200 run was made.

## Summary

| Item | Claim | Verdict | Severity | Fix touches the trusted boundary? | Resolution |
| --- | --- | --- | --- | --- | --- |
| 1 | Register file is 4 SMSPs of 16,384 registers; flat 65,536 model is wrong | **Confirmed** (silicon and `cuda_occupancy.h`) | Launch failure; residency overestimate; no theorem is false | Python deployment check; Rocq `Resources.v`: yes | Python occupancy/inspector checks updated; Rocq `Resources.v` remains a documented gap |
| 2 | TF32 `mma.sync` subnormal operands after subnormal exclusion | **Partly confirmed** | Robustness under a published unchecked precondition; oracle overclaim; one redundant check | Yes (in-kernel guard, printers, theorems) | Guarded `mma.sync` routes check operand class (`tc_okb`) in-kernel |
| 3 | Docs state subnormal behaviour backwards or stale | **Confirmed for the docs** | Docs only | `TRUST_BOUNDARY.md` | Documentation updated |
| 4 | Refuted `h100_wgmma_sw128_shift_conformance` still registered | **Confirmed** | Trust-record hygiene; no printed kernel uses it | Yes (`ci/hardware_hypothesis_policy.json`, `spec/`) | Restated as `v2` (base offset 0) with `wc_tap_reuse_adopted = false` |
| 5 | `cubin_inspector.py` ignores constant banks and `setmaxnreg` budgets | **Partly confirmed** ("4 KB on sm_80" refuted) | Defense-in-depth tooling gap | `emit/` lemma: yes | Documented tooling gap |

## 1. Register-file banking: confirmed

**Model.**
These files model one flat pool:

- `runtime/build/occupancy.py:53-55`: `(65536 // per_warp) // warps`;
- `runtime/deploy/cubin_inspector.py:161-171`: `warps * per_warp <= 65536`;
- `spec/target/Resources.v:48-50` and `spec/profiles/{a100_v0,h100_v0}/Resources.v`: `regs * threads <= 65536`.

**Reference.**
CUDA 12.3 `cuda_occupancy.h`, `cudaOccMaxBlocksPerSMRegsLimit` (lines 1336-1450), has two rules:

- the hardware check `regsAllocatedPerWarp * roundUp(warps, 4) <= regsPerBlock` (line 1394);
- residency `floor(16384 / regsAllocatedPerWarp) * 4 / warps` (lines 1407-1438).

**Silicon (A100 80GB PCIe, CUDA 12.3, `-maxrregcount`).**
[regbank.cu](regbank.cu) is a register-sink kernel.
It counts the peak number of blocks resident on each SM with `%smid` atomics while every block spins.
The raw output is in [results.txt](results.txt).

| threads (warps) | regs | `occupancy.py` (before) | flat check | `cudaOccupancy…` | launch | observed peak |
| --- | --- | --- | --- | --- | --- | --- |
| 288 (9) | 200 | 1 | passes (57,600) | 0 | **too many resources requested for launch** | – |
| 256 (8) | 200 | 1 | passes | 1 | ok | 1 |
| 288 (9) | 168 | 1 | passes | 1 | ok | 1 |
| 288 (9) | 112 | **2** | passes | 1 | ok | **1** |
| 288 (9) | 104 | 2 | passes | 1 | ok | 1 |
| 288 (9) | 96 | 2 | passes | 2 | ok | 2 |
| 256 (8) | 112 | 2 | passes | 2 | ok | 2 |
| 384 (12) | 112 | 1 | passes | 1 | ok | 1 |

**Consequences.**

- No theorem is false: `Resources.v` states that its checks are arithmetic only and do not establish allocation conformance.
- A checked kernel can be refused at launch. This occurs when the warp count is not a multiple of 4 and the block is near the register limit.
- `cooperative.check_cooperative_grid` can accept a grid that the device cannot co-schedule. The launch path asks the driver and maps `COOPERATIVE_LAUNCH_TOO_LARGE` to a plan rejection, so the failure is late, not a deadlock.
- The comment at `emit/WgmmaConvPrinter.v:55-57` says that two 288-thread blocks fit at 112 registers. The hardware holds two such blocks only at 96 registers or fewer.

**Fix.**
`occupancy.py`, `cubin_inspector.py`, and the profile JSON were updated with tests from the table above.
The Rocq `Resources.v` conjunct and the printer comment remain follow-up work.

## 2. TF32 `mma.sync` subnormal operands: partly confirmed

- The in-kernel guard checks only `tc_smallb`.
  This is true: `spec/machine/Tf32MmaContraction.v:102`, `Tf32MmaGemm.v:84`, `Tf32ConvContraction.v:198`, `Tf32PhaseConvContraction.v:224`.
  It is by design: 7f9e0eebb says "No runtime guard and no printer changes".
- `validate-caller` skips the check above 524,288 words.
  This is true, and the metadata discloses it: `extract/public/public_source.ml:903, 1345`.
  The per-route `input_condition: unchecked-precondition: no ... word is subnormal` is at `:1245, 1266, 1276`.
- There is no in-kernel `not_subnormal` fallback, but `wgmma` has one (`WgmmaTf32Contraction.v:222`, `wg_operand_okb`).
  This is true, and it is the real robustness gap: a large device-resident caller with a subnormal word gets no guarantee and no fallback.
- `conv1d_tile_guard` (`runtime/numerics/mma_tf32_contract.py:221`) has no `not_subnormal`.
  It mirrors `tc_guardb` correctly.
  The defect is in `conv1d_check_output`: it applies the envelope to subnormal tiles, which the premise does not cover.
  The bench oracles can therefore report a false failure.
- `wgmma_operand_supported` (`:107`) checks `not_subnormal` twice.
  This is true and harmless, because `operand_supported` already checks it.

## 3. Subnormal statements in the paper and the docs

- **Paper.** `papers/kdsl/tex/sections/{03_foundation,04_scaling}.tex` is not in `ut-infraai/kcert`.
  A search of `<workspace>` and `<home>` also did not find it.
  The claim about the paper (it says the tensor cores flush small subnormals and a `2^-126` term covers them) is **not verified**.
  If the text is as quoted, it is wrong.
  The device record shows that the hardware does not flush subnormal operands: flushing them is far worse, and the pattern agrees with products aligned by their nominal exponent (validation README, "The subnormal-operand violation").
  The `2^-126` noise term covers subnormal *intermediate* values, not subnormal operands.
- **Docs.**
  - `TARGET_PROFILES.md`, `A100_TF32_MMA_NUMERICAL_ENVELOPE.md`, the device-premise record, and `TRUST_BOUNDARY.md` previously stated that the guard admitted subnormal operands; those documents have been updated to reflect the zero-or-normal operand restriction.

## 4. Refuted SW128 shifted-descriptor premise: confirmed

- `ci/hardware_hypothesis_policy.json` previously listed `h100_wgmma_sw128_shift_conformance` as "pending device validation".
- `TARGET_PROFILES.md` records v1 as refuted on a GH200: 24 of 24 rows failed, and the relative map matched every output.
- Its only users are the theorems in `analyses/numerics/WgmmaConvTapReuse.v`; `wc_tap_reuse_adopted := false` turns them off.
- The device-premise record and policy descriptions were updated to match the validated H100 instances and bulk-store status.

## 5. `cubin_inspector.py` constant banks and `setmaxnreg`: partly confirmed

- `CONSTANT[0]` is ignored (`cubin_inspector.py:65-85`). This is confirmed.
- **Refuted:** the parameter limit on `sm_80` is not 4 KB with the pinned CUDA 12.3.107.
  ptxas accepts 32,764 parameter bytes on both `sm_80` and `sm_90a`, and refuses more at compile time ("Formal parameter space overflowed (36008 bytes required, max 32764 bytes allowed)").
  The remaining risk is a driver older than r530.
- No printer emits `.const`, so the 64 KB user constant bank is not used.
- `setmaxnreg`:
  - `WgmmaPresplitGemmPrinter.v:1096-1108` proves its budgets;
  - `WgmmaWideGemmPrinter.v:74-76` gives its budget only as a comment (64,512 ≤ 65,536, so it fits);
  - the inspector does not relate the cubin `REG` count to the `setmaxnreg` values.

## Gap list: classification

| Item | Class | Note |
| --- | --- | --- |
| Async proxy, mbarrier, `wgmma.fence` / `commit_group` / `wait_group` semantics | Declared trust gap (external correspondence) | The machine files list them as "printer details inside the external correspondence boundary" (`spec/machine/WgmmaTf32Contraction.v`; `TRUST_BOUNDARY.md`). Soundness depends on the printers being correct. |
| Named sub-CTA barriers | Declared trust gap (external correspondence) | The same boundary (`WgmmaConvContraction.v`) |
| Per-SKU memory subsystem under `h100@v0` (H100 PCIe or SXM, H200, GH200 unified memory) | Performance or coverage | Numerics and shared-memory limits are the same per SM. The SM count is read at runtime. `name_contains: ["H100", "H200"]` matches "GH200" only because "H200" is a substring of it |
| Shared-memory bank conflicts and carveout | Performance | No correctness role. The occupancy model assumes the full carveout. |
| BF16, FP8, FP16/INT8 `wgmma`, INT tensor cores, FP64, 2:4 sparsity | Coverage (not modeled, not emitted) | |
| `cp.async`, `ldmatrix` | Coverage. They are emitted as staging, inside the correspondence boundary | |
| Clusters, DSMEM, multicast, TMA reductions | Coverage (not emitted) | |
| Atomics | Coverage. The only use is the grid barrier, under `grid_barrier_conformance` | |
| Other MUFU operations, warp collectives, PDL, DPX, L2 policies | Coverage. `shfl` and `redux` have their own machine files (`OrderedWarpFold.v`, `I32Subgroup.v`). The L2 prefetch is under `h100_tma_prefetch_conformance` | |

## Follow-ups found during the triage

- `test/local/test_mlir_nvvm_backend.py`, `test_cooperative_binding_preserves_the_visible_abi`, fails on `origin/main` (`81f8d3afd`): a cooperative binding with `target: {}` is not refused. This failure is not caused by this triage.
