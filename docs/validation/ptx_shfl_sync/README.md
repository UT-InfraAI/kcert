# Litmus of the `shfl.sync` premise

`ptx_shfl_sync_bfly` in [src/spec/target/PtxShflSync.v](../../../src/spec/target/PtxShflSync.v): lane `l` receives the word of lane `l xor offset`.

| GPU | Status |
| --- | --- |
| A100 80GB PCIe, driver 580.178.04 | Passed on 2026-12-12: [a100.jsonl](a100.jsonl) (200 records across all 110 cases). All 40 `SAFE_FULL` cases (4 rounds each) and all 50 `SAFE_PARTIAL` G2/G1/G6 cases (10 rounds each) ran once through driver JIT and once as `ptxas` 12.3.107 `sm_80` cubins with 256 blocks (`85/85` checked cases `ok: true` in both JIT and cubin; `5/5` 2D laneid observations recorded). All 20 `RISKY_*` cases (8 `RISKY_FULL` + 12 `RISKY_PARTIAL`) ran in isolated processes as `sm_80` cubins (4 rounds each) with 0 hangs and all health checks passing (`4/4` H1 hazard controls `ok: true`, `16/16` undefined forms observed) |
| GH200 120GB, driver 615.71.09 | Passed on 2026-12-12: [gh200.jsonl](gh200.jsonl) (150 records: 40 `SAFE_FULL` JIT records from 2026-12-08 plus all 110 cases as `ptxas` 12.3.107 `sm_90` cubins on 2026-12-12). All 40 `SAFE_FULL` cases and all 50 `SAFE_PARTIAL` G2/G1/G6 cases passed (`85/85` checked cases `ok: true`, `5/5` 2D laneid observations recorded). All 20 `RISKY_*` cases (8 `RISKY_FULL` + 12 `RISKY_PARTIAL`) ran in isolated processes as `sm_90` cubins with 0 hangs and all health checks passing (`4/4` H1 hazard controls `ok: true`, `16/16` undefined forms observed) |

- **Premise (`SAFE_FULL`, 25 cases)**: offsets 16, 8, 4, 2 and 1; blocks of 32, 128 and 1024 threads; register operands; after a divergent loop. Every lane received the claimed word.
- **Other defined forms (`SAFE_FULL`, 10 cases)**: each matched the PTX formula. Clamp 15 or 4127 with offset 16, clamp 7 with offset 8, offset 32, and the modes `up`, `down` and `idx` break the xor rule. Offsets 0 and 3, and clamp 4127 with offset 8, satisfy it, but the premise does not claim them.
- **Lanes (`SAFE_FULL`, 5 cases):** `%laneid` is the linear thread index mod 32. It is not `tid.x` mod 32 in 8x8, 16x4 and 48x2 blocks, so the premise needs a one-dimensional block.
- **G2 partial-warp & G1/G6 nested control flow (`SAFE_PARTIAL`, 50 cases)**:
  - **P1** (30 cases): `k ∈ {1, 2, 3, 4}`, block `2^k`, mask `(1 << 2^k) - 1`, every `delta ∈ {2^0 .. 2^(k-1)}` across `i32`, `f32` (normals/subnormals/signed zeros), and register operands. Every lane received `words[lane ^ delta]`.
  - **P2** (4 cases): OnlineSoftmax ascending butterfly sequence (`delta = 1 .. 2^(k-1)`) verified at every round for `k ∈ {1, 2, 3, 4}`.
  - **P3** (15 cases): divergent `lane mod 3` loop, block-uniform `if`, and 3-iteration block-uniform `for` across `k ∈ {1, 2, 3, 4}` plus full-warp (`k = 5`, `0xffffffff`) controls. Every lane matched exact xor reference.
  - **C2** (1 case): `k = 5` written as partial mask `0xffffffff` on block 32 matched full-warp xor.
- **Hazard & undefined forms (`RISKY_FULL` 8 cases + `RISKY_PARTIAL` 12 cases)**:
  - **H1** (`h1_k{1..4}_delta_outside_block`, 4 cases): `delta = 2^k` puts partner outside the `2^k`-thread block; `0 / threads` matched `words[lane ^ delta]` on A100 (`4/4` `expect: "mismatch"` passed), confirming litmus sensitivity.
  - **Undefined forms** (8 `RISKY_FULL` + 4 H2 mask-omits-lane0 + 4 H3 mask-names-absent-lanes): may hang on arbitrary hardware, so each ran in an isolated process with a timeout followed by a health check. On A100 (`sm_80` cubins) none of the 20 cases hung and every health check passed; the 8 `RISKY_FULL` cases matched the GH200 counts identically. The premise claims nothing about these forms.

## Prototype timing

[prototype_timing.json](prototype_timing.json) compares prototype texts with top-level exchanges to the legacy texts. These are not emitted texts, so they are not runs of the parity rule. The emitted `loop.reduce_i32_subgroup` text compiles to the same cubins as its prototype; its own A100 and GH200 runs are in [1701-subgroup.json](../printer_parity/1701-subgroup.json). Each ratio is the median of three processes; every text was bitwise equal to legacy.

| GPU | Texts | Worst | Median | Below 1.0x | `loop.reduce_i32_subgroup` (BitNet 2560x2560) |
| --- | --- | --- | --- | --- | --- |
| A100 | 54 | 0.976x | 0.996x | 39 | 0.994x |
| GH200 | 29 | 0.961x | 0.9996x | 21 | 0.999x |

## Running the litmus

[litmus.py](litmus.py) needs python3 and the CUDA driver. `litmus.py safe` runs the defined cases; [run.sh](run.sh) also runs the undefined ones, each in its own process with a timeout. It expects the sm_90 cubins beside it: write the sources with `litmus.py ptx DIR` and build them with `ptxas -arch=sm_90 -O3`.
