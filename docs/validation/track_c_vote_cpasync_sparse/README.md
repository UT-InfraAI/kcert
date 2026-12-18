# Track C Validation: Warp Vote/Bit Ops, General `cp.async` Tile Staging, and 2:4 Sparse + INT4 Tensor Cores

This directory archives the live Ampere A100 (`sm_80`) hardware litmus suite and Hopper GH200 (`sm_90a`) compile-verified litmus suite validating KCert's Track C specifications and theories:

- **Warp Vote, Ballot, Match & Bit-Manipulation Primitives (`sm_80` + `sm_90a`):**
  - Target spec: [`src/spec/target/PtxWarpVote.v`](../../../src/spec/target/PtxWarpVote.v) (`105` LOC, `0` proofs/axioms)
  - Derived theory: [`src/analyses/integer/WarpVoteTheory.v`](../../../src/analyses/integer/WarpVoteTheory.v)
- **General Non-Contraction `cp.async` Tile Staging (`sm_80` + `sm_90a`):**
  - Target spec: [`src/spec/target/PtxCpAsyncTile.v`](../../../src/spec/target/PtxCpAsyncTile.v) (`151` LOC, `0` proofs/axioms)
  - Derived protocol & theory: [`src/analyses/staged/CpAsyncTileProtocol.v`](../../../src/analyses/staged/CpAsyncTileProtocol.v)
- **2:4 Structured Sparse & INT4 Tensor Cores (`sm_80` + `sm_90a`):**
  - Target spec: [`src/spec/target/MmaSparseAndInt4.v`](../../../src/spec/target/MmaSparseAndInt4.v) (`145` LOC, `0` proofs/axioms)
  - Derived theory: [`src/analyses/ordered_gemm/MmaSparseAndInt4Theory.v`](../../../src/analyses/ordered_gemm/MmaSparseAndInt4Theory.v)

> **Exact-Semiring Scope for 2:4 Structured Sparsity:** The sparse-to-dense equivalence theorems (`sparse_groups_dot_eq_dense`, `mma_sp_exact_dense_dot`, and `wgmma_sp_exact_dense_dot` for `mma.sp.sync.m16n8k32` / `wgmma.mma_async.sp.sync.aligned.m64nNk32`) are proved over any exact semiring `(v0, vadd, vmul)` with zero annihilation (`vmul v0 y = v0`) and associative addition (e.g., exact integers, exact rationals, or exact unrounded floating-point sums). IEEE-754 floating-point non-associativity and signed-zero / `NaN` / `Inf` corner cases are outside the exact-semiring theorem scope; the live FP16/FP32 hardware litmus tests use small exact integer values where FP16/FP32 arithmetic is exact.

## 1. Proved INT4 (`m16n8k64`) Overflow Thresholds

| Sign Pair | Max Single Product `int4_max_prod` | Proved Safe `K` (`acc0 = 0`) | Largest `K mod 64 = 0` Safe Depth | First Tile Overflow Witness (`acc0 = 0`) |
| --- | ---: | ---: | ---: | --- |
| `s4 x s4` | `64` | `K <= 33,554,431` | `33,554,368` (`524,287` tiles) | `K = 33,554,432` (`(-8)*(-8)` -> `+2,147,483,648` wraps to `-2,147,483,648`) |
| `s4 x u4` | `120` | `K <= 17,895,697` | `17,895,680` (`279,620` tiles) | `K = 17,895,744` (`(-8)*15` -> `-2,147,489,280` wraps to `+2,147,478,016`) |
| `u4 x s4` | `120` | `K <= 17,895,697` | `17,895,680` (`279,620` tiles) | `K = 17,895,744` (`15*(-8)` -> `-2,147,489,280` wraps to `+2,147,478,016`) |
| `u4 x u4` | `225` | `K <= 9,544,371` | `9,544,320` (`149,130` tiles) | `K = 9,544,384` (`15*15` -> `+2,147,486,400` wraps to `-2,147,480,896`) |

## 2. Live A100 (`sm_80`) Litmus Results

- Source: [`a100_vote_cpasync_sparse_litmus.cu`](a100_vote_cpasync_sparse_litmus.cu)
- Archived results: [`a100_vote_cpasync_sparse_litmus.json`](a100_vote_cpasync_sparse_litmus.json)
- Hardware: NVIDIA A100 80GB PCIe (compute capability `8.0`), CUDA 13.0

Reproduce on an A100:

```bash
nvcc -O3 -arch=sm_80 -Xptxas=--fmad=false docs/validation/track_c_vote_cpasync_sparse/a100_vote_cpasync_sparse_litmus.cu -o /tmp/a100_track_c
/tmp/a100_track_c docs/validation/track_c_vote_cpasync_sparse/a100_vote_cpasync_sparse_litmus.json
```

### Summary of Live A100 Measurements

1. **Warp Vote, Ballot, Match, Bit Ops & Stream Compaction:**
   - Tested `512` warps (`16,384` lane checks across edge and pseudorandom inputs) for `vote.sync.{all,any,ballot}`, `match.any.sync.b32`, `popc.b32`, `clz.b32`, `brev.b32`, `%lanemask_lt`, and live warp stream compaction (`slot = popc(ballot & lanemask_lt)`).
   - **Result:** `0` mismatches across all four categories (`100%` exact).
2. **General Non-Contraction `cp.async.ca.shared.global` 16B Ring Pipeline:**
   - Tested `S = 2` and `S = 3` ring pipelines across `5` global length configurations exercising exact multiples and partial/zero-filled tails (`12B`, `8B`, `4B`, and `0B` `src-size`), totaling `20,480` word checks plus warp-wide tile checksums.
   - **Result:** `0` mismatches for `S = 2` and `0` mismatches for `S = 3` (`100%` exact vs CPU zero-padded reference).
   - **Negative control (omitting `cp.async.wait_group`):** over `4,096` tiles (`131,072` words), triggered `74,464` stale/corrupt reads including `96` raw `0xDEADBEEF` sentinel reads.
3. **2:4 Structured Sparse Tensor Core (`mma.sp.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32`):**
   - Tested `16` safe cases (`2,048` output cells) spanning all `6` valid `(idx0, idx1)` 2:4 support pairs against dense CPU reference.
   - **Result:** `2,048 / 2,048` cells bitwise-exact (`0` mismatches).
   - **Negative control (corrupted 2:4 metadata):** `128 / 128` output cells triggered mismatches against dense reference.
4. **Ampere INT4 Tensor Core (`mma.sync.aligned.m16n8k64.row.col.s32.{s4,u4}.{s4,u4}.s32`):**
   - Tested all `4` sign combinations (`s4 x s4`, `s4 x u4`, `u4 x s4`, `u4 x u4`) across random `K = 64, 512, 4096` (`12` cases) and tight worst-case boundary safe depths (`K = 33,554,368`, `17,895,680`, `9,544,320`; `4` cases), totaling `2,048` safe output cells.
   - **Result:** `2,048 / 2,048` safe cells exact against CPU `int64` reference (`0` mismatches).
   - **Negative controls (threshold + 1 tile overflow):** `384 / 384` cells detected genuine `s32` overflow and `384 / 384` cells matched the proved two's-complement model `wrap_s32`.

## 3. Live Hopper GH200 (`sm_90a`) Hardware Validation

- Source: [`gh200_vote_sparse_litmus.cu`](gh200_vote_sparse_litmus.cu)
- Archived results: [`gh200_vote_sparse_litmus.json`](gh200_vote_sparse_litmus.json)
- Hardware: NVIDIA GH200 120GB (compute capability `9.0`, `sm_90a`), CUDA 12.5
- **Live GH200 measurements (`all_passed: true`):**
  - Warp vote, match, bit ops & stream compaction: `512` warps (`16,384` lanes), `0` mismatches across all 4 categories.
  - General `cp.async` ring pipeline (`S = 2` and `S = 3`, `5` full & partial tail lengths): `20,480` words checked, `0` mismatches.
  - 2:4 sparse `mma.sp::ordered_metadata.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32`: `16` positive cases (`2,048` cells), `0` mismatches; wrong-metadata negative control triggered `128 / 128` mismatches.
- Covers `vote.sync.{all,any,ballot}`, `match.any.sync.b32`, `popc`/`clz`/`brev`/`%lanemask_lt` + warp stream compaction (`512` warps), `S = 2, 3` `cp.async.ca.shared.global` ring pipelines (`5` tail lengths, `20,480` word checks + warp checksums), and `mma.sp::ordered_metadata.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32` (`16` positive cases spanning all `6` strictly-ordered `(idx0, idx1)` pairs + `1` wrong-metadata negative control), with deterministic initialization, disjoint I/O buffers, exact CPU reference checks, structured JSON output, and non-zero exit on any failure.

Compile-verification commands (CUDA 13.0):

```bash
nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false \
  -Xcompiler=-Wall,-Wextra -Xptxas=-v \
  docs/validation/track_c_vote_cpasync_sparse/gh200_vote_sparse_litmus.cu -o /tmp/gh200_track_c
```

- **Compilation status:** `0` errors, `0` warnings (`-Wall -Wextra`), `0` stack frame bytes, `0` spill stores/loads across all `4` `sm_90a` entry kernels (`26–32` registers, `0–384` bytes SMEM).
