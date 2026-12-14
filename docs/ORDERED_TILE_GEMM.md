# Ordered FP32 tiled GEMM

`contraction.ordered_fp32_tiles/v1` maps an ordered FP32 GEMM source exactly. Native emission for the handle it produces selects a shared/register-tiled CUDA-core kernel. That kernel is proved to publish the source's own word at every active output.

```python
c = Compiler(source, contract, witness, device=device)
c.apply(c.propose('contraction.ordered_fp32_tiles', [], integers=[BM, BN, BK, WM, WN, LM, blocks]))
mlir, replay = c.artifact(argument_metadata='contract-facts')
```

## Source form

The source has this form. `rows` and `kact` are caller scalars, and the pitch `P` and the column count `N` are constants:

```mlir
scf.for %row = %zero to %rows step %one {
  %a_base = arith.muli %row, %P : index
  %c_base = arith.muli %row, %N : index
  scf.for %column = %zero to %N step %one {
    %dot = scf.for %k = %zero to %kact step %one iter_args(%acc = %zero_f32) -> (f32) {
      %a_index = arith.addi %a_base, %k : index
      %b_base  = arith.muli %k, %N : index
      %b_index = arith.addi %b_base, %column : index
      %av = memref.load %a[%a_index] : ...
      %bv = memref.load %b[%b_index] : ...
      %next = math.fma %av, %bv, %acc : f32              // FMA body
      // or: %p = arith.mulf %av, %bv; %next = arith.addf %acc, %p   (strict multiply/add body)
      scf.yield %next : f32 }
    %c_index = arith.addi %c_base, %column : index
    memref.store %dot, %c[%c_index] : ... } }
```

`analyses/ordered_gemm/GemmSourceTemplate.v` checks every instruction against this template. It accepts either body exactly as spelled, so the strict pair is never fused into an FMA. Other operand orders are refused.

The views must be unit-stride FP32. A and B may alias each other, but each must be separated from C.

### Operand layouts

The template also accepts three operand layouts, alone or combined. Each changes only the index arithmetic, so every output is still the k-ascending chain of the source's own words:

| Layout | Row prefix | K body | Word read |
|---|---|---|---|
| row-major A (above) | `%a_base = arith.muli %row, %P` | `%a_index = arith.addi %a_base, %k` | `A[r*P + k]` |
| transposed A | (none) | `%a_base = arith.muli %k, %P`; `%a_index = arith.addi %a_base, %row` | `A[k*P + r]` |
| row-major B (above) | | `%b_base = arith.muli %k, %N`; `%b_index = arith.addi %b_base, %column` | `B[k*N + c]` |
| transposed B | | `%b_base = arith.muli %column, %Q`; `%b_in = arith.addi %b_base, %k` | `B[c*Q + k]` |
| batched B | `%bq = arith.divui %row, %RB`; `%bbat = arith.muli %bq, %SB` first | `%b_index = arith.addi %bbat, %b_in` last | `B[(r/RB)*SB + ...]` |

`Q`, `RB` and `SB` are constants and `RB` must be positive. In a batched source the rows of all batches are flattened: A and C stay row-major `[rows, K]` and `[rows, N]`, and the B words of row `r` are those of batch `r / RB` (the same batch division used by the TF32 Conv1d template). Tensors with more than two dimensions, like KernelBench L1-010 and L1-011, flatten their leading dimensions into rows. That is the row-major template itself.

`bench/problems/kernelbench_gemm_layouts/workload.py` prints every form.

A **batched A** reads `A[(r/RB)*SA + (r mod RB)*P + k]`: batch `r/RB` of A starts `SA` words after the previous one, and its rows are `P` apart. It needs a batched B, whose division it shares, and a row-major A body. Its row prefix has seven instructions:

```mlir
%bq = arith.divui %row, %RB      %bbat = arith.muli %bq, %SB
%ar = arith.remui %row, %RB      %abat = arith.muli %bq, %SA
%arp = arith.muli %ar, %P        %a_base = arith.addi %abat, %arp
%c_base = arith.muli %row, %N
```

A fixed split of K into slices is such a product. With `RB = M` rows per slice, `SA = KS` and `SB = KS*N`, workspace row `q*M + i` is slice `q` of output row `i` ([KernelBench L1-006](../bench/problems/kernelbench_large_k_matmul/README.md)).

A **batched transposed A** reads `A[k*P + ((r/RB)*SA + r mod RB)]`: batch `r/RB` of a K-major A starts `SA` words after the previous one, and its K rows are `P` apart. It also needs a batched B. Its row prefix has six instructions, and its body adds the K-row product to the row base:

```mlir
%bq = arith.divui %row, %RB      %bbat = arith.muli %bq, %SB
%ar = arith.remui %row, %RB      %abat = arith.muli %bq, %SA
%a_base = arith.addi %abat, %ar
%c_base = arith.muli %row, %N
...
%a_kp = arith.muli %k, %P        %a_index = arith.addi %a_kp, %a_base
```

This is the split-K form of a transposed A `[K, M]`: with `RB = P = M` and `SA = KS*M`, slice `q` of output row `i` reads K rows `q*KS ..` of A. With a transposed B `[N, K]`, `SB = KS` and `Q = K`, so the batches of B interleave ([KernelBench L1-016 and L1-018](../bench/problems/kernelbench_split_tf32/README.md)).

### Masked epilogue

The store may be guarded by the source's own triangle predicate, with the exact zero otherwise:

```mlir
%keep = arith.cmpi uge, %column, %row : index      // or ule: keep column <= row
%value = arith.select %keep, %dot, %initial : f32  // %initial is the fold's +0.0
%c_index = arith.addi %c_base, %column : index
memref.store %value, %c[%c_index] : ...
```

This is `triu` (`uge`) or `tril` (`ule`) of the chain, as in KernelBench L1-014 and L1-015. Other predicates, operand orders and select operands are refused. The machine's declared word is `gt_output`: the chain where the predicate keeps it, and `+0` elsewhere.

## Parameters

The integers are, in order:
- `BM, BN`: the block tile;
- `BK`: the K window;
- `WM, WN`: the warp tile;
- `LM`: lanes along rows, so `32/LM` lanes run along columns;
- `blocks`: the `nvvm.minctasm` hint.

They give:
- `NT = 32*(BM/WM)*(BN/WN)` threads per block;
- `TM = WM/LM` by `TN = WN/(32/LM)` outputs per thread, both multiples of 4.

Requirements:
- `BM` must not exceed the caller row bound and `BN` must not exceed `N`.
- Static scratch is at most 48 KB.
- The K bound must be at most `P`. For a transposed A the row bound must be at most `P` instead, and for a transposed B the K bound must also be at most `Q`.
- A batched A needs `RB > 0`, and its last row of the last batch ends inside the view: `((Rc-1)/RB)*SA + (RB-1)*P + Kc` words.
- A batched transposed A needs `0 < RB <= P`, and the last K row of its last batch ends inside the view: `((Rc-1)/RB)*SA + (Kc-1)*P + RB` words.
- A batched tile must not cross a batch: `BM` divides `RB` and the row bound.
- The staged reads must fit the views. Let `Rc` and `Kc` be the row and K bounds:
  - A spans `Rc*P` words, `Kc*P` when transposed, or the batched-A extent above.
  - One B batch spans `P*N` words, `Kc*N` with a transposed or batched A, or `N*Q` when B is transposed.
  - A batched B holds `ceil(Rc/RB)` batches of `SB` words, and `SB` is at least one span. Alternatively, a transposed batched B ends inside the view at `((Rc-1)/RB)*SB + (N-1)*Q + Kc` words; its batches may interleave.

The stage is the proved `loop.map_output_folds` mapping with grid `ceil(rows/BM)*ceil(N/BN)` and block `NT`.

## Kernel

`emit/OrderedTileGemmPrinter.v` prints the kernel. It does so only for the handle the pass produced, and only when the mapped stage reconstructs the immutable original source. The kernel is structured as follows:

- **Tile assignment.** Block `t` owns tile row `t / tiles_n` and tile column `t mod tiles_n`.
  - A tile that would cross the row or column capacity is staged from the shifted origin `min(row0, rows_cap-BM)`.
  - Every staged read therefore lies inside the A and B views. Outputs owned by the neighbouring tile are not stored.
- **Shared staging.** A and B K windows are staged in double-buffered shared memory. A is K-major with a 4-word pad.
- **Register pipeline.** Window `t+1` is held in registers during window `t`.
  - It is stored into the other buffer in the first positions of window `t`.
  - Window `t+2` is fetched in the same positions.
  - One barrier per window publishes the stored window.
- **Fragments.** 16-byte register fragments of the next K position are read while the current position runs.
- **Partial last window.** It is fetched with per-word guards `k < kact`. Unfetched words are `+0`, and only `kact mod BK` positions of that window run. No padded step is ever applied.
- **Stores.** Each output is stored once, behind `row0 <= r < rows` and `col0 <= c`.
- **Layouts.** Only the fetch and staging change:
  - A transposed A is fetched in K rows of `gcd(NT, BM)` consecutive tile rows, the way a row-major B is fetched. It is stored into the same K-major A buffer.
  - A transposed B is fetched in columns of 8 consecutive K words, the way a row-major A is fetched. It is stored K-major into a B buffer padded to `BN+4` words per K row.
  - A batched tile adds `(rowb/RB)*SB` to its B fetch base. `rowb` is its staged origin, and the whole tile lies inside that batch.
  - A batched A computes its fetch base from the staged row `arow` as `(arow/RB)*SA + (arow mod RB)*P + ak`. The tile lies inside one batch, so the other staged rows are `P` apart.
  - A batched transposed A computes its fetch base as `ak*P + (arow/RB)*SA + arow mod RB`. The tile lies inside one batch, so the other staged rows are consecutive words of the same K row.
  - The row-major layout prints unchanged (`bench/problems/kernelbench_gemm_layouts/README.md` records emission hash checks).
- **Masked epilogue.** Each owned output stores `select(keep, acc, +0)`, with `keep` computed from its row and column by the source's predicate.
  - **Zero tiles.** A block whose owned outputs the predicate discards entirely branches past the staging, the windows and the steps, and stores `+0` at each owned output, behind the same guards. The test is block-uniform: `col0 + BN <= row0` for `uge`, and `row0 + BM <= col0` for `ule`.
  - Unmasked sources print unchanged (`bench/problems/kernelbench_gemm_masked/emission_corpus.py` checks 21 emission hashes).

The original-shape kernel uses `[48, 64, 8, 48, 64, 4, 8]`. That is one warp per 48x64 tile with 12x8 outputs per thread, 198 registers and 7,424 bytes of shared memory.

## Retired: the opt-in cp.async ring

Request strings `["cp-async"]`, `["cp-async", "2"]`, and `["cp-async", "3"]` on `contraction.ordered_fp32_tiles` and `contraction.ordered_fp32_tiles_epilogue` are retired and refused. The default proved register-staged stage-0 kernel is faster across measured tiles on both A100 and GH200.

- **Refusal.** Those strings, and the native selectors 2 and 3 they mapped to, are no request. The host refuses the strings with the reason `retired-schedule: ...`, which names the stage-0 default; they are not aliased to it. `ordered_tile_refuses_retired_ring` (forms/ordered_tile_gemm/Extension.v) states that the pass refuses them for every tile.
- **Removed.** The ring printer (`gt_cp_*` in emit/OrderedTileGemmPrinter.v), its slot and wait accounting (emit/OrderedTileCpAsyncPlan.v), the `gtp_stages` field of the print plan and the stage parser. With no strings, and with every other variant, the printed text is unchanged byte for byte.
- **Evidence.** Pre-retirement A100 and GH200 measurements (`bench/common/parity_pairs.py`, alloc_control `swap`) showed the ring was 5.7–6.1% slower at `128 128 16` (ring 2) and 45% slower at `128 128 8` (rings 2 and 3) on A100, and 3.0–8.3% and 108–109% slower at the same tiles on GH200, with bitwise-equal outputs in both slot assignments on both GPUs.

## Proof

`spec/machine/OrderedTileGemm.v` defines the machine:
- tile and thread geometry;
- staged K windows;
- the register chain;
- one publication action per thread.

The analyses prove the following.

**Geometry** (`OrderedTileGeometry`):
- the thread register tiles partition every block tile;
- the shifted grid partitions the active outputs.

**Windows** (`OrderedTileValue`). The windows consume exactly the positions `0 .. kact-1`, in order, from the caller words, so the register carry is the declared chain `gt_chain`. The machine's word indices `gt_a_index` and `gt_b_index` follow the layout. A batched tile stages the B window of its origin's batch, and `gt_row_base_batch` proves that every row of the tile has that same batch.

**Masks.** The machine's publication word is `gt_published_word`. A zero tile (`gt_zero_tileb`) publishes `+0`. Every other tile publishes the masked register chain. `gt_all_cover` proves that the published word is `gt_output` at every owned output: an owned row of a zero tile is at least `row0`, and an owned column is below `col0 + BN` (and symmetrically for `ule`), so the predicate discards it. The source event (`gm_event_store`) evaluates the compare, the select and the store and writes the masked word.

**Runs** (`OrderedTileRuns`):
- a finished run exists;
- every maximal run is finished;
- a finished run publishes every active output exactly once with its chain, and nothing else.

**Source** (`GemmSource*`). The source run writes the chain of the caller's initial words at every active output and leaves every other byte unchanged. The generic source-run lemmas (instruction steps, unit folds, root prefix, the shared template helpers) are imported from `analyses/tf32mma/Tf32Source*.v`; the GEMM files contain only the GEMM-specific template, iteration, event, kernel and value proofs.

`core/OrderedTileGemmRefinement.v` proves `source_api_ordered_tile_gemm_refinement` from the public session admission. For every caller the contract accepts:
- the source bytes are the chain at every active output;
- the machine has a finished run;
- every maximal run publishes each active output's source word exactly once and nothing else.

The word is `gt_output`, which is `gt_chain` for an unmasked source.

There is no device or numerical premise, because each step is the source's own FP32 operation. The strict audit closes every new declaration with zero axioms.

The correspondence between the printed MLIR and the machine is part of the native printer and backend boundary ([trust boundaries](SOURCE_REFINEMENT_MODEL.md)). So are MLIR/LLVM, PTXAS and the CUDA driver.

## Balanced last wave

`contraction.ordered_fp32_tiles_balanced/v1` takes the seven integers above, then `[r1, BM2, BN2, WM2, WN2, LM2]`:

```python
c.apply(c.propose('contraction.ordered_fp32_tiles_balanced', [],
                  integers=[BM, BN, BK, WM, WN, LM, blocks, r1, BM2, BN2, WM2, WN2, LM2]))
```

The grid of a tile count that is not a multiple of the resident block count leaves a last wave in which most SMs are idle: 1,024 tiles of 64x128 over 108 SMs at one tile each is 9.48 tiles per SM, so the kernel ends when the SMs with ten tiles end. The balanced schedule cuts the last rows into smaller tiles so that the end of the launch is finer, without changing any output's chain.

- The first `R1 = r1*BM` rows are tiled by the first tile, as before. The remaining rows are tiled by the second tile `[BM2, BN2, BK, WM2, WN2, LM2]`. Block `b < G1` is a tile of the first region; block `b >= G1` is tile `b - G1` of the second.
- Both tiles must have the same thread count, the same `BK`, and valid, printable geometry (the second on the `M - R1` remaining rows). The second tile's shared buffers must be no larger than the first's, since the kernel declares the first tile's.
- The source must have a row-major A, no batch and no mask. A transposed or batched A is refused.
- The grid is `G1 + G2`, the sum of the two tile grids.

The kernel (`emit/OrderedTileGemmBalancedPrinter.v`) is the existing per-tile text printed twice, in the two branches of a block-uniform test on the block index. The second region's row origin is `R1 + (b - G1)/tiles_n*BM2`, an absolute row, so that its staged addresses, guards and stores are those of the existing text.

The machine is `spec/machine/OrderedTileGemmBalanced.v`. Its top region is the machine of `OrderedTileGemm.v` on `R1` rows, its bottom region the same machine on `M - R1` rows over the A view shifted by `R1*P` words, with its published indices shifted by `R1*N`. `analyses/ordered_gemm/OrderedTileBalancedRuns.v` proves from the existing geometry, key and cover lemmas that a finished run exists, that every maximal run is finished, and that a finished run publishes each active output exactly once with `gt_output` and nothing else (`gb_finished_outputs_exact`; the bottom region's word is the source's word of row `r + R1`, `gb_bottom_output`). `core/OrderedTileGemmBalancedRefinement.v` proves `source_api_ordered_tile_gemm_balanced_refinement`, which has the statement of `source_api_ordered_tile_gemm_refinement` with the balanced machine. There is no device premise. The printed-text-to-machine correspondence, including the block-index dispatch and the absolute row arithmetic of the second region, is part of the native printer boundary ([trust boundaries](TRUST_BOUNDARY.md)).

The existing pass and its emissions are unchanged.

## Checks

```bash
KCERT_TEST_EXECUTABLE=outputs/public-native/source_core python3 test/compiler/test_ordered_tile_gemm_source_api.py
CUDA_VISIBLE_DEVICES=1 python3 test/native/check_ordered_tile_gemm_api.py --output outputs/ordered-tile-native
```

The native check holds `/tmp/kdv-a100-gpu1-timing.lock` for each build and each launch. It runs both arithmetic bodies, with one-warp and two-warp tiles, over these cases:
- three value families;
- empty, partial and complete row and K counts;
- pointer residues 0 and 4.

Every caller byte is compared exactly with the extracted source model, behind 4096-byte guards: 40 callers in all.

The model's execution budget refuses larger modeled launches, such as one 128-thread block. `bench/problems/kernelbench_irregular_matmul/tiled_small.py` covers four-warp tiles natively instead. It checks multi-block shapes against an independent nvcc ordered oracle, including inactive output bytes and guards, and is also run under compute-sanitizer.

The original-shape results are in [the GEMM package](../bench/problems/kernelbench_irregular_matmul/README.md).
