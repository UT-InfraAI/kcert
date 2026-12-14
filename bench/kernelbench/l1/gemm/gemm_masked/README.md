# Masked tiled GEMM and split-K layout (#425)

This is the shared module of [#425](https://github.com/ut-infraai/kcert/issues/425) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It extends the registered exact pass `contraction.ordered_fp32_tiles` in two ways ([docs](../../../../../docs/ORDERED_TILE_GEMM.md)):

- **Masked epilogue.** The pass accepts a store guarded by the source's own triangle predicate (`arith.cmpi uge|ule, %column, %row`, then `arith.select %keep, %dot, +0`).
  - The kernel stores the masked accumulator.
  - Tiles whose owned outputs the predicate discards entirely skip the staging and the FMAs, and store `+0`.
  - The refinement stays exact, with no premise.
- **Batched A.** The pass also reads `A[(r/RB)*SA + (r mod RB)*P + k]`, which serves the fixed K-slice source of #6.

## Results

| Problem | Source | Result | Label |
|---|---|---|---|
| [#14](../upper_triangular_matmul/README.md) `triu(A@B)` | masked, `[64,128,8,32,64,4,3]` | 3.88–3.91 ms vs 7.33–7.36 ms eager: 1.883–1.892x | **win** |
| [#15](../lower_triangular_matmul/README.md) `tril(A@B)` | masked, same tile | 3.86–3.93 ms vs 7.30–7.45 ms eager: 1.883–1.894x | **win** |
| [#6](../large_k_matmul/README.md) large K | split-K pipeline (512 slices, proved policy) | 3.76–3.80 ms vs 3.66–3.70 ms (queued): 0.972–0.977x | **parity (within 3%)**, ceiling shown |

## Files

- **`workload.py`.** `MaskedShape` is the template source with the masked store. `zero_tiles` counts the skipped tiles.
- **`prepare.py`, `tiled.py`.**
  - `prepare.py` is the CPU phase. It produces the pinned inputs, the independent full-product ordered-FMA oracle, and the masked oracle derived from it.
  - `tiled.py` is the GPU phase. It is the irregular package's harness run on the masked source, with the masked oracle.
- **`emission_corpus.py`.** It hashes the frozen contract-facts emissions of two compilers over the same cases.
- **`collect_evidence.py`.** It archives the small records.

## Unmasked emissions are unchanged

`evidence/emission-corpus-main` compares main (`e8be50b3`) with this branch over 21 cases. All are identical:
- the #415 corpus: #8, #1, #2, #13, and six test shapes with FMA and multiply/add bodies, including wide and BK=4 tiles;
- the six #411 layout packages;
- the template sources of #6, #7, #9, #14 and #15.

The #8/#1/#2/#13 hashes also equal those #415 recorded against `340cdb78`.

`evidence/emission-corpus-masked` compares the masked-only compiler, which ran the native masked checks, with the final compiler, which also has the batched A. The six masked emissions are identical. The split-K partials are refused by the masked-only compiler, as expected.

## Native checks

`test/native/check_ordered_tile_gemm_api.py --cases masked` builds four masked cases and runs 10 complete callers each, 40 in all (`evidence/native-masked-check`). The cases are:
- `triu`, 96x64x9, 16x64 tiles: the rows from 64 up are zero tiles;
- `tril`, 16x192x9, multiply/add body: the columns from 64 up are zero tiles;
- `triu` and `tril` at 50x70x9 with the 48x64 tile, whose diagonal tiles are shifted.

Every caller byte equals the extracted source model behind 4096-byte guards, at residues 0 and 4. The callers cover empty, partial and complete row and K counts, and three value families.

`test/compiler/test_ordered_tile_gemm_source_api.py` adds two API tests:
- masked sources map exactly, select the tiled kernel with the zero-tile branch, and replay;
- other predicates, operand orders and select operands are refused.

## Reproduce

```sh
CUDA_VISIBLE_DEVICES= $TORCH bench/problems/kernelbench_gemm_masked/prepare.py --problem 14 --data NFS/14-731 --seed 731
CUDA_VISIBLE_DEVICES=1 $TORCH bench/problems/kernelbench_gemm_masked/tiled.py --problem 14 --output OUT/14-731 --data NFS/14-731 --seed 731
CUDA_VISIBLE_DEVICES= python3 -m bench.problems.kernelbench_gemm_masked.emission_corpus --executable main=MAIN --executable branch=outputs/public-native/source_core --output OUT/corpus.json
CUDA_VISIBLE_DEVICES=1 python3 test/native/check_ordered_tile_gemm_api.py --cases masked --output OUT/native-masked
```
