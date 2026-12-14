# Checked segmented warp-row softmax

`loop.warp_row_softmax` has two orders: `tree` (v1, below) and `single` (v2, [its own section](#order-single-v2)).
`loop.warp_row_softmax/v1` (order `tree`) maps each row of a strict FP32 row
softmax to `G = 2^levels` adjacent lanes of a warp (`G` up to 32). The row
statistics are combined by the source's own oriented XOR trees, every lane
ends with both roots, and every lane stores its own columns. The result is
bitwise equal to the admitted source for every caller.

```python
c.apply(c.propose('loop.warp_row_softmax', [], integers=[G, warps], strings=['tree']))
mlir, replay = c.artifact(argument_metadata='contract-facts')
```

## Source form

The source has the `loop.warp_fold_tree` outer structure (a row loop over
`rows`, an index argument bounded by the contract, and a column loop over the
`W` outputs of a row, with no column prefix). In the column body:

- one readonly fold over `steps` with two families of `G` FP32 carries:
  component `j` holds `(m_j, s_j)` of Level 1's online-partials partial step,
  is the positional renaming of component 0, and reads the packet
  `row*W + k*G*P + j*P + l` through root constants `raw0 + P*j`. The fold may
  not read the output column.
- the maximum tree `node[j] = maxstep(node[j], node[j+h])`, `h = G/2 .. 1`,
  each node Level 1's four-instruction `max_step`, giving `M`;
- the terms `u_j = s_j * exp(m_j - M)` (subtract, one declared unary, multiply);
- the sum tree `node[j] = node[j] + node[j+h]` giving `S`;
- a row finish of FP32 instructions over `M`, `S` and root constants (for
  example `inverse = 1 / S`), then readonly element code that stores one FP32
  value at `row*W + column`.

`test/compiler/warp_row_softmax_cases.py` generates
these sources, with and without `_safe_softmax`'s select and the reciprocal.
The pass checks the source, then applies the proved `loop.map_output_folds`
mapping, so the stage keeps its scalar reference (which recomputes the row
statistics per column).

Refusals: a lane count that is not the source's, warp counts outside 1 to 32,
the `serial` order, swapped tree operands, sequential combines, folds that read
the column, stale proposals and mapped stages.

## Native kernel

With contract-facts metadata, `wr_check_recipe` reconstructs the immutable
original from the mapped function. It requires 64-bit indices, a no-alias
output flag, and a caller bound with `rows - 1 <= (block/G)*grid`. The kernel:

- `row = (block/G)*block_id + thread_id/G`, `lane = thread_id mod G`;
- the fold of component 0 with the lane's captures, inside `scf.if row < rows`
  (inactive lanes keep the seeds);
- for each family `levels` `nvvm.shfl.sync bfly` steps (offsets `G/2 .. 1`,
  mask `-1`, clamp 31) executed by every lane of the warp; a lane whose offset
  bit is set combines `op(received, own)`, otherwise `op(own, received)`;
- the term of component 0 between the two families, the finish once per lane;
- for every owned column `lane + G*k` the element code and its store.

## Proof

`spec/machine/OrderedWarpRow.v` defines one row's machine: per-lane loops,
dependent family seeds, oriented exchanges, per-lane publication of the owned
columns, and the launch with its physical decode. `analyses/warprow` proves

- every lane holds the source root after the oriented exchanges, for any
  operation (`warp_row_combine_level`, `warp_row_all_lanes_root`), and the
  partners stay in the row segment (`warp_row_peer_in_segment`);
- every finite maximal launch finishes, and its log writes the source words of
  every output exactly once (`warp_row_physical_bytes`);
- the fold projection for `G` components (`wr_fold_lanes`), the column
  independence of the lane update (`wr_update_frame`), the statistics, terms,
  finish and element (`wr_tail_execution`), the per-output store
  (`wr_event_store_payload`) and the complete kernel byte refinement
  (`wr_kernel_launch_bytes`).

`framework/SourceWarpRowAdmission.v` proves
`source_api_warp_row_physical_admission` from the public session admission:
for every caller accepted by the immutable contract, the selected plan's
machine has a finished execution, and every finite maximal execution leaves
the original source's final allocation bytes, including inactive outputs. The
strict audit lists the new declarations, which close without axioms.

The `tree` order adds no premise: the native execution boundary is the PTX
`shfl.sync.bfly` correspondence and the scalar/MLIR/LLVM/PTXAS/CUDA backend
correspondence already used by `loop.warp_fold_tree`.

## Checks

```bash
KCERT_TEST_EXECUTABLE=<compiler>/public-native/source_core \
  python3 test/compiler/test_warp_row_softmax_source_api.py
python3 test/local/check_warp_row_softmax_native.py --executable <compiler> --output outputs/warp-row-native
```

## Results (A100)

Native matrix (`test/local/check_warp_row_softmax_native.py`): 312 callers over widths 16, 32, 48, 49, 64, `G` = 1,
2, 4, 16, 32, divide/reciprocal and `_softmax`/`_safe_softmax`, activity 0, 1, `rows - 1`, `rows`: every allocation
and guard byte equal to the modeled source (exact bytes for ordinary and finite-special inputs, the NaN relation
for NaN and infinity inputs). `check_stage` (`KCERT_SOFTMAX_ROLE=whole --kinds softmax_row`) on KernelBench L3-043, L3-045, L3-046, and L3-047:
every stage allclose (at most 0.0004 of the 1e-4 tolerance), inputs and guards unchanged.

CUDA-graph times (ms, median of 60 replays of 20 launches; reciprocal, eight warps per block):

| Shape | torch | two-pass plan | `softmax_row` default | plan |
| --- | ---: | ---: | ---: | --- |
| L3-043 `[524288, 512]` | 1.311 | 2.026 | 1.424 | G 32, 4 x 4 |
| L3-045 `[32768, 512]` | 0.087 | 0.143 | 0.095 | G 32, 4 x 4 |
| L3-046 `[204800, 48]` | 0.059 | 0.093 | 0.060 | G 8, 6 x 1 |
| L3-047 `[204800, 32]` | 0.041 | 0.065 | 0.041 | G 8, 4 x 1 |

The element code reloads `x` (the source's own load) instead of reusing the fold's registers, which costs about
8% against torch at width 512.

## Order `single` (v2)

```python
c.apply(c.propose('loop.warp_row_softmax', [], integers=[G, warps], strings=['single']))
```

The `single` order is torch's `softmax_warp_forward` order with a per-row reciprocal: a maximum pass, `e = exp(x - M)`
once per element kept in registers and summed, then `e * (1/S)` (or `e / S`). It is a strict FP32 reorder of the
construction ('reordered', gated at 1e-4).

### Source form

`test/compiler/warp_row_softmax_cases.single_source` and `family_softmax.single_row_source` generate it. Per column
of row `r` (`W = G*T`, packet 1):

- a readonly fold over the `T` steps with `G` FP32 carries from `-inf`: component `j` of step `k` loads
  `x[r*W + k*pitch + j]` (`pitch` and the lane column `j` are root constants) and takes Level 1's four-instruction
  `max_step`;
- the maximum tree `node[j] = maxstep(node[j], node[j+h])`, `h = G/2 .. 1`, giving `M`;
- a second readonly fold with `G` carries from `+0`: the same words, `b = b + exp(x - M)` (subtract, the declared
  `fp32-exp-approx/v1` exponential, add);
- the sum tree `node[j] = node[j] + node[j+h]` giving `S`, a row finish (`inverse = 1 / S` with `reciprocal`);
- the element code: the head `index = base + column; x = load x[index]; d = x - M; e = exp d`, then the rest
  (`e * inverse` or `e / S`, `_safe_softmax`'s select) and the store at `index`.

The pass requires `pitch = G` and `T*pitch = W` (every lane's step-`k` word is the word of its owned column
`k*G + lane`) and `T <= 64`. Refusals: `tree` proposals on `single` sources and the reverse, packets above 1, a lane
count that is not the source's.

### Native kernel

`wrs_check_recipe` reconstructs the immutable original from the mapped function (two folds in the column body).
Each lane, for row `(block/G)*block_id + thread_id/G`:

- inside `scf.if row < rows`, the first fold's component zero unrolled over the steps with the lane's column: the
  `T` loads (kept as `scf.if` results) and the `max_step` chain;
- the oriented `shfl.sync bfly` maximum tree of v1, giving `M` in every lane;
- outside the guard, the second fold's component zero on the kept words: `e_k = exp(x_k - M)` and the sum chain;
- the oriented sum tree, the finish once per lane;
- inside the guard, for every owned column `k*G + lane`: the element rest on `e_k` and the store at the kept
  step-`k` address (the first fold's index, yielded with the words).

Every printed primitive is a decoded source primitive with fresh names. One exponential per element; the row is
read once.

### Proof

The machine is v1's `spec/machine/OrderedWarpRow.v`, unchanged, instantiated in closed form (`wrs_machine`):

- the lane update is `wrs_lane_step WrsMax`: `max_step(carry, x[r*W + k*pitch + lane])` on the caller snapshot;
- family 1's seed is `wrs_lane_words WrsSum`: the lane's sum of `exp(x - M)` over the same words, with
  `M = nth 0 roots`;
- the payload of output `r*W + c` is the element rest on the word `exp(x[r*W + c] - M)`, the roots and the finish
  words.

So the printed text is the machine's image: with `pitch = G` the kept word of step `k` is the word of column
`k*G + lane`. `analyses/warprow` proves:

- `wrs_iteration` and `wrs_fold_run` (`WarpRowSingleFold.v`): a fold whose body is exactly the checked template
  (`wrs_body_code`) ends with every component's closed-form lane word;
- `wrs_mid_execution` and `wrs_tail_execution` (`WarpRowSingleTail.v`): the maximum and sum trees bind their
  oriented roots, and the stored value is the rest evaluated on the head's word;
- `wrs_event_store_payload` (`WarpRowSingleEvent.v`) and `wrs_kernel_launch_bytes` (`WarpRowSingleKernel.v`):
  every complete source execution writes every output's closed-form payload, and every finite maximal execution
  of the machine leaves the same bytes; v1's `warp_row_physical_bytes` gives termination and coverage;
- `wrs_source_checkb_sound`, `wrs_kernel_checkb_sound` (`WarpRowSingleCheck.v`) and `wrs_check_recipe_sound`.

`framework/SourceWarpRowSingleAdmission.v` proves `source_api_warp_row_single_physical_admission`, with the same
shape as v1's. The `single` order adds no premise: it uses the same PTX `shfl.sync.bfly` correspondence and the
scalar/MLIR/LLVM/PTXAS/CUDA backend correspondence. The strict audit lists the new declarations; they close
without axioms.

### Results (A100, compiler `wrs-v2-171a7af7`)

Native matrix (`test/local/check_warp_row_softmax_native.py --order single --variants corners --warps 2`): 168 callers
over 14 kernels (widths 16, 32, 48, 49, 64, 128; `G` = 1, 2, 4, 8, 16, 32; (divide, `_softmax`) and (reciprocal,
`_safe_softmax`); activity 0, 1, `rows - 1`, `rows`; ordinary, finite-special and special inputs): every allocation and
guard byte equal to the modeled source (exact bytes for 112 callers, the NaN relation for the 56 with NaN or infinity).
`check_stage` (`KCERT_SOFTMAX_ROLE=whole --kinds softmax_row`, with and without `--special`) on KernelBench L3-043, L3-045, L3-046, and L3-047:
every stage allclose (at most 0.0004 of the 1e-4 tolerance; NaN and infinity positions equal under `--special`),
inputs and guards unchanged. `test/compiler/test_warp_row_softmax_source_api.py` covers G = 1 to 32 (W 16 to 64),
`_softmax`/`_safe_softmax`, divide and reciprocal, activity 0, 1 and `rows`, the refusals and replay.

CUDA-graph times (ms, median of 60 replays of 20 launches; reciprocal, eight warps per block):

| Shape | torch | `tree` (v1) | `single` (v2) | registers v1 / v2 | v2 ÷ torch | plan |
| --- | ---: | ---: | ---: | --- | ---: | --- |
| L3-043 `[524288, 512]` | 1.311 | 1.423 | 1.280 | 32 / 64 | 1.02× | G 32, 16 x 1 |
| L3-045 `[32768, 512]` | 0.088–0.090 | 0.095 | 0.085 | 32 / 64 | 1.03–1.06× | G 32, 16 x 1 |
| L3-046 `[204800, 48]` | 0.059 | 0.061 | 0.051 | 30 / 32 | 1.14× | G 8, 6 x 1 |
| L3-047 `[204800, 32]` | 0.041–0.042 | 0.041 | 0.036 | 28 / 28 | 1.15–1.18× | G 8, 4 x 1 |

Error from torch: 0.000055 of the tolerance on L3-043 and L3-045, 0.00052 on L3-046, 0.00079 on L3-047; from `tree`
0.000037–0.0008. With special values (L3-045, L3-047) the non-finite and NaN positions equal torch's; `single` stays at
0.085 and 0.036 ms.

## Packet lanes and wide single-order rows

The packet single-order checker extends the retained-word path to packet 1/2/4
and at most 512 words per lane. A source must explicitly fold each lane's words
at `row*W + step*(G*P) + lane*P + word`, in step-then-word order, and cover the
full row (`count*pitch=W`, `pitch=G*P`). Existing packet 1 sources and theorem
statements are retained. The ownership/publication generalization lives in
analyses; the trusted physical control machine is unchanged, and admission
observes its log through the proved row-address permutation.

Packet 4 can use checked vector transport. The emitter checks the actual renamed
scalar memory instruction shapes and uses the existing target capability and
actual pointer alignment/range guard; scalar fallback preserves callers with
only fp32 alignment. Packet 2 remains a scalar control. Caller load/value/store
certificates are derived from accepted source execution and the original input
contract, including inactive-row and allocation frames. Brief validation passes
96 aligned/fallback source-exact native cases, 64 wide cases and captured
softmax stages L3-043 and L3-045–L3-047. Retained-word kernels spill at 8192/16384 columns and are slower
than their paired Torch references; the experimental reload variant is not
selected by this proved printer. These stage checks do not establish full-model
forward coverage.

The separate total-element index bound below 2^31 is unchanged. Wide row support
does not admit L3-031's complete tensor when its total element count reaches 2^31.
