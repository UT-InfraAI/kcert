# Pass catalogue

This page lists the registered KCert passes, graph rewrites (`expand`, `fuse`), and certified subgraph lowerings by purpose.
Click any pass name to open its standalone reference page under [`docs/passes/`](../passes/README.md) with exact signature, parameter constraints, input/output IR, and error codes.
Use [Pipeline Session API](pipeline-session.md) or [Python API](api.md) to apply them.

## What every pass guarantees

A pass is a rewrite with a checker.
When you call `lower` / `apply`, the checker proves the pass premises for the **current** candidate.
If the premises hold, the compiler builds a checked step with these properties:

- **Admission.** The new candidate executes completely and validly for every caller that the original contract permits.
- **Refinement.** The new candidate preserves the observations of the original source. Composition always relates the candidate to the immutable original source, not only to the previous step.
- **Signature.** The caller parameters and the caller domain do not change.

Passes fall into two numerical classes:

| Class | Meaning |
| --- | --- |
| **Exact** | Every output word equals the source output word. The pass adds zero numerical error |
| **Numerical** | The pass changes rounding, for example by reordering a reduction. It requires an explicit numerical policy, and a proof bounds each output's error within a budget derived from the original source |

Some passes also rely on a named **device premise**: a stated hypothesis about a GPU instruction, such as TF32 tensor-core rounding.
The [trust boundary](../concepts/trust-boundary.md) lists these premises.

!!! note "Calling conventions"
    All registered passes use version `1` and stage `normalized-gpu`.
    "Empty sites" means `at=[]` (`sites=[]`); the compiler finds the site itself.
    The live registry of your build is in `compiler.description["registry"]`.

## Graph rewrites (`expand` and `fuse`)

Graph rewrites transform unlowered `serial` stages into new `serial` stages before GPU lowering.

| Rewrite | Kind | What it does |
| --- | --- | --- |
| [`expand.bn_split_stats`](../passes/expand.bn_split_stats.md) | `expand` | Split BatchNorm statistics accumulation into parallel partial sums and final reduction |
| [`expand.collapse_conv_transpose_mean`](../passes/expand.collapse_conv_transpose_mean.md) | `expand` | Collapse transposed-convolution + channel/spatial mean epilogue into a fused reduction |
| [`expand.nhwc_layout`](../passes/expand.nhwc_layout.md) | `expand` | Insert checked NCHW → NHWC input and KRSC weight layout-conversion stages around a convolution |
| [`expand.pack_phase_weights`](../passes/expand.pack_phase_weights.md) | `expand` | Pre-pack stride-2 transposed-3D-conv phase weights for `contraction.tf32_phase_blocktap` |
| [`expand.round_tf32_rna`](../passes/expand.round_tf32_rna.md) | `expand` | Rewrite a plain-FP32 contraction stage into TF32-RNA-rounded form (`tf32-rna/v1`) |
| [`expand.space_to_depth`](../passes/expand.space_to_depth.md) | `expand` | Transform strided convolution into space-to-depth layout for dense GEMM/conv lowering |
| [`expand.split_k`](../passes/expand.split_k.md) | `expand` | Partition a contraction's K dimension into partial slices plus a checked reduction stage (`fp32-split-k/v1`) |
| [`expand.winograd_f2x2`](../passes/expand.winograd_f2x2.md) | `expand` | Decompose a 3×3 convolution into Winograd F(2×2, 3×3) transform, batched GEMM, and inverse transform stages (`fp32-winograd-f2x2/v1`) |
| [`fuse.horizontal`](../passes/fuse.horizontal.md) | `fuse` | Fuse two adjacent independent serial stages with identical loop nests into one stage |
| [`fuse.inline_producer`](../passes/fuse.inline_producer.md) | `fuse` | Inline a serial elementwise producer stage directly into its consumer stage |
| [`fuse.same_group`](../passes/fuse.same_group.md) | `fuse` | Fuse adjacent group-indexed serial stages sharing the same reindexed group loop |
| [`fuse.same_index`](../passes/fuse.same_index.md) | `fuse` | Fuse an adjacent producer and consumer sharing the same loop nest and element indexing |

## Operand and scheduling passes

These passes make small exact changes to a serial or compiler-owned body.
Most have no performance effect alone; they prepare a body for other passes.

| Pass | What it does | Parameters |
| --- | --- | --- |
| [`integer.add.swap`](../passes/integer.add.swap.md), [`integer.multiply.swap`](../passes/integer.multiply.swap.md) | Exchange the operands of one integer addition or multiplication | Instruction path |
| [`memory.store.sink`](../passes/memory.store.sink.md) | Move one store past the next pure instruction or a separated load | Store path |
| [`memory.load.hoist`](../passes/memory.load.hoist.md) | Move a load one position earlier past independent arithmetic | Path of the first instruction of the pair |
| [`sequence.readonly.swap`](../passes/sequence.readonly.swap.md) | Exchange two adjacent independent instructions (index arithmetic, arithmetic or loads) | Path of the first instruction of the pair |
| [`sequence.schedule`](../passes/sequence.schedule.md) | Apply a script of the three moves above with one final admission | Common body path; positions; one mode string per position (`store-sink`, `load-hoist`, `readonly-swap`) |
| [`source.transform_sequence`](../passes/source.transform_sequence.md) | Apply 1 to 256 base-catalogue passes atomically as one step | Encoded list of passes |
| [`loop.unroll_hint`](../passes/loop.unroll_hint.md) | Add an LLVM unroll-count annotation to a loop. LLVM decides whether to unroll | Loop path; `[count]`, 2 to 64 |

Scheduling moves check independence from decoded SSA operands and the contract's separation clauses.
Store pairs, moves across control flow, and sites inside transport nodes are refused.

## Index passes

| Pass | What it does | Parameters |
| --- | --- | --- |
| [`index.zero.replace`](../passes/index.zero.replace.md) | Replace `base + 0` with the existing base in one memory index | Memory path; `[existing_base_id]` |
| [`index.lanes.rematerialize`](../passes/index.lanes.rematerialize.md) | Recompute the eight lane indices of an adjacent memory group from fresh sums | Group path; `[base_id, fresh_base, 8]` |
| [`index.narrow_readonly`](../passes/index.narrow_readonly.md) | Compute source-bounded index arithmetic in unsigned 32-bit integers, then widen the result | Loop path; `[32]`; optional string `wide_sums` keeps additions 64-bit |
| [`index.factor_tiled_quotient`](../passes/index.factor_tiled_quotient.md) | Factor an index quotient inside a canonical ordered worker tile | Wrapper path; `[width, stride, divisor_identity]` |

The checker derives every bound from the contract and the enclosing loops.
A coincidental equality in the witness caller is not accepted as evidence.

## Mapping passes

These passes distribute serial work across GPU threads and blocks.
All are exact.

| Pass | Input | Parameters |
| --- | --- | --- |
| [`loop.parallelize`](../passes/loop.parallelize.md) | A flat, independent, unit-step elementwise loop with direct induction-index accesses | Loop path; `[grid_x, block_x]` |
| [`loop.vectorize`](../passes/loop.vectorize.md) | A loop mapped by `loop.parallelize`. Groups 4 or 8 consecutive elements into 16-byte transports, with alignment guards, scalar fallback and a scalar tail | Mapped loop path; `[4]` or `[8]` |
| [`loop.map_rectangular`](../passes/loop.map_rectangular.md) | Two independent loops (rows, columns) with readonly row setup and a constant pitch. Rows go to blocks, columns to threads | Outer loop path; `[grid_x, block_x]` |
| [`loop.output-group`](../passes/loop.output-group.md) | Independent rows with affine grouped stores `row * width + lane` | Row loop path; `[grid_x, block_x]` |
| [`loop.map_output_folds`](../passes/loop.map_output_folds.md) | Independent outputs, each computed by a readonly serial fold (a reduction). Maps outputs to threads and keeps each fold in source order | Outer loop path; `[grid_x, block_x]` |
| [`loop.map_output_folds_tiled`](../passes/loop.map_output_folds_tiled.md) | As above, with output columns split across several blocks per batch (also supports strided/multi-slot stores) | Outer loop path; `[groups, block_x, column_tiles]`; optional static-launch string |
| [`loop.map_output_folds_lanes`](../passes/loop.map_output_folds_lanes.md) | As above, with 2D lane owners on a 1D launch | Outer loop path; `[row_groups, column_tiles, row_lanes, column_lanes]` |
| [`loop.map_group_pipeline`](../passes/loop.map_group_pipeline.md) | Multi-stage fused group pipeline lowered onto one cooperative workgroup per group | Outer group loop path; launch parameters |
| [`loop.stage_row_scans`](../passes/loop.stage_row_scans.md) | Carried strict-FP32 row scan (`cumsum`, `masked_cumsum`) staged across warps | Outer row loop path; `[rows_per_wg, chunks_per_tile]` |
| [`loop.persistent_rnn`](../passes/loop.persistent_rnn.md) | Persistent GRU/LSTM recurrence with proved grid-barrier synchronization | Empty sites; `[units, groups, threads]` |
| [`loop.register_product`](../passes/loop.register_product.md) | An exact private output product from a 2D mapped output loop | Outer loop path; four integers (member and maximum rows and columns) |
| [`loop.tile_serial`](../passes/loop.tile_serial.md) | Group a serial loop's iterations in source order, with a cleanup tail | Loop path; `[width, stride]`, width 2 to 64 |
| [`loop.reindex`](../passes/loop.reindex.md) | Split a serial loop into groups of consecutive iterations (mode 0), or coalesce a perfect nest into one flat loop (mode 2), for group-form fusion | Loop path; `[0, width, stride]`, width 2 to 1048576; or `[2]` |
| [`loop.tile_ordered`](../passes/loop.tile_ordered.md) | The same grouping for a strided worker loop of a compiler-owned stage | Worker path; `[width, stride]`, width 2 to 64 |

`loop.parallelize` proves that each source iteration has exactly one owner, that owners do not conflict, and that reordering independent iterations preserves the complete caller memory.
Nested loops and reductions need the fold-mapping passes instead.

## Compiler-owned stage passes

A compiler-owned stage is a GPU launch whose scratch memory and complete execution certificate the compiler constructs.
These passes act on such stages and are exact.

| Pass | What it does | Parameters |
| --- | --- | --- |
| `source.own_complete_launch` | Re-present an admitted complete launch as an owned stage, so owned-stage passes can apply | None |
| [`gpu.coarsen_participants`](../passes/gpu.coarsen_participants.md) | Assign the work of several original threads to one physical thread | `[factor]` |
| [`gpu.coalesce_workgroups`](../passes/gpu.coalesce_workgroups.md) | Combine adjacent workgroups into one larger workgroup | `[groups]` |
| [`loop.fuse_current_readonly_members`](../passes/loop.fuse_current_readonly_members.md) | Fuse the reduction loops of two coarsened members, keeping separate bodies | None |
| [`loop.fuse_current_readonly_flat_members`](../passes/loop.fuse_current_readonly_flat_members.md) | Fuse them into one common scope, so `floating.pack_half2` can pair their arithmetic | None |
| [`memory.readonly_cache`](../passes/memory.readonly_cache.md) | Copy one dense readonly I32/FP32 view into workgroup scratch behind one barrier; guarded loads keep the global fallback | `[argument_position]` |
| [`memory.constant_lookup`](../passes/memory.constant_lookup.md) | Replace a 15-entry compare/select chain with a guarded workgroup table | None |
| [`floating.ordered_shared_tree`](../passes/floating.ordered_shared_tree.md) | Evaluate an ordered FP32 tree of published partials in warp zero with shuffles, with no reassociation | None |

## Reduction passes

| Pass | Class | What it does | Parameters |
| --- | --- | --- | --- |
| [`floating.ordered_max`](../passes/floating.ordered_max.md) | Exact | Compact an exact FP32 max suffix with first-tie, last-NaN selection | Loop path |
| [`loop.warp_fold_tree`](../passes/loop.warp_fold_tree.md) | Exact | Map families of 32 independent FP32 carries to one warp per output, joined by the source's own power-of-two tree | `[32, warps]` |
| [`loop.reduce_i32_subgroup`](../passes/loop.reduce_i32_subgroup.md) | Exact | Partition an i32 fold across a 32-lane warp, four outputs per 128-thread block | `[32]` |
| [`loop.distribute_carries`](../passes/loop.distribute_carries.md) | Exact | Distribute 32 independent FP32 carries and publish partials | Outer, row and fold paths; `[rows, columns, group, shift]` |
| [`loop.warp_row_softmax`](../passes/loop.warp_row_softmax.md), [`loop.warp_row_layernorm`](../passes/loop.warp_row_layernorm.md) | See docs | Map each row of a row softmax or LayerNorm to a warp subgroup | `[lanes, warps]` (see [warp-row softmax](https://github.com/ut-infraai/kcert/blob/main/docs/WARP_ROW_SOFTMAX.md)) |
| [`parallel-half-dot-fp16`](../passes/parallel-half-dot-fp16.md) | Numerical | Split an FP16-product, FP32-accumulate dot product across lanes, under policy `fp16-rounded-dot/v1` | Original dot path; `[lanes]` |
| [`parallel-half-dot-fp16-tree`](../passes/parallel-half-dot-fp16-tree.md) | Numerical | As above, joined with a balanced FP32 tree | Original dot path; `[lanes]` |
| [`parallel-bf16-dot`](../passes/parallel-bf16-dot.md), [`parallel-bf16-dot-tree`](../passes/parallel-bf16-dot-tree.md) | Numerical | Split a BF16-product, FP32-accumulate dot product across lanes (flat or balanced tree) | Original dot path; `[lanes]` |
| [`floating.reassociate_fma_carries`](../passes/floating.reassociate_fma_carries.md) | Numerical | Interleave a serial FP32 FMA fold into several carries with a balanced join, under `fp32-reassociated-fma/v1` | `[root, outer, row]`; `[lanes]`, power of two, 2 to 1024 |

Numerical reductions consume a per-output error budget derived from the original source.
`compiler.output_budgets(caller)` reports it.
See [numerical correctness](../concepts/numerics.md).

## Arithmetic and packing passes

| Pass | What it does | Requirement |
| --- | --- | --- |
| [`floating.half-dot.fma`](../passes/floating.half-dot.fma.md) | Replace the add of a widened FP16 product with an exact FP32 FMA | Recognized FP16 operand prefix |
| [`floating.bf16-dot.fma`](../passes/floating.bf16-dot.fma.md) | Fuse the widened BF16 product and FP32 add when the product exponent is in range. Preserve the split operations otherwise | Recognized BF16 operand prefix |
| [`floating.pack_half2`](../passes/floating.pack_half2.md) | Pair two adjacent independent FP16 or BF16 adds or multiplies into one packed operation | Packed target capability for the format |
| [`integer.pack_int4_decode`](../passes/integer.pack_int4_decode.md) | Pair two adjacent i32-to-FP16 nibble conversions into one packed decode | Packed FP16 capability; 64-bit indices |
| [`integer.pack_int4_fp32`](../passes/integer.pack_int4_fp32.md) | Decode raw INT4 pairs to FP32 with packed FP16 arithmetic | Packed FP16 capability; 64-bit indices |
| [`integer.packed_dot4`](../passes/integer.packed_dot4.md) | Emit one packed signed-byte dot product for four products | — |
| [`integer.ternary_dot16`](../passes/integer.ternary_dot16.md) | Emit four packed dots for sixteen two-bit-weight products | — |
| [`memory.fp16.pack`](../passes/memory.fp16.pack.md) | Group eight adjacent FP16 or BF16 accesses into a guarded 16-byte transport | Canonical index prefix; parameter `[8]` |
| [`memory.fp16.vector_load`](../passes/memory.fp16.vector_load.md) | Replace each run of eight consecutive FP16 or BF16 loads with a guarded 16-byte load | 64-bit indices |

These passes keep the original scalar sequence as the meaning of the packed operation, so the decoded program is unchanged.
Each keeps a scalar fallback when the alignment guard fails.

## Contraction passes (GEMM and convolution)

Contraction passes map an ordered GEMM or convolution onto tiled CUDA-core or tensor-core kernels.

| Pass | Source | Arithmetic | Device premise |
| --- | --- | --- | --- |
| [`contraction.ordered_fp32_tiles`](../passes/contraction.ordered_fp32_tiles.md) | Serial ordered FP32 GEMM (FMA or multiply/add) | FP32 CUDA cores, exact | None |
| [`contraction.ordered_fp32_tiles_balanced`](../passes/contraction.ordered_fp32_tiles_balanced.md) | Same, with a smaller second tile for the last wave of blocks | Exact | None |
| [`contraction.ordered_fp32_tiles_epilogue`](../passes/contraction.ordered_fp32_tiles_epilogue.md) | GEMM followed by a straight-line FP32 epilogue before the store | Exact | None |
| [`contraction.ordered_fp32_conv`](../passes/contraction.ordered_fp32_conv.md) | Strict FP32 2D/3D convolution, or a transposed convolution in gather form | Implicit GEMM, exact | None |
| [`contraction.ordered_fp32_conv_epilogue`](../passes/contraction.ordered_fp32_conv_epilogue.md) | Convolution with a checked scalar epilogue | Exact (one epilogue uses a declared approximate `exp`) | None |
| [`contraction.ordered_fp32_conv_tail`](../passes/contraction.ordered_fp32_conv_tail.md) | Convolution with a checked affine scalar tail | Exact | None |
| [`conv.depthwise_nhwc`](../passes/conv.depthwise_nhwc.md) | Depthwise 2D convolution in NHWC layout | FP32 CUDA cores, exact | None |
| `contraction.winograd_f2x2_3x3` | 3×3 convolution with even output extents | Numerical, per-output budget | None |
| [`contraction.tf32_mma`](../passes/contraction.tf32_mma.md) | Conv1d or unit-stride 2D/3D convolution with `tf32-rna/v1` operands | TF32 tensor cores, per-output budget | TF32 `mma.sync` conformance |
| [`contraction.tf32_mma_gemm`](../passes/contraction.tf32_mma_gemm.md), [`contraction.tf32_mma_gemm_epilogue`](../passes/contraction.tf32_mma_gemm_epilogue.md) | Single-TF32 GEMM, optionally batched, optionally with an epilogue | TF32 tensor cores | TF32 `mma.sync` conformance |
| [`contraction.tf32_phase_blocktap`](../passes/contraction.tf32_phase_blocktap.md) | Packed stride-2 transposed 3D conv (`expand.pack_phase_weights`) with value premises | TF32 tensor cores, block-tap order | TF32 `mma.sync` conformance |
| [`contraction.tf32_phase_epilogue`](../passes/contraction.tf32_phase_epilogue.md), [`contraction.tf32_phase_staged`](../passes/contraction.tf32_phase_staged.md) | Strided transposed-convolution phase lowerings (with epilogue or staged) | TF32 tensor cores | TF32 `mma.sync` conformance |
| [`contraction.tf32_row_conv_epilogue`](../passes/contraction.tf32_row_conv_epilogue.md), [`contraction.tf32_row_conv_interleave`](../passes/contraction.tf32_row_conv_interleave.md), [`contraction.tf32_row_packed`](../passes/contraction.tf32_row_packed.md) | Row-run Conv2d / Conv+epilogue variants (`a100@v0`) | TF32 tensor cores | TF32 `mma.sync` conformance |
| [`contraction.tf32_window_narrow`](../passes/contraction.tf32_window_narrow.md), [`contraction.tf32_window_prerounded`](../passes/contraction.tf32_window_prerounded.md), [`contraction.tf32_window_prerounded_periodic`](../passes/contraction.tf32_window_prerounded_periodic.md) | Windowed Conv2d variants (`a100@v0`) | TF32 tensor cores | TF32 `mma.sync` conformance |
| [`contraction.split_tf32_mma`](../passes/contraction.split_tf32_mma.md), [`contraction.split_tf32_conv`](../passes/contraction.split_tf32_conv.md) | 3-FMA split-TF32 GEMM and convolution | Split-TF32 tensor cores | TF32 `mma.sync` conformance |
| [`contraction.tf32_wgmma`](../passes/contraction.tf32_wgmma.md) | TF32 GEMM or 2D/3D convolution on `h100@v0` | Hopper `wgmma` | Hopper `wgmma` conformance |
| [`contraction.bf16_mma_gemm`](../passes/contraction.bf16_mma_gemm.md) | BF16 tensor-core GEMM (`bf16-dot-native/v1`) | BF16 `mma.sync` | BF16 `mma.sync` conformance |
| [`contraction.fp8_block_mma_gemm`](../passes/contraction.fp8_block_mma_gemm.md) | Block-scaled FP8 (`e4m3`) GEMM on `h100@v0` (`fp8-block-gemm-native/v1`) | Hopper FP8 `wgmma` | Hopper FP8 `wgmma` conformance |

FP32 contraction passes have **no** device premise: the proof is exact.
TF32 passes run under a numerical policy such as `a100-tf32-mma/v1` or `h100-wgmma-tf32/v1` and depend on a measured device premise for the tensor-core instruction.
See [tensor cores and GEMM](../guides/tensor-cores.md).

## Certified subgraphs

Certified subgraph lowerings replace a contiguous slice of 1–8 verified serial stages with a single fused kernel via `session.lower_subgraph(...)`.

| Subgraph | Targets | What it lowers |
| --- | --- | --- |
| [`attention.fused_online_sdpa`](../passes/subgraph.attention.fused_online_sdpa.md) | `a100@v0`, `h100@v0` | Fused scaled dot-product attention (`Q @ K^T → online softmax → @ V`) |
| [`attention.online_softmax`](../passes/subgraph.attention.online_softmax.md) | `a100@v0`, `h100@v0` | Contiguous `row_max → exp_sum → normalize` (`softmax`, `log_softmax`, `logsumexp`) |
| [`contraction.tf32_mma_bmm`](../passes/subgraph.contraction.tf32_mma_bmm.md) | `a100@v0` | Batched TF32 matrix product (with grouped broadcast `g >= 1` on `B`) |
| [`contraction.strided_leaf`](../passes/subgraph.contraction.strided_leaf.md) | `h100@v0` | Strided leaf contraction / gather-dot on Hopper |
| [`cta.norm`](../passes/subgraph.cta.norm.md) | `h100@v0` | CTA-level LayerNorm / GroupNorm / RMSNorm |
| [`cta.stable_row`](../passes/subgraph.cta.stable_row.md) | `h100@v0` | Numerically stable CTA row softmax / log-softmax |
| [`reduction.cta_row_reduce`](../passes/subgraph.reduction.cta_row_reduce.md) | `a100@v0`, `h100@v0` | Wide-row reductions, norms, and elementwise+reduction chains (1–8 contiguous stages) |

## Memory, cache hints, and proved emitters

| Pass / API | Targets | What it does |
| --- | --- | --- |
| [`memory.cache_hint`](../passes/memory.cache_hint.md) | `a100@v0`, `h100@v0` | Attach proved L1/L2 eviction and cache hints (`L1::evict_*`, `L2::*`) to global loads and `cp.async` without changing semantics |
| `kcert.hopper.emit_hopper_wgmma` | `h100@v0` | Direct proved `sm_90a` emitters for `fp16-ss`, `fp16-rs`, `fp16-rs-f16acc`, 3-WG `pingpong-stmatrix`, and `multicast-2x2`/`4x2`/`4x4` |
| `kcert.emitters` / `Session.emit_proved` | `a100@v0`, `h100@v0` | Direct proved emitters for cache-hinted loads/`cp.async`, A100 scalar approx, packed `f16x2`/`bf16x2` ALU, `S >= 2` `cp.async` rings, warp vote/compaction, INT8 `mma`/`wgmma`, INT4 `mma`, 2:4 sparse `mma.sp`, FP64 DMMA, atomics/TMA-reduce, 2–16 CTA cluster DSMEM, and DRF-RA scoped sync |

## Combine passes

- Make each proposal from the current candidate immediately before you apply it.
- Apply graph rewrites (`reorder`, `prune_dead`, `fuse`, `expand`) on unlowered `serial` stages first.
- Apply operand and index passes before mapping passes (never apply `loop.unroll_hint` or `index.narrow_readonly` before `loop.parallelize` or `contraction.*`).
- `loop.vectorize` needs the mapped stage that `loop.parallelize` produces.
- Owned-stage passes need an owned stage, for example from `parallel-half-dot-fp16` or `source.own_complete_launch`.
- Checkers refuse a second application to their own result.

## Further reading

- [Pipeline Session API](pipeline-session.md) and [Python API and CLI](api.md): how to call `lower`, `expand`, `fuse`, and `lower_subgraph`.
- [Per-pass reference directory (`docs/passes/`)](../passes/README.md): standalone reference files + `build_reference.py` filtered manual generator.
- [Verified pass catalogue (maintainer manual)](https://github.com/ut-infraai/kcert/blob/main/docs/VERIFIED_PASSES.md): before/after programs, proof files and theorem names for each pass.
- [`src/forms/`](https://github.com/ut-infraai/kcert/tree/main/src/forms): one directory per pass, most with a README.
- [Supported features and limits](support.md).
