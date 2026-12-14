# TF32 tensor-core Conv1d contraction

`contraction.tf32_mma/v1`
maps a Conv1d source that spells TF32 rounding explicitly. In a session bound to
the declared policy `a100-tf32-mma/v1`, native emission selects an A100
`mma.sync` TF32 kernel. Its outputs are proved to stay within a declared
per-output budget of the source, under a named device premise.

```python
c = Compiler(source, contract, witness, device=device, numerical_policy='a100-tf32-mma/v1')
c.apply(c.propose('contraction.tf32_mma', [], integers=[grid]))
mlir, replay = c.artifact(argument_metadata='contract-facts')
```

## Source form and policy

The source is a Conv1d with both operands rounded by `tf32-rna/v1`. For
an FP32 word `v`, `tf32-rna/v1` gives `0x7fc00000` when `v` is NaN and
`(v + 0x1000) & 0xffffe000` otherwise. The rounding is written as integer
operations:

```mlir
%wb = arith.bitcast %w : f32 to i32
%wm = arith.andi %wb, %magnitude : i32        // 0x7fffffff
%wn = arith.cmpi ugt, %wm, %infinity : i32    // 0x7f800000
%wa = arith.addi %wb, %half : i32             // 0x1000
%wk = arith.andi %wa, %keep : i32             // 0xffffe000
%ws = arith.select %wn, %canonical, %wk : i32 // 0x7fc00000
%wr = arith.bitcast %ws : i32 to f32
```

Output `(b, oc, j)` starts from `+0` and applies `TERMS = IC*KW` FP32 FMAs
`acc = fma(rna(w[oc,ic,k]), rna(x[b,ic,j+k]), acc)`, with `ic` outer and `k`
inner. The row index is `r = b*OC + oc`, and the rows are bounded by a caller
scalar.

`analyses/tf32mma/Tf32SourceTemplate.v` checks every instruction against this
template, ignoring only scalar properties, which affect schema validation alone.

The pass requires:

- `OC` a multiple of 16, at most 512;
- `IC` a multiple of 8;
- `1 <= KW <= 5`, `KW <= L` and `IC*KW <= 4096`;
- 64-bit indices and one integer `grid` (1 to 65535).

It applies the proved `loop.map_output_folds` mapping with `[grid; 32*OC/16]`,
so the stage is exact and adds no numerical error.

Strict sessions are unchanged: the pass is exact there too, but emission keeps the scalar kernel.

The policy keeps exact stages. It only allows native emission to select the
TF32 recipe, and it adds the `tf32_mma` section of the numerical contract and
the `native_refinement: tf32-mma-numerical/v1` evidence.

Refused inputs:

- a source without the rounding;
- truncation instead of RNA;
- swapped channel and tap order;
- unsupported shapes;
- a grid outside the range;
- extra parameters;
- a stage that is already mapped.

## Native kernel

`emit/Tf32MmaPrinter.v` prints the kernel only when all of these hold:

- the mapped stage reconstructs the immutable original (`tc_check_recipe`, `tc_origin_matchesb`);
- the views are FP32 with unit stride;
- the output does not alias the input or the weight;
- the block has `32*OC/16` threads;
- the caller bound on `rows` keeps the last output row's start (`(rows-1)*LOUT`) and the input view under 2^31 elements.

The output view itself may have 2^31 elements or more; all index arithmetic is 64-bit.

The kernel has `grid` persistent blocks, and block `bid` takes tiles `bid, bid+grid, ...`. A tile is one batch
and 64 output positions. Warp `wp` owns output channels `16*wp .. 16*wp+15`
and keeps its A fragments (weights) in registers. The block stages the tile
window `WIN = 64+KW-1` positions (rounded up to a multiple of four) of every
input channel in static shared memory, rounded with `tf32-rna/v1`. Channels
`8cb+t` and `8cb+t+4` interleave in one row of 136 words, so one 64-bit shared
load gives both B registers of a lane.

Each step `s = channel_block*KW + tap` is one `mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32`
per 8-column group, with K order `ic*KW + tap`.

The block first evaluates a guard. Every raw weight word and every input word
of the tile window (`64+KW-1` positions) must have
magnitude bits below `0x5b800000` (2^56). If any word fails the guard, the
whole tile runs the exact scalar source chain instead.

Memory schedule (inside the printer boundary):

- the next tile is prefetched into registers without branches: an inactive or
  out-of-row word is loaded from element 0 and replaced by zero;
- when the input view is 16-byte aligned and `L mod 4 = 0` (a runtime test of
  the aligned pointer), the tile loop uses 128-bit loads; otherwise a second
  copy of the loop uses 32-bit loads;
- each warp stages half of its 16x64 outputs in shared memory and stores
  every row with 128-bit stores when the output view is 16-byte aligned and
  `LOUT mod 4 = 0`, and with guarded 32-bit stores otherwise.

For memory-bound shapes, a large `grid` (for example 16384) performs better than one block per SM.

## Proof

`spec/machine/Tf32MmaContraction.v` defines the machine:

- the PTX fragment layout;
- `tc_native_chain`, the chained instructions of one output under a device relation;
- the guard;
- the persistent launch as a relational step system that publishes each warp's 16x64 tile.

The analyses prove three results:

- **Source side.** The source run writes, for every output, the declared
  sequential TF32 chain of the caller's initial words, and nothing else changes
  (`tc_source_kernel_bytes`, `tc_source_word_value`).
- **Machine side.** A finished run exists, and every maximal run is finished
  and publishes exactly one word per output (`Tf32MmaRuns`).
- **Numerics.** For a guarded output, both the native chain and the source
  chain are bounded against the same exact ideal of TF32 products. The native
  chain is bounded by `mma_tf32_chain_error` and the source chain by
  `tf32_chain_error`. So the two words are within this bound, in units of 2^-149
  (`tc_guarded_output_related`):

  ```
  tc_output_budget = ceil((tf32_source_budget(TERMS, T) + tc_a100_budget(10*TERMS/8, T)) / 2^149)
  ```

  Here `T = sum |units(rna w) * units(rna x)|` in units of 2^-298. An
  unguarded output equals the source word.

`numerics/output/Tf32MmaNativeRefinement.v` proves
`source_api_tf32_mma_refinement` from the public session admission. For every
caller accepted by the immutable contract:

- the source's final bytes are the declared chain at every output;
- the machine has a finished run;
- every maximal run is finished and relates every published word to its source word within `tc_output_budget`.

The device premises `a100_mma_tf32_numerical_conformance` (the measured
envelope; see [the envelope](A100_TF32_MMA_NUMERICAL_ENVELOPE.md)) and
`mma_tf32_native_responds` are hypotheses, never axioms.

The strict audit closes every declaration of the machine, analyses, printer,
pass and emission without axioms. The numerical modules depend only on the
four reviewed foundations.

The correspondence between the printed MLIR and the machine model is part of the native execution boundary
([trust boundaries](SOURCE_REFINEMENT_MODEL.md)). So are the PTX fragment layout and the MLIR/LLVM, PTXAS and CUDA backend.

## 2D and 3D windows, any in-channel count

`contraction.tf32_mma/v1` also accepts a standard 2D or 3D convolution source (the template is in
`analyses/tf32conv/Tf32ConvTemplate.v`), with both operands rounded by `tf32-rna/v1`. Stride,
dilation, padding and bias are covered [below](#stride-dilation-padding-and-bias). Output `(b, oc, od, oh, ow)` applies `TERMS = IC*KD*KH*KW` FMAs in source
order `k = ((ic*KD + kd)*KH + kh)*KW + kw`.

The pass requires:

- `OC` a multiple of 8, at most 128 (with inactive A rows for `OC mod 16 != 0`, [below](#interior-tiles-inactive-a-rows-and-the-weight-pre-layout-pipeline);
  up to 4096 in channel blocks, [below](#channel-blocks-beyond-128-output-channels));
- `IC >= 1`, with no multiple-of-8 condition;
- `1 <= K* <= extent` on every axis;
- `TERMS <= 4608` (576 MMA steps).

Native geometry selection also checks workgroup memory. At 4608 terms, the 14 × 14 and 28 × 28 VGG16
3 × 3 convolutions fit the A100 profile with explicit input padding and 64 output channels per kernel.

It maps exactly with `[grid; 128]`. A Conv1d source still takes the 1D plan, and its stage is unchanged
(`tf32_mma_conv1d_stage`).

**Machine** (`spec/machine/Tf32ConvContraction.v`):

- The contraction has `ceil(TERMS/8)` chained `m16n8k8` steps over the flat source order. Indices `k >= TERMS`
  are zero on both operands.
- A tile is `OC` channels by `trows x cols` output positions of one depth plane, with `slots >= trows*cols`. An
  inactive slot reads zero.
- The guard is per tile. Every raw weight word of the tile's channel block (every weight word before the per-tile
  weight guard, [below](#per-tile-weight-guard)), and every input word read by an active output of the tile, must
  have magnitude bits below `0x5b800000`. Otherwise the tile publishes the exact source chain.

**Theorem.** `source_api_tf32_conv_refinement` (`numerics/output/Tf32ConvNativeRefinement.v`) has the same shape
as the 1D theorem, with the same two device premises as hypotheses. A guarded output is within

```
tg_output_budget = ceil((tf32_source_budget(TERMS, T) + tc_a100_budget(10*ceil(TERMS/8), T)) / 2^149)
```

of its source word, and an unguarded output equals it. `Print Assumptions` lists only the four Reals
foundations.

**Kernel** (`emit/Tf32ConvPrinter.v`, outside the proof boundary like the 1D printer):

- 128 threads per block, persistent over tiles.
- Warp layout: `1x4` warps when `OC <= 64`, `2x2` warps when `OC <= 128` and `OC mod 32 = 0`.
- 256 slots when shared memory allows, else 128.
- The contraction streams in chunks of 16 indices through a three-stage `cp.async` pipeline. The copying thread
  rounds its own words one chunk ahead and accumulates the input guard over the staged words of active outputs.
- A fragments are loaded by `ldmatrix` from a swizzled stage. B fragments are read from the staged input rows
  through shared offset tables.
- A block vote decides between the staged contiguous epilogue (one tile row) or direct stores, and the exact
  source chain.

`tg_select_geometry` fails, and emission keeps the generic kernel, when `64 < OC <= 128` is not a multiple of 32,
`OC > 128` is not a multiple of 64 (or has the flipped layout), or
when no candidate fits even with the epilogue staged through the whole stage buffer (`OC = 16` uses that
fallback). The bound site has the same 2^62 size
condition as the 1D plan.

## Stride, dilation, padding and bias

The same machine, template, pass, and theorem also support stride, dilation, padding, and bias:

- **Axes.** Each axis has a stride, a dilation and a padding. Output `o` and tap `k` read the padded
  coordinate `v = o*stride + k*dilation`; the output extent is `(extent + 2*pad - dilation*(K-1) - 1)/stride + 1`.
  The pass requires a positive kernel, stride and dilation, `pad < extent`, one complete window in the padded
  extent, and stride and dilation at most the padded extent.
- **Padding.** The source uses the skip form `select(inside, fma, acc)` with `inside = pad <= v <= extent+pad-1`
  on every padded axis and the load address wrapped by `remui` (`(v + extent - pad) mod extent`). A term is
  inside when every axis is. The source chain is the FMA chain of the inside terms; on the machine an outside term
  is a zero input operand. The ideal and the norm `T` sum the inside terms only, and the source budget of the
  shorter chain is at most `tf32_source_budget(TERMS, T)` (`accumulation_steps_monotone`).
- **Bias.** The source tail `biased = addf(sum, bias[channel])` before the store. Both branches of the machine
  publish `tg_epilogue`: one binary32 addition (nearest even) of the chain and the channel's bias word.
- **1D.** A Conv1d source with a stride, dilation, padding or bias takes the generalized plan with unit depth
  and height; a unit Conv1d stays in the 1D plan (and its refusals are unchanged).
- **Guard.** The guard reads every weight word and the staged window of the tile: for every window row
  `(ic, kd, kh)` and active tile row, the padded columns from `ow0*SW` to the last tap of the last active
  output, `(act-1)*SW + (KW-1)*DW + 1` of them. Words outside the input are zero. With unit stride and dilation
  and no padding these reduce to the unpadded 2D/3D tile words.

**Theorem.** `source_api_tf32_conv_refinement` states that every maximal run publishes, for every output,
`tg_epilogue(chain)` for a chain that equals the source chain or is within `tg_output_budget` of it. Without a
bias the epilogue is the identity. `Print Assumptions`
lists only the four Reals foundations.

**Proofs.** The template is a function of the per-axis features (`tg_axis_template`), and its execution is
proved once for every feature combination (`tg_axis_exec`, `tg_axes_exec`, `tg_and_exec`, `tg_load_exec` in
`Tf32ConvIteration.v`; `tg_iteration` in `Tf32ConvBody.v`). `tg_zwindow_index` (`Tf32ConvWindow.v`) links the
integer window to the machine's input index and inside flag. `tg_guarded_source_error` reduces the skipping
chain to the chain of the kept terms (`tg_fold_filter`, `tg_prefix_filter`).

**Kernel.** Every feature-specific line is selected by the shape's features:

- the staged row of a window row covers `(cols-1)*SW + (KW-1)*DW + 1` columns from `ow0*SW - PW`, the offset
  tables scale columns by `DW` and slots by `SW`, and positions outside the input are zero filled;
- with padding the table also holds `kh*DH` and `kd*DD` for the per-chunk inside test of each window row;
- 16-byte input copies need `W`, `PW` and `cols*SW` to be multiples of 4;
- the epilogue (staged or direct) and the exact fallback add the bias of the channel;
- `OC > 64` may use 64 slots when 128 do not fit the static shared memory.

`OC = 16` uses the wide-buffer staged epilogue fallback (below), and `OC` multiples of 8 use inactive A rows (below).

## Flipped weight layout and `OC = 16`

A stride-1 transposed convolution is, in its gather form, the padded direct convolution of the flipped kernel with
in and out channels exchanged (bench/problems/kernelbench_conv_transpose_common). Its source reads the weight in
the original `[IC, OC, K...]` layout.

- **Machine.** `tg_shape` has a field `tg_weight_flipped`. `tg_weight_index s oc k` is `oc*TERMS + k` (direct) or
  `(ic*OC + oc)*TAPS + (TAPS-1-tap)` with `ic = k / TAPS`, `tap = k mod TAPS` (flipped). The guard still reads
  every weight word (`tg_weight_index_bound`), so only the A operand changes.
- **Template.** With the flipped layout the row base is `channel * TAPS` (`tg_row_base`) and the weight address is
  `ic*(OC*TAPS) + ((tap+1)*(TAPS-1)) mod TAPS` (`tg_weight_template`; `tg_layout_checkb` checks the constants
  `OC*TAPS` and `TAPS-1`). The proposer recognizes the layout from the first address instruction; direct-layout
  sources check unchanged.
- **Proofs.** `tg_weight_exec` executes either address, `tg_load_exec` and `tg_iteration` carry the weight offset
  `tg_zweight`, and `tg_zweight_index` equates it with `tg_weight_index`. `source_api_tf32_conv_refinement` is
  unchanged in form and covers both layouts.
- **Kernel.** Every flipped line is selected by the field, leaving direct-layout emissions unchanged. Each thread copies one
  contraction column of every chunk for `OC/8` block rows by 4-byte `cp.async` (the reversed tap rules out 16-byte
  copies), computing `ic*OC*TAPS + (TAPS-1-tap)` once per chunk, and rounds its own words; the exact fallback reads
  the same address.
- **`OC = 16`.** When no candidate's staged epilogue fits the A stages, `tg_select_geometry` retries with the
  epilogue staged through the whole stage buffer (`tg_geometry_fits_wideb`): after the last chunk's
  `cp.async.wait.group 0` and the vote's barriers no copy is in flight and no warp reads a stage. `OC` not a multiple of 16 (such as `OC = 24`) uses inactive A rows (below).

## Interior tiles, inactive A rows and the weight pre-layout pipeline

- **Inactive A rows.** The machine admits `OC` a multiple of 8 (`tg_shape_validb`). The channel blocks are
  `ceil(OC/mblock)` (`tg_mblocks`; a block need not divide `OC`), `tg_a_word` is zero for a channel `oc >= OC`, and a
  block publishes only its active channels (`tg_tile_outputs`, `tg_tile_values`). The output proofs already read only
  the output row's own A words; `Tf32ConvRuns` publishes every active output exactly once with `OC <= MB*mblock`.
  `source_api_tf32_conv_refinement` keeps its statement. Shapes with `OC mod 16 = 0` have the same machine.
- **Printer, inactive rows.** For a direct-layout, bias-free `OC <= 64` shape with `OC mod 16 != 0`
  (`tg_partialb`), one channel block of `16*ceil(OC/16)` rows: the A copies of rows `>= OC` are zero-filled (source size
  0), and the staged and direct epilogues and the exact fallback store channels `< OC` only. The flipped layout and
  biased shapes keep no geometry.
- **Printer, split class.** A padded direct-layout window with unit strides and dilations (`tg_splitb`), the consumer of a
  weight pre-layout stage, gets: aligned input staging (`tg_xalignb`); a block-uniform interior flag per tile
  (every window row of the tile inside in depth and height), under which the B copies skip the per-chunk window-row
  test (border tiles keep it); with `OC <= 64`, candidate slots fitted to the cells the tiles use (`tg_fit_slots`: the
  same tile grid, the unused slots dropped); and a staged-epilogue bank swizzle that stays a permutation when the pair
  count per row is not a multiple of 16 (`tg_swizzle`). Shapes outside this class keep their standard emission (`bench/problems/kernelbench_conv_transpose_common/emission_corpus.py`).
- **Pipeline stage.** The mixed checker admits a bias-free 2D/3D convolution stage (`MixedSourcePipeline.tg_pipeline_plan`,
  input and weight views declared, tried after the Conv1d and split-TF32 branches); its relation is
  `tf32-conv-output-budget/v1`: every published word within `tg_output_budget` of the source chain on the memory the
  stage read (`Tf32PipelineStage.source_api_tf32_conv_refinement_views`, `tg_mixed_stage_sound`, `tg_mixed_stage_progress`).
  The weight pre-layout pipeline of a stride-1 transposed convolution
  (bench/problems/kernelbench_conv_transpose_common/prelayout.py) is an exact `loop.parallelize` gather into the
  `[OC, IC, K...]` reversed-tap layout followed by that stage.

## Channel blocks beyond 128 output channels

The machine always had `tg_mblocks = ceil(OC/mblock)` channel blocks per position tile (tile `t` is block
`t mod MB` of position tile `t / MB`), and `Tf32ConvRuns` publishes every active output exactly once for any `MB`.
The printer used one block of all channels, so the pass stopped at `OC = 128`.

- **Machine.** `tg_shape_validb` admits `OC` a positive multiple of 8 up to `tg_channel_limit = 4096` (was 128).
  Nothing else changes: the guard, the native chain of an output (its own A row and its tile's B words) and the
  source chain are per output. The only proof that used the old bound is the 64-bit range of the flipped weight
  constant `OC*taps` (`Tf32ConvBody.tg_weight_ready`), now bounded by `4096*4608`.
- **Printer.** With `OC > 128`, `OC mod 64 = 0` and the direct weight layout, `tg_block_channels` is 128 when
  `OC mod 128 = 0`, else 64, and the warp layout and candidate slots are those of a block of that many channels
  (`tg_warps_n` and `tg_candidates` now read the block width, which equals `OC` up to 128). With `MB > 1`
  (`tg_multib`) the tile loop runs `batches*pt*MB` tiles, splits `tile` into `tmb = tile mod MB` and
  `trest = tile / MB`, and adds the block's channel base `tcb = tmb*mblock` to the output row (`tbo`), the A copy
  source (`twb = tcb*TERMS`), the fallback weight row and every bias index. The weight guard still reads every weight
  word. Every added line is selected by `tg_multib`, so a one-block shape prints the kernel it printed before.
- **Narrow kernel.** `tg_narrow_weight_room`, `tg_narrow_output_room` and `tg_narrow_tiles` use
  `max(OC, mblock)` rows and `MB` blocks; they are unchanged for one block.
- **Two-warp-row blocks in the split class.** A block of more than 64 channels (`2x2` warps: `OC` in `(64, 128]`, or
  128-channel blocks) changes two printer choices; the machine and proofs are unchanged, and every other shape prints
  what it printed before.
  - B rounding (`tg_b_registersb`): staged B words are rounded in place once, in the pass that already loads them
    for the input guard, as outside the split class. Before, every fragment read rounded in registers, once per
    warp row and per tap.
  - Balanced rows (`tg_balance_slots`): a multi-row candidate keeps its number of row tiles,
    `ceil(OH/(slots/OW))`, but each tile gets `ceil(OH/tiles)` rows and the slots those rows use, rounded up to 16.
    On 13 x 13 that is two 7-row tiles in 96 slots instead of 9-row tiles in 128 (88% of slots active, was 66%).
    The smaller warp tile also stops the register spills.
  - A100, guarded v1 contract, against cuDNN TF32 (ms). AlexNet, batch 1024, grid 432:

    | layer | before | after | cuDNN TF32 |
    |---|---|---|---|
    | conv3 | 8.75 | 6.90 | 2.73 |
    | conv4 | 13.07 | 10.21 | 3.71 |
    | conv5 | 10.53 | 7.29 | 2.92 |
    | conv2 (5 x 5) | 20.0 | 17.6 | 8.5 |

    VGG at batch 10 is 5-12% faster (OC 512, 28 x 28: 1.92 to 1.77). Error against FP64 is unchanged and equals
    cuDNN TF32's.

## Per-tile weight guard

Until this change, the guard of every tile required every weight word to be small, so each block of the kernel
began with a pass over all `OC*TERMS` weights.
For the deep VGG and AlexNet layers that pass dominated the time.
VGG 512→512 at 28×28 has 2.36M weights, read by each of the 216 persistent blocks.

- **Machine.** `tg_guardb` now requires the weights of the tile's own channel block (`tg_block_weights_smallb`: every
  contraction index of every active channel) and, as before, the staged input window. A tile reads only those weights.
  Tiles whose block is small keep the tensor-core path when another block holds a large or NaN weight.
- **Kernel.** The block-start pass is gone, and so is the split class's `wt_all` vote. The copying thread
  rounds its staged A words in place, as before, and also folds their raw magnitudes into the tile's guard vector.
- **Proofs.**
  - The per-output section of `Tf32ConvOutput` takes the smallness of its own channel's weights as a hypothesis.
    `tg_guard_channel_weights` derives it from a guarded tile.
  - The packed-tile proof device keeps an explicit all-weights conjunct.
  - `source_api_tf32_conv_refinement` keeps its statement.

A100 times, guarded v1 contract, batch 10, grid 216, against cuDNN TF32 (ms):

| layer | before | after | cuDNN TF32 |
|---|---|---|---|
| VGG 512→512, 28×28 | 1.766 | 0.817 | 0.369 |
| VGG 512→512, 14×14 | 1.285 | 0.396 | 0.150 |
| VGG 256→512, 28×28 | 0.825 | 0.364 | 0.222 |
| AlexNet conv3 | 0.523 | 0.182 | 0.086 |
| AlexNet conv5 | 0.599 | 0.262 | 0.111 |

At batch 1024, grid 432, the pass is amortized and the gain is 4–13% (AlexNet conv3 6.87 to 6.06 ms; cuDNN 2.61).
The error against FP64 is unchanged.
A native check with two channel blocks and a poisoned weight in the second
(`bench/problems/kernelbench_conv_standard/tf32_block_guard.py`) shows the expected behavior: the second block's tiles
publish the source chain bitwise, and the first block's tiles stay on the tensor-core path within the budget.

## Strided transposed convolution by output phases

The gather form of a strided transposed convolution reads, per axis, flipped tap `k` at input `(o + k*d - P)/s` only
when `v = o + k*d` lies in `[P, P + s*(L-1)]` and `v - P` is a multiple of `s`; the source skips every other term
with `select(inside, fma, acc)`. Which taps are present depends only on the output phase `o mod s`, so the outputs
fall into `prod(s)` classes, each a stride-1 convolution over the original input with its own sub-kernel.

- **Source rewrite.** None is needed: the declared chain of an output is already the FP32 FMA chain of its present
  terms in source order. Skipping an absent term leaves the accumulator unchanged for every value, so splitting the
  outputs by phase is exact; no `0*x` product (and no `0*inf = NaN`) is introduced. Running the full contraction
  over a zero-inserted B operand would not be exact in that sense and costs `prod(s)` times the work.
- **Machine** (`spec/machine/Tf32PhaseConvContraction.v`, a separate machine; the stride-1 machine is unchanged).
  `tq_axis_inb` is the presence test and `tq_axis_coord` the input coordinate; `tq_phase_terms s r` lists the terms
  present for phase `r` in source order. A tile holds outputs of one depth/height phase class `(rd, rh)` with every
  width phase as a sub-block of `tq_sub` slots; slot `n` of the tile contracts over the terms of its phase
  `tq_slot_phase` with `ceil(|terms|/8)` `m16n8k8` steps. The guard and the exact fallback are those of the conv
  machine (every weight and every present input of an active slot small; otherwise the source chain).
- **Template** (`analyses/tf32phase/Tf32PhaseTemplate.v`). Per axis: `spread = k*d`, `v = o + spread`,
  `low = v >= PAD`, `high = v <= PAD + STEP*(L-1)`, `shifted = v + SHIFT`, `dilated = shifted mod (STEP*L)`,
  `phase = dilated mod STEP`, `aligned = phase == 0`, `c = dilated / STEP`; the flags are folded left. The checker
  requires `SHIFT < STEP*L` and `(PAD + SHIFT) mod (STEP*L) = 0`, so `c` is `(v - PAD)/STEP` on present terms.
  `contraction.tf32_mma` tries the stride-1 plans first; the phase plan only takes sources neither accepts.
- **Kernel** (`emit/Tf32PhaseConvPrinter.v`). Persistent grid, 128 threads, tiles ordered depth/height phase
  fastest. Each sub-block builds its term table (weight offset, input offset, per-axis coordinate) in shared
  memory, then runs a three-stage `cp.async` pipeline over chunks of 16 terms: B staged per term, A per column and
  rounded at staging; C is staged 32 channels at a time and written as contiguous columns of the phase.
- **Proof.** `Tf32PhaseConvNativeRefinement.source_api_tf32_phase_conv_refinement` has the shape of
  `source_api_tf32_conv_refinement`: the source run writes the declared chain at every output; the phase machine
  has a finished run; every maximal run publishes exactly one word per output, equal to the source chain or within
  `tq_output_budget` of it (the sequential budget plus `tc_a100_budget` of the phase's `10*ceil(|terms|/8)`
  products). Its assumptions are the four Reals foundations of the conv theorem; the device premises are hypotheses.
- **Scope.** One group, `OC mod 16 = 0`, and a geometry that fits the target's static workgroup limit (48 KiB on the A100). Grouped (such as KernelBench L1-072) and FP32
  sources are not mapped.

## Single-pass TF32 GEMM (`contraction.tf32_mma_gemm`)

The single-TF32 GEMM source of `contraction.tf32_wgmma` (row-major A, row-major or transposed B) also has an
A100 kernel. In an `a100-tf32-mma/v1` session, `contraction.tf32_mma_gemm [grid]` maps it exactly with 128 threads per block.
Native emission prints a pipelined `mma.sync` kernel ([emit/Tf32MmaGemmPrinter.v](../emit/Tf32MmaGemmPrinter.v)).

- **Kernel.** 128 × 128 tiles in the group-M order (`tm_order_tile`, a proved bijection), K windows of 16 (32 when
  the A rows are at least 16384 words apart) through a four-stage `cp.async` pipeline, swizzled `ldmatrix`
  fragments rounded in registers, and fragment loads one step ahead.
- **Split-K.** The batched partials source of a split-K (one batch per K slice, `splitk_workload.Tf32SplitK`) maps
  too; each chain is a slice, at most 16384 positions long.
- **Guard.** The block vote operates on raw fragment words: `|w| < 0x5B7FF000` holds exactly when `|rna w| < 2^56`
  (`Tf32MmaGemmGuard.tm_raw_guard_exact`), the machine guard. Voting on raw words rather than rounded words
  prevents NaN words `0x7ffff000..0x7fffffff` and `0xfffff000..0xffffffff` (whose rounding wraps
  to signed zero) from passing; [guard_nan.py](../bench/problems/kernelbench_tf32_mma_gemm/guard_nan.py) is the regression check.
- **Machine.** [src/spec/machine/Tf32MmaGemm.v](../src/spec/machine/Tf32MmaGemm.v): `ceil(kact/8)` chained instructions,
  or the exact source chain.
- **Theorem.** `Tf32MmaGemmNativeRefinement.source_api_tf32_mma_gemm_refinement`, with the same two device premises as hypotheses.

The kernel reaches 0.87–0.91× of cuBLAS TF32 on 4096³ with the same error against FP64. The evidence is in
[the package](../bench/problems/kernelbench_tf32_mma_gemm/README.md).

- **In a mixed pipeline.** The guard-free kernel is a budget stage of a mixed source pipeline
  (`core/MixedSourcePipeline.v`, `tmf_pipeline_plan`; relation `tf32-mma-gemm-output-budget/v1`, stage theorem
  `Tf32PipelineStage.tmf_mixed_stage_sound`). The stage declares its A and B views as caller inputs or earlier exact
  outputs (`sg_producers_checkb`) and publishes its C view. Its relation is the declared single-pass chain `gt_chain`
  of the words it read, each published word within `tm_output_budget` of it; the budget and the machine are those of
  `Tf32MmaGemmPremisedRefinement.source_api_tf32_mma_gemm_premised_refinement_views_at`, so the stage rests on the
  same two device premises (`mma_tf32_numerical_conformance`, `mma_tf32_native_responds_at`) and nothing else. The
  stage's data condition is that theorem's: the value premises (finite, below 2^54) and the no-subnormal premises
  hold on the memory it reads. The checker does not check them (`condition_status`: `unchecked-precondition`); a
  stage without value premises covering A and B, or one reading memory a caller cannot vouch for, has no plan and is
  refused. The default schedule's machine is the stage's; a stage that requested another schedule is refused by the
  pipeline command. The guarded kernel is not a budget stage.
- **The epilogue form in a mixed pipeline.** `contraction.tf32_mma_gemm_epilogue` under the same premises is the
  checker's next branch (`tmef_pipeline_plan`; relation `tf32-mma-gemm-epilogue-output-budget/v1`, stage theorem
  `Tf32PipelineStage.tmef_mixed_stage_sound`). The stage also declares every view its epilogue loads. Its relation is
  the source's scalar epilogue applied to a word within `tm_output_budget` of `gt_chain`, from
  `Tf32MmaGemmEpiloguePremisedRefinement.source_api_tf32_mma_gemm_epilogue_premised_refinement_views_at`; no premise
  beyond the plain stage's is added. The epilogue is elementwise: statistics partials (group or column sums) are not
  expressible in it.

### With a fused epilogue (`contraction.tf32_mma_gemm_epilogue`)

The same source with a straight-line strict-FP32 epilogue between the fold and the store (bias, ReLU, scaling,
residual loads: the language of `contraction.ordered_fp32_tiles_epilogue`) maps with `[grid]` as well. The kernel is
the one above; at its two stores every owned output is prepared first (indices and the source's epilogue on the
accumulator, so the loads of one column are shared), then the epilogue words are stored
([emit/Tf32MmaGemmEpiloguePrinter.v](../emit/Tf32MmaGemmEpiloguePrinter.v)); the fallback applies the epilogue to the
exact chain. `Tf32MmaGemmEpilogueNativeRefinement.source_api_tf32_mma_gemm_epilogue_refinement`: the machine is
unchanged and each output publishes the epilogue of its logged word (within the budget above). An L3 linear layer at
one K slice is one kernel instead of the partials kernel and the reduce kernel, bit for bit equal to them
([the package](../bench/problems/kernelbench_tf32_mma_gemm/README.md#fused-epilogue)).


## Input range

Guard-free TF32 kernels omit the runtime input-magnitude guard and state the input range as a theorem precondition ("correct for inputs in range").

- **How the range is stated.** It is the `kcert.source-contract/v2` value premise ([per-tile weight guard](#per-tile-weight-guard);
  spec/problem/ValuePremise.v): the A and B arguments, or input and weight, each have every word finite with
  `|x| < 2^B`.
- **The bound.** `B = 54` with at most `K = 2^16 = 65536` K positions per chain (`tm_free_kact_limit`,
  spec/machine/Tf32MmaGemmUnguarded.v).
  - A rounded operand is at most `2^54`, so a term is at most `2^108` and the norm at most
    `2^16 * 2^406 = 2^422` units of `2^-298`.
  - At that limit both running bounds stay inside the FP32 range. The `ceil(K/8)` chained instructions stay within
    1.0098 times the norm, and the sequential source chain within 1.0039 times
    (headroom.py; proved by
    `Tf32MmaGemmPremiseLimits.tmf_mma_headroom` and `tmf_source_headroom`).
  - The limit is 4 times the old guarded limit and covers a K = 32768 layer in one chain.
  - **K cannot grow without bound.** The budget grows like `exp(1.25 K / 2^23)` relative to the norm. At `K = 2^25` it is
    148 times the norm and no longer fits for `B = 48`; at `K = 2^31` it is about `2^461` for any `B`. So a 32-bit K
    is out of reach of these proofs for any input bound.
- **The other stages.** The convolution and phase-convolution stages keep their term limits (4608), with the premise
  at any power up to 56.
- **What is proved.** The source chain and the native chain of every output are finite and related by the output budget.
- **Outside the range.** Overflow, infinity and NaN inputs are outside every theorem, and no runtime check refuses them
  inside a kernel. A host caller can be checked with `check_value_premises`.
- **Guard-free kernels.**
  - The single-pass GEMM and the GEMM with its epilogue (`tmf_native_plan_of`, `tmef_native_plan_of`,
    emit/Tf32MmaGemmPremisedPrinter.v; theorems `Tf32MmaGemmPremisedRefinement.source_api_tf32_mma_gemm_premised_refinement_views`
    and `Tf32MmaGemmEpiloguePremisedRefinement`).
  - The phase convolution and its epilogue (emit/Tf32PhaseConvFreePrinter.v, emit/Tf32PhaseEpilogueFreePrinter.v;
    `Tf32PhaseConvPremisedRefinement`, `Tf32PhaseEpiloguePremisedRefinement`).
  - The generalized and row-run convolutions.
  - Each is selected only when the premises cover both operands: power at most 54 for the GEMM, at most 56 for the
    convolutions. The machines are spec/machine/Tf32MmaGemmUnguarded.v and spec/machine/Tf32PhaseConvUnguarded.v,
    which have no guard and no fallback.
  - The guarded machines, kernels and theorems are unchanged and are still printed for contracts without premises.
- **Still guarded.**
  - The Conv1d plan, the split class and the flipped layout of the generalized convolution, and split-TF32: they
    have no guard-free machine or selection yet, so they are optional follow-up.
  - The H100 `wgmma` kernels: their guard also excludes subnormal operands, which a v2 premise cannot state.
- **The L3 autotuner** declares the premise (power 54) and `no-subnormal` on every readable f32 buffer of its TF32 stages
  (`lower.tf32_premised`; `KCERT_TF32_PREMISE=0` restores v1 contracts and `KCERT_TF32_NO_SUBNORMAL=0` drops `no-subnormal`), admitting single-pass chains up to 65536.
  L3 TF32 records are therefore results under the declared per-stage premise (`|x| < 2^54`, `no-subnormal`). For intermediate activations it
  is declared, not proved: confirmation checks the words every premised stage reads on the confirmed seeds and
  fails on a violation (`premise_check.py`); proving discharge across arbitrary intermediate activations is future work.
- **Text of the guard-free GEMM.** It keeps the per-step magnitude folds of the shared window code; they are unused,
  and LLVM removes them (no `FMNMX` remains in the SASS).

## Checks

```bash
KCERT_TEST_EXECUTABLE=outputs/public-native/source_core python3 test/compiler/test_tf32_mma_source_api.py
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv1d_tf32.py
CUDA_VISIBLE_DEVICES=1 python3 test/native/check_tf32_mma_conv1d_api.py --output outputs/tf32-native
```

The native check holds `/tmp/kdv-a100-gpu1-timing.lock` for each build and each launch. It runs three geometries:

- `OC = 16, 32, 16`;
- `IC = 8, 16, 8`;
- `KW = 3, 5, 1`.

For each, it runs five value families (uniform, specials, RNA ties, subnormals, and one
unguarded tile), activity 0, 1, `OC+1` and `rows`, and pointer residues 0 and 4.
It checks every output against `runtime/numerics/mma_tf32_contract.py`, and
checks every input, weight, inactive-output and guard byte.
The Conv1d original-shape results are in
[the Conv1d package](../bench/problems/kernelbench_conv1d/README.md).

For 2D and 3D windows:

```bash
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_standard/tf32_small.py --native --output outputs/tf32-conv-small
```

It covers five geometries (IC 2 to 16, K 27 to 144, one 3D window, OC 32 to 128, partial column tiles and
partial batches) and the same value families, activities and residues. It also records the refusals.
The original-shape results are in [the standard-convolution package](../bench/problems/kernelbench_conv_standard/README.md).
