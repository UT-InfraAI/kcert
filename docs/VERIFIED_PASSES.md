# Verified pass catalogue

Recognized nested numerical sessions expose shared exact and numerical entries at stage `normalized-gpu`.
Other floating sessions expose the shared exact entries.
[StrictPassCatalog.v](../src/core/StrictPassCatalog.v) lists the shared strict extensions as `kdsl_pass` records.
[PassCatalog.v](../src/numerics/registry/PassCatalog.v) adds the proved FP16-product FMA extension and ten tracked numerical passes, including the reassociated FP32 FMA carries.
[NumericalCatalog.v](../src/numerics/registry/NumericalCatalog.v) generates the exact catalogue from these records.
[RegisteredNestedGateway.v](../src/numerics/registry/RegisteredNestedGateway.v) generates the tracked catalogue, including the proved parallel FP16 reductions, owned-workgroup coalescing, and ordered worker-loop tiling.
The sealed API's `registry` field reports the instantiated catalogue.
Each accepted pass constructs a checked source step and preserves the immutable caller domain.

Pipeline numerical source passes rewrite one pipeline of sources into another before the stages are compiled, so they
are not in the per-stage catalogue. `loop.online_softmax` rewrites the plain three-pass row softmax into the
six-stage online-partials pipeline under policy `fp32-online-softmax/v1`. For log-softmax it emits the KernelBench L1-024
pipeline. For logsumexp it emits five stages with one result per row
([OnlineSoftmaxRegisteredPass.v](../src/numerics/registry/OnlineSoftmaxRegisteredPass.v),
[src/numerics/online/README.md](../src/numerics/online/README.md)); every candidate stage is then an ordinary exact stage.

## Select a pass

| Name | Input | Parameters | Purpose |
| --- | --- | --- | --- |
| `integer.add.swap` | Serial or compiler-owned integer addition | Instruction path | Demonstrate shared commutative rewriting |
| `integer.multiply.swap` | Serial or compiler-owned integer multiplication | Instruction path | Demonstrate shared commutative rewriting |
| `memory.constant_lookup` | Source-derived 16-word FP32 selection chain | Empty sites, integers, and strings | Guard exact raw bits and read a cooperatively published readonly workgroup table |
| `integer.ternary_dot16` | Sixteen signed-i8 products from interleaved two-bit weights, with a modular i32 sum | Empty sites, integers, and strings | Emit guarded sixteen-byte activation loads and four exact packed dots, retaining scalar fallbacks and intermediates |
| `integer.packed_dot4` | Four signed-byte products from two arbitrary packed i32 words and an i32 accumulator | Empty sites, integers, and strings | Emit one exact packed dot with the complete scalar reference and every intermediate retained |
| `loop.reduce_i32_subgroup` | Serial checked ternary dot16 or readonly i32-load sum in the five-argument form | Empty sites, `[32]`, empty strings | Partition each fold across a 32-lane warp with four outputs per 128-thread block |
| `loop.parallelize` | Independent flat serial elementwise loop | Loop path and `[grid_x, block_x]` | Distribute source iterations across GPU threads |
| `loop.vectorize` | Supported mapped elementwise loop | Mapped loop path and `[4]` or `[8]` | Group consecutive elements with checked transport and tails |
| `loop.map_rectangular` | Two independent serial loops with readonly row setup | Outer loop path and `[grid_x, block_x]` | Map rows to blocks and columns to threads |
| `loop.output-group` | Independent serial rows with grouped stores | Row loop path and `[grid_x, block_x]` | Retain complete row computation and shared readonly input access |
| `loop.map_output_folds` | Two independent output loops with readonly serial folds | Outer loop path and `[grid_x, block_x]` | Map outputs while retaining ordered inner folds |
| `loop.map_output_folds_tiled` | Two independent output loops with readonly serial folds; one or more stores per owner at `(S*P)*row + k*P + column`, `0 <= k < S` | Outer loop path and `[groups, block_x, column_tiles]`; optional launch mode string | Partition columns and specialize checked launch dimensions |
| `loop.map_output_folds_lanes` | Two independent serial output loops with readonly ordered folds | Outer loop path and `[row_groups, column_tiles, row_lanes, column_lanes]`; empty strings | Map 2D lane owners onto a complete one-dimensional launch while retaining ordered folds |
| `loop.unroll_hint` | Serial or compiler-owned `scf.for` with no existing attributes | Loop instruction path and one count `[2..64]`; empty strings | Retain the loop and request downstream LLVM unrolling |
| `floating.ordered_max` | Serial loop with one FP32 carry and the exact six-instruction max suffix | Loop instruction path; empty integers/strings | Preserve raw first-tie, last-NaN selection and typed poison with a compact suffix |
| `parallel-half-dot-fp16` | Original nested FP16-product/FP32 dot with FP16 output; selected FP16 policy and retained exact history | Original dot path and `[lanes]` | Partition the reduction, publish owned partials, and apply a proved numerical output budget |
| `parallel-half-dot-fp16-tree` | Original nested FP16-product/FP32 dot with FP16 output; selected FP16 policy and retained exact history | Original dot path and `[lanes]` | Publish worker partials and join them with a balanced FP32 tree under the proved output budget |
| `floating.reassociate_fma_carries` | Simple serial FP32 FMA fold with FP16-product and i32 operands, FP32 output, policy `fp32-reassociated-fma/v1` | `[root; outer; row]` and `[lanes]` | Interleave the fold into `lanes` carries with a balanced join, within the proved per-output budget |
| `loop.distribute_carries` | Serial source with 32 independent FP32 carries, fixed reduction, and FP16 or FP32 output | `[outer; row; fold]` and `[rows; columns; group; shift]` | Distribute exact carries, publish partials, and preserve complete caller memory |
| `gpu.coarsen_participants` | Admitted owned stage with checked setup, one root barrier, and identity layouts | Empty site and `[factor]` | Assign original threads to fewer physical threads with exact caller-memory refinement and zero added numerical error |
| `loop.fuse_current_readonly_members` | Admitted owned stage with two checked current coarsened members | Empty sites, integers, and strings | Fuse member loops into one loop with separate private bodies; exact caller-memory refinement |
| `loop.fuse_current_readonly_flat_members` | Admitted owned stage with two checked coarsened members whose bodies are readonly primitive chains | Empty sites, integers, and strings | Fuse member loops into one fresh common scope, exposing paired arithmetic to `floating.pack_half2` |
| `gpu.coalesce_workgroups` | Admitted owned stage with direct rank-one 32-bit scratch and one root barrier | Empty site and `[groups]` | Combine adjacent workgroups with exact caller-memory refinement and zero added numerical error |
| `source.own_complete_launch` | Admitted complete launch without a participant plan, dynamic scratch, or attributions | Empty sites, integers, and strings | Re-present the identical launch as an owned stage for owned-stage consumers |
| `memory.readonly_cache` | Complete owned stage on sm_80 with 64-bit indices and a 1–1024-thread x block | Empty sites, `[argument_position]`, empty strings | Copy one dense I32/FP32 readonly view into workgroup scratch; guarded loads keep the global fallback |
| `floating.ordered_shared_tree` | Owned complete launch on sm_80 with 64-bit indices and a checked 32- or 64-read leader join, also in each coarsened participant copy | Empty sites, integers, and strings | Evaluate the same ordered FP32 tree cooperatively in warp zero with full-mask shuffles |
| `loop.tile_ordered` | Admitted FP32/I1 strided worker loop before hints and coalescing | Worker path; `[width, stride]`, width 2 through 64; empty strings | Group callbacks in source order with a cleanup tail; complete caller-memory refinement and zero added error |
| `loop.tile_serial` | Admitted serial loop with a source-derived positive constant stride | Loop path; `[width, stride]`, width 2 through 64; empty strings | Group iterations in source order with a cleanup tail on serial stages |
| `loop.reindex` | Admitted serial loop with a source-derived positive constant stride | Loop path; `[0, width, stride]` (split, width 2 through 1048576) or `[2]` (coalesce a carry-free perfect nest with lower bounds 0 and steps 1); empty strings | Split a loop into groups of `width` consecutive iterations in source order (cleanup tail empty when the width divides the trip count), or coalesce a perfect nest into one flat loop in source order; see [loop.reindex](passes/loop.reindex.md) |
| `index.factor_tiled_quotient` | Canonical ordered worker tile | Wrapper path and `[width, stride, divisor_identity]` | Factor the tiled index quotient using source-derived divisor and bounds |
| `floating.half-dot.fma` | Serial half-dot or compiler-owned loop with local FP16-extension and FP32-product facts | Loop path; empty integer and string lists | Replace the add with an exact FP32 FMA and retain the product |
| `memory.fp16.pack` | Canonical adjacent serial FP16 accesses | Group path and `[8]` | Emit guarded sixteen-byte transport with scalar fallback |
| `memory.fp16.vector_load` | Serial or decoded-identical owned stage with 64-bit indices | Empty sites, integers, and strings | Replace each run of eight consecutive FP16 loads of one view with a guarded sixteen-byte load |
| `floating.pack_half2` | Two adjacent independent strict FP16 adds or multiplies; serial or decoded-identical owned stage | First-operation path; empty integers and strings | Emit one packed `f16x2` operation retaining the scalar reference |
| `integer.pack_int4_decode` | Two adjacent i32-to-FP16 conversions of nibble differences; 64-bit indices | First-conversion path; empty integers and strings | Emit one packed FP16 decode with exact lane values |
| `integer.pack_int4_fp32` | Two adjacent raw-nibble i32-to-FP32 conversions from one word, shifts 16 apart; 64-bit indices | Empty sites for all pairs or one pair path; empty integers and strings | Decode raw INT4 pairs with packed FP16 arithmetic, retaining the scalar conversions |
| `memory.store.sink` | Serial store followed by a pure primitive or a separated caller-view load | Store path; empty integer and string lists | Move one store right while preserving complete source observations |
| `memory.load.hoist` | Serial independent arithmetic/load pair with a load second | Pair path; empty integer and string lists | Move the load one position left |
| `sequence.readonly.swap` | Serial independent arithmetic/load pair | Pair path; empty integer and string lists | Exchange index calculations, arithmetic, or loads |
| `sequence.schedule` | Serial body with checked adjacent scheduling moves | Common path prefix; nonnegative positions; matching mode strings | Apply a complete scheduling script with one final admission |
| `source.transform_sequence` | Any stage each component accepts | Empty sites; `[count, per-element version/site/integer/string counts and payload]`; component names then strings | Apply 1–256 base-catalog passes atomically as one generation |
| `index.zero.replace` | Serial rank-one load or store with a source-derived zero offset | Memory path; `[existing_base_id]`; empty strings | Replace `base + zero` with the existing base |
| `index.lanes.rematerialize` | Eight adjacent serial rank-one memory operations | Group path; `[base_id, fresh_base, 8]`; empty strings | Replay canonical fresh lane indices from completed source expressions |
| `index.narrow_readonly` | Serial loop with a straight readonly primitive body | Loop instruction path; `[32]`; empty strings or `["wide_sums"]` | Narrow source-bounded unsigned local arithmetic and widen original results; `wide_sums` keeps additions wide so unrolled loads share one base |
| `contraction.ordered_fp32_tiles` | Serial ordered FP32 GEMM with an FMA or strict multiply/add fold | Empty sites, `[BM, BN, BK, WM, WN, LM, blocks]`, empty strings | Map exactly; contract-facts emission for this handle selects a shared/register-tiled kernel that publishes every source word exactly once |
| `contraction.ordered_fp32_tiles_balanced` | The source of `contraction.ordered_fp32_tiles` with a row-major A and no mask | Empty sites, `[BM, BN, BK, WM, WN, LM, blocks, r1, BM2, BN2, WM2, WN2, LM2]`, empty strings | Map exactly; contract-facts emission selects the tiled kernel of `contraction.ordered_fp32_tiles` for the first `r1*BM` rows and a second, smaller tile of the same thread count for the rest, in one launch (a balanced last wave). Every output is still one thread's k-ascending chain, published once. Refinement `source_api_ordered_tile_gemm_balanced_refinement`. [Recipe and proof](ORDERED_TILE_GEMM.md#balanced-last-wave) |
| `contraction.winograd_f2x2_3x3` | Strict forward valid-window or transposed explicit-phase 2D 3×3 convolution, even output extents, v2 operand range | Empty sites, launch integers, empty strings | Returns the staged FP32 plan with a per-output numerical budget. Forward weights are packed into private workspace. [Source forms and theorem](../src/forms/winograd_f2x2_3x3/README.md) |
| `contraction.ordered_fp32_conv` | Strict FP32 2D/3D convolution (unit stride and dilation, no padding or bias) with an FMA fold; or the strict gather form of a grouped, strided, padded transposed convolution (1D–3D, dilation, output padding) | Empty sites, `[BM, BN, BK, WM, WN, LM, blocks]` or `[MB, C, TR, NT, grid]`, empty strings | Map exactly; contract-facts emission for this handle selects the ordered-GEMM kernel over an implicit im2col operand, or the exact phase (sub-pixel) kernel |
| `contraction.ordered_fp32_conv_epilogue` | Strict ordered FP32 2D/3D convolution with a single final store of one of four checked tails: channel bias, literal division and LeakyReLU; two HardSwish forms; or subtraction and Mish with the declared `fp32-exp-approx/v1` | Empty sites and strings, `[BM, BN, BK, WM, WN, LM, blocks]` | Map the full source exactly and publish the epilogue word in the guarded native output store. [Recipe and proof](../src/forms/ordered_conv_epilogue/README.md) |
| `contraction.ordered_fp32_tiles_epilogue` | Serial ordered FP32 GEMM (FMA or strict multiply/add) whose fold result passes through a general straight-line epilogue before the single store: strict Binary32 `addf`, `subf`, `mulf`, `divf`, `math.fma`, `cmpf` and `select` on the result, Binary32 root literals and read-only FP32 caller views loaded at the column, the row or the output index | Empty sites and strings, `[BM, BN, BK, WM, WN, LM, blocks]` | Map exactly; contract-facts emission selects the tiled GEMM kernel with the source's own epilogue printed per output. End-to-end refinement `source_api_ordered_gemm_epilogue_refinement`. [Recipe and proof](../src/forms/ordered_gemm_epilogue/README.md) |
| `contraction.tf32_mma` | Serial Conv1d, or unit-stride unpadded 2D/3D convolution, with `tf32-rna/v1` operands and an FP32 FMA fold | Empty sites, `[grid]`, empty strings | Map exactly; in an `a100-tf32-mma/v1` session select A100 TF32 tensor cores under a proved per-output budget |
| `contraction.tf32_phase_staged` | A strided transposed convolution source of the phase template whose outer loop has no attribute | Empty sites, `[grid]`, empty strings | Add `kcert.phase_staging = 1 : i32` and map as `contraction.tf32_mma`. Native selection prints the four-slot staged phase kernel. [Pass and proof](../src/forms/tf32_phase_staged/README.md) |
| `contraction.tf32_phase_blocktap` | The `packed_conv` stage of `expand.pack_phase_weights` (the phase template with its weight address through the block-tap packed layout; step 2 and dilation 1 on every axis, output = 2 x input, `IC % 8 == 0`, `OC % 64 == 0`, width 16 or 32, cubic kernel, equal padding), in a session whose value premises cover the input and the packed weights | Empty sites, `[grid]`, empty strings | Map exactly with 256-thread blocks; contract-facts emission prints the guard-free input-ring block-tap kernel (spec/machine/Tf32PhaseBlockTapContraction.v). Native refinement `source_api_tf32_phase_blocktap_premised_refinement(_at)`. [Pass and proof](passes/contraction.tf32_phase_blocktap.md) |
| `contraction.tf32_phase_epilogue` | A TF32 strided transposed convolution of the phase template whose fold result passes through a general straight-line epilogue before the single store (the language of `contraction.ordered_fp32_tiles_epilogue`, with loads at the position, the row, the channel or the output index) | Empty sites, `[grid]`, empty strings | Map exactly; contract-facts emission selects the persistent phase kernel with the source's own epilogue printed at its output stores. Native refinement `source_api_tf32_phase_epilogue_refinement_views`; mixed-pipeline stage `tqe_mixed_stage_sound`. [Recipe and proof](../src/forms/tf32_phase_epilogue/README.md) |
| `contraction.tf32_row_conv_epilogue` | A bias-free generalized TF32 convolution of the row-run class whose fold result passes through a general straight-line epilogue before the single store (the same language, with loads at the position, the row, the channel or the output index), in a session whose value premises cover the input and weight | Empty sites, `[grid]`, empty strings | Map exactly; contract-facts emission selects the guard-free row-run kernel with the source's own epilogue printed at its output stores. Native refinement `source_api_tf32_row_conv_epilogue_refinement_views`; mixed-pipeline stage `tre_mixed_stage_sound`. On `h100@v0` the same source requested as `contraction.tf32_wgmma [grid] ["conv"]` (no value premise) prints the im2col `wgmma` kernel with the epilogue at its accumulator store: refinement `source_api_tf32_wgmma_conv_epilogue_refinement_views_at`, stage `wce_mixed_stage_sound` (evidence). [Recipe and proof](../src/forms/tf32_row_conv_epilogue/README.md) |
| `contraction.tf32_row_conv_interleave` | The source of `contraction.tf32_row_conv_epilogue` whose single store goes to its phase-interleaved NCHW index (a stride-2 transposed convolution's phase stage: `((((img*OCT + c)*HQ + qh)*SH + HP)*WQ + qw)*SW + wp`), in a session whose value premises cover the input and weight | Empty sites, `[grid]`, empty strings | Map exactly; contract-facts emission selects the guard-free row-run kernel with the source's epilogue and interleaved index printed at its output stores, one word per store. Native refinement `source_api_tf32_row_conv_interleave_refinement_views`; mixed-pipeline stage `tri_mixed_stage_sound`. [Recipe and proof](../src/forms/tf32_row_conv_interleave/README.md) |
| `contraction.tf32_mma_gemm_epilogue` | The single-TF32 GEMM source of `contraction.tf32_mma_gemm` (row-major A, possibly batched; row-major or transposed B) whose fold result passes through a general straight-line epilogue before the single store (the language of `contraction.ordered_fp32_tiles_epilogue`) | Empty sites, `[grid]`, empty strings | Map exactly; in an `a100-tf32-mma/v1` session contract-facts emission selects the pipelined `mma.sync` kernel with the source's own epilogue at both output stores. Native refinement `source_api_tf32_mma_gemm_epilogue_refinement`. [Recipe and proof](../src/forms/tf32_mma_gemm_epilogue/README.md) |
| `contraction.tf32_row_packed` | A row-run class convolution source whose outer loop has no attribute | Empty sites, `[grid]`, empty strings | Add `kcert.row_packed = 1 : i32` and map as `contraction.tf32_mma`. Native selection prints the packed-slot kernel of `spec/machine/Tf32ConvPacked.v`. [Pass and proof](../src/forms/tf32_row_packed/README.md) |

Use [getting started](GETTING_STARTED.md) for a complete three-pass increment example.
Use [FP32 arithmetic](FP32_POINTWISE_GUIDE.md) for two-input floating computation through the same performance passes.
The [packed ternary dot guide](../src/forms/integer_ternary_dot/README.md) describes its checked source pattern, execution proofs, native boundary, and validation.
The [generic dot4 guide](../src/forms/integer_packed_dot4/README.md) covers arbitrary packed words, decoded execution, and the Bonsai consumers.

## Exact ordered maximum

The [exact ordered-max guide](../src/forms/ordered_max/README.md) describes
`floating.ordered_max/v1`, its raw-word and poison laws, complete outcome/path
proofs, strict predicate transport, and reuse tests. Apply it before advisory
unrolling and output-fold mapping.

## Bounded readonly index narrowing

Apply the [shared narrowing pass](../src/forms/index_narrow/README.md) before mapping:

```python
compiler.apply(compiler.propose("index.narrow_readonly", [18, 2, 0], integers=[32]))
```

For each supported index add, multiply, unsigned divide or remainder, the
checker derives operand and result bounds from the original caller contract
and enclosing loop scopes. It requires nonnegative values that fit unsigned
i32 and portable nonnegative index arithmetic; divisors must be positive
exact constants. A typical replacement is:

```mlir
// Before
%sum = arith.addi %left, %right : index
// After
%left32 = arith.index_castui %left : index to i32
%right32 = arith.index_castui %right : index to i32
%sum32 = arith.addi %left32, %right32 : i32
%sum = arith.index_castui %sum32 : i32 to index
```

Original SSA results, loop controls, function signature, memory views and FP32
operations retain their types. The consumer derives fresh identities, checks
the exact replacement, reintakes the full candidate and proves complete source
refinement. Missing bounds, wrapping intervals, malformed parameters and
launched stages refuse. The shared assignment
records proofs, reuse tests and native validation separately from performance.

## Integer operand exchange

For increment, path `[3, 1]` selects the addition:

```python
compiler.apply(compiler.propose("integer.add.swap", [3, 1]))
```

Readable before and after:

```mlir
// Before
%y = arith.addi %x, %one : i32
// After
%y = arith.addi %one, %x : i32
```

The checker selects the exact decoded operation and properties.
Shared scalar commutation establishes equal instruction behavior.
The certifier lifts that equality through the surrounding serial program and constructs its new checked stage.
Serial nested sites use the same serial certifier.
Owned stages use the shared exact instruction and collective execution transport.
Paths can descend into loops and either conditional branch.

Multiplication uses `integer.multiply.swap` and its corresponding checked properties.
The [addition guide](../src/forms/integer_operands/ADD_SWAP.md) and [multiplication guide](../src/forms/integer_operands/MULTIPLY_SWAP.md) give exact operation limits.
Implementation files are [Rewrite.v](../src/forms/integer_operands/Rewrite.v) and [Certification.v](../src/forms/integer_operands/Certification.v).
These passes have no measured performance claim.
They can also apply after numerical parallelization and workgroup coalescing.
The [owned exact rewrite guide](OWNED_EXACT_REWRITES.md) explains the finite body check and retained numerical history.

## loop.parallelize

Apply the pass to increment's original loop:

```python
compiler.apply(compiler.propose("loop.parallelize", [3], integers=[2, 8]))
```

The supported source prefix contains constants.
The final loop starts at zero, uses unit step, has a straight primitive body, and ends with an empty yield.
The following kernel terminator is an empty return.
Memory accesses use the direct induction index in checked rank-one global views.
The source must have checked iteration independence.

The rewrite computes:

```text
owner  = block_id.x * block_dim.x + thread_id.x
stride = grid_dim.x * block_dim.x
for i = owner; i < n; i += stride:
    original body(i)
```

The pass chooses positive x dimensions and unit y/z dimensions within target limits.
It inserts seven fresh mapping instructions and updates known launch assertions.
Its launch uses complete-launch participants and zero dynamic shared bytes.

Shared proofs establish these obligations:

| Obligation | How the package establishes it |
| --- | --- |
| Source-to-owner coverage | Division and remainder identify each source index's owner and round |
| Unique ownership | Distinct owners cannot execute the same source iteration |
| Per-thread validity | Generated index bounds and mapped body admission establish valid execution |
| Independence | Source-derived read/write footprints and contract separation exclude conflicts |
| Collective completion | Shared participant, ownership, transition, and progress rules establish completion |
| Observation refinement | Reordering independent source iterations preserves complete caller memory |

[Preparation.v](../src/forms/loop_parallelize/Preparation.v), [Admission.v](../src/forms/loop_parallelize/Admission.v), and
[MappedRefinement.v](../src/forms/loop_parallelize/MappedRefinement.v) assemble these results.
The [full pass guide](../src/forms/loop_parallelize/README.md) gives the exact checked fragment and validation commands.

Current nested loops, reduction bodies, and already launched stages require additional mapping evidence and are rejected.
A serial source can therefore be admitted while this performance pass remains inapplicable.

## loop.map_rectangular

Apply this pass to the row-scaling fixture's outer loop:

```python
compiler.apply(compiler.propose("loop.map_rectangular", [3], integers=[2, 2]))
```

The source has zero-based unit-step row and column loops. The row setup
contains scalar computation and reads. The element body has no nested control
or carried values. The access checker derives a positive constant pitch from
the source and checks row-major element indices. Caller facts supply a bounded
row count, initialized reads, output permissions, and write separation.

The candidate executes:

```text
for i = block_id.x; i < rows; i += grid_dim.x:
    original readonly row setup(i)
    for j = thread_id.x; j < columns; j += block_dim.x:
        original element body(i, j)
```

The retained instructions determine the arithmetic behavior. The same pass
accepts FP32 row multiplication and integer row addition. Shared ownership and
index invariants follow actual thread controls and saved loop frames. Shared
access proofs establish independence. The phase certificate covers all
reachable schedules. Canonical execution and collective confluence establish
complete source-memory refinement.

The pass uses complete-launch participants. Preparation checks launch coverage
with symbolic geometry. It accepts the A100 `108 x 256` launch without
constructing its thread list during pass checking.

Read the [pass guide](../src/forms/loop_rectangular/README.md) for the exact source
fragment and proof files. Run the
reproduction script
to execute both fixtures and replay accepted artifacts. Nested vectorization
and reductions remain open.

## loop.vectorize

Apply the pass to increment's mapped loop at `[10]`:

```python
compiler.apply(compiler.propose("loop.vectorize", [10], integers=[4]))
```

The pass retains the checked launch and partitions work into full groups of `W` lanes, `W` four or eight, and a scalar tail:

```text
q = n // W
for group = owner; group < q; group += stride:
    execute original lanes W*group + 0, ..., W*group + W-1
for i = W*q + owner; i < n; i += stride:
    original body(i)
```

Width eight issues two sixteen-byte transports per view, one per four-lane packet.
Each memory access becomes its two packet transports back to back, so both loads of a view precede all lane computation and both stores follow it.
Each packet has its own sixteen-byte alignment and bounds guard and scalar fallback; no 32-byte access is emitted.

The generated transport includes vector loads and stores with per-view actual-address alignment guards.
Each guard has a scalar fallback.
The original four-byte caller alignment requirement remains sufficient.
The scalar tail preserves incomplete groups and empty work.

The current body supports direct global `i32` and restricted `f32` elementwise operations.
The original induction variable appears as the direct memory index of grouped transport.
Integer binary index arithmetic may also read it; each lane recomputes that value from its own element index,
so readonly loads at a row quotient or column remainder remain `W` renamed scalar lane loads.
The pass accepts widths four and eight and the supported mapped descriptor only.

Shared proofs connect actual grouped execution to `W` source body executions.
Target transport laws preserve exact scalar lane bytes under the checked address conditions.
The tail proof covers every remaining source index.
Collective admission and complete refinement connect these executions to the immutable source.

Read [Execution.v](../src/forms/loop_vectorize/Execution.v), [Admission.v](../src/forms/loop_vectorize/Admission.v), and
[Refinement.v](../src/forms/loop_vectorize/Refinement.v), together with the [full guide](../src/forms/loop_vectorize/README.md).
Vector transport permits independent lane access order and supplies no stronger atomicity guarantee.

Current checker limits include contracts whose maximum permits no full group and mapped bodies with identifiers outside its accepted boundary.
Additional identifier-producing passes can therefore need a more general composition checker.
Arbitrary vector MLIR intake is a separate future capability.

## memory.fp16.pack

The pass accepts eight adjacent FP16 loads or stores with a canonical index prefix.
The prefix has seven constants and seven additions.
The source-step certifier checks the exact decoded computation and repeats admission under the same caller contract.
Accepted packing therefore retains total serial completion and cumulative refinement.

For the copy and reversal fixtures:

```python
compiler.apply(compiler.propose("memory.fp16.pack", [0], integers=[8]))
compiler.apply(compiler.propose("memory.fp16.pack", [22], integers=[8]))
```

Each packet remains 22 instructions in the decoded scalar program.
Later packing paths retain their scalar positions.
Nested serial sites use the same certifier.
The native printer checks actual sixteen-byte alignment and retains scalar fallback for two-byte-aligned callers.
Loads and stores preserve FP16 representation bits, including NaN payloads.

The [pass guide](../src/forms/fp16_packet/README.md) states the exact source pattern, shared proofs, and refusal cases.
This first consumer retains source instruction order.
AWQ requires shared scheduling and index normalization before its interleaved accesses can form those groups.
Already launched stages need further composition evidence.

## Address instructions

| Included package | Serial sites | After parallelization |
| --- | --- | --- |
| `compiler_m2/increment` | Loop `[3]`, addition `[3, 1]` | Loop `[10]` |
| `compiler_m2/scaled_add` | Loop `[2]`, multiply `[2, 1]`, addition `[2, 3]` | Loop `[9]` |
| `kernelbench_relu/serial` | Loop `[3]` | Loop `[10]` |
| `pointwise_fp32_add` | Loop `[2]` | Loop `[9]` |
| Nested increment fixture | Outer loop `[4]`, addition `[4, 1, 2]` | Current parallel pass rejects the nested body |

Package paths are relative to `bench/problems/`, except the [nested test fixture](../test/compiler/fixtures/admission/nested_increment/).
These positions apply to unchanged included sources.
Rewrites can change later paths.

## Apply and compose passes

Create each proposal from the current candidate immediately before application.
Serial operand exchange can precede parallelization.
Vectorization requires the admitted mapped stage supplied by parallelization.
The current checkers reject repeated application to their own mapped or grouped results.

`source_step` carries the new checked stage, parameter equality, and complete refinement.
`compose_source_step` relates every accepted result to the immutable source.
The [refinement chapter](SOURCE_REFINEMENT_MODEL.md) explains the common proof interface.

## Understand rejection

| Reason | Meaning |
| --- | --- |
| `unknown-pass` | Name absent from the current registry |
| `wrong-version` | Requested version differs from the registered version |
| `wrong-stage` | Requested stage differs from the registered stage |
| `stale-candidate` | Proposal identifies an earlier candidate or generation |
| `unproved-premise` | Current certifier cannot construct the requested source step |

Record the exact source, contract, current candidate, path, and parameters for a rejected request.
Inspect the supported fragment before proposing a shared compiler extension.
The [campaign guide](project/contributing.md) supplies a request template.

## Scope and validation

Each `forms/` package has its own interface and registration status.
Use the public registry when selecting current source transformations.

Run the focused pass and public checks:

```sh
make source-pass-regression source-public-regression
```

The [validation guide](REPRODUCTION_GUIDE.md) adds audits, integrity, backend, and native checks appropriate to a changed package.
External correspondence premises remain part of native acceptance.

The [output-fold guide](OUTPUT_FOLD_MAPPING.md) gives the pass limits and a max-reduction example.

## loop.map_output_folds

```python
compiler.apply(compiler.propose("loop.map_output_folds", [5], integers=[128,1024]))
```

For the max-reduction source, site `[5]` selects the batch loop.
The pass maps independent batch and column outputs while retaining each ordered inner fold.
The [guide](OUTPUT_FOLD_MAPPING.md) gives the checked source form, contract obligations, proof modules, and limits.
The [optimization report](../bench/problems/kernelbench_max_reduction/optimizations/output_folds/REPORT.md)
records the complete native comparisons and measured launch choices.

## Advisory loop-unroll count

Compiler-owned stages use the [exact decoded-execution transport](OWNED_EXACT_REWRITES.md).
The pass can select loops in either conditional branch.

```python
compiler.apply(compiler.propose("loop.unroll_hint", [18, 2, 0], integers=[16]))
compiler.apply(compiler.propose("loop.unroll_hint", [18, 2], integers=[2]))
compiler.apply(compiler.propose("loop.map_output_folds", [18], integers=[2048,256]))
```

The first request selects MaxPool2d's ordered window fold before mapping.
It inserts only `loop_annotation = #llvm.loop_annotation<unroll = <count = 16 : i32>>`.
All loop operands, results, body, order, bounds and carries remain identical.
The bounded annotation decodes to the same operational instruction; serial
reintake and the shared region-equivalence certifier construct the accepted step.

The pinned conversions carry this LLVM-typed attribute to the intrinsic LLVM
branch property. LLVM decides whether to unroll; the hint makes no guarantee.
The ineffective prefixed key, other annotations, preexisting attributes,
nonloop sites, out-of-range counts and launched stages reject.
The [shared guide](../src/forms/loop_unroll_hint/README.md) gives the proof and reuse tests.

## Grouped output mapping

`loop.output-group/v1` assigns one complete source row to each grid-stride owner.
Stores use checked affine positions `row * width + lane`.
Read indices can use source-admitted operations such as integer division.
Caller separation supplies read/write independence.
Shared ownership and capacity proofs establish disjoint actual byte events for distinct rows.
The [guide](GROUPED_OUTPUT_MAPPING.md) contains an example, the full checked premises, and proof locations.

## Store scheduling

```python
compiler.apply(compiler.propose("memory.store.sink", [21, 15]))
```

For the original AWQ source, path `[21, 15]` selects the first lane store.
The pass moves it past the next pure instruction.
A subsequent move past a load needs a separation clause for the store and load parameter allocations.
Shared proofs retain completion and exact final memory through prefixes and typed loops.
The [pass guide](../src/forms/store_schedule/README.md) shows the program, checked premises, proof files, and refusal cases.

## Load and SSA scheduling

The [scheduling guide](../src/forms/load_schedule/README.md) gives complete before/after examples.
`memory.load.hoist` selects the first instruction of a pair whose second instruction is a load.
`sequence.readonly.swap` also accepts independent integer and floating computations.
The checker derives dependencies from decoded SSA operands.
Each accepted move preserves every modeled binding, returned value, and memory byte.
Read views can overlap, and permitted input/output aliases remain valid.
Universal candidate admission and cumulative source refinement remain checked.

```python
# Body positions 1 and 2 contain independent arithmetic and a load.
compiler.apply(compiler.propose("memory.load.hoist", [1]))
# The same pair rule can move an independent index calculation earlier.
compiler.apply(compiler.propose("sequence.readonly.swap", [2, 1]))
```

The second example selects position 1 in the serial loop at position 2.
Each request moves one adjacent pair and uses empty integer/string lists.
Store pairs, control crossings, launched stages, and sites inside transport nodes fail.
The AWQ study composes these rules with store sinking and output-group mapping.

## Batch scheduling

Use `sequence.schedule/v1` to combine store sinking, load movement, and independent SSA swaps in one request.
The common path prefix selects the body; each integer position and matching mode string selects a move in the current order.
The compiler checks every intermediate decoded pair and admits the final candidate once.
See the [batch guide](../src/forms/batch_schedule/README.md) for a complete before/after example and shared proof map.

## Zero-offset index replacement

Use `index.zero.replace/v1` to prepare the first lane of a collected memory group.
The checker derives a zero fact from an index constant and an alias fact from a successful addition with that zero as its second operand.
It keeps exact scalar values, including poison, and composes the substitution through nested typed loops.
The original definitions and instruction count stay in place.

```python
compiler.apply(compiler.propose(
    "index.zero.replace", [loop_position, load_position], integers=[base_id]))
```

The pass changes one rank-one memory index.
It checks the final decoded program and admits the candidate under the original caller contract.
It supports scalar primitive prefixes and selected loop descent.
Branch descent, an unrelated loop in the prefix, launched stages, absent facts, and transport-internal sites are rejected.
A coincidental equality in the witness caller cannot supply the premise.
Read the [pass guide](../src/forms/index_zero/README.md) for parameters and tests.
Use lane rematerialization next for AWQ packet groups.

## Fresh lane index rematerialization

Use `index.lanes.rematerialize/v1` before packet packing.
It retains the old definitions and inserts seven constants and seven additions at an adjacent memory group.
It uses the base directly for lane zero and fresh sums for lanes one through seven.

```python
compiler.apply(compiler.propose(
    "index.lanes.rematerialize", [loop_position, group_position],
    integers=[base_id, fresh_base, 8]))
compiler.apply(compiler.propose(
    "memory.fp16.pack", [loop_position, group_position], integers=[8]))
```

The source must have completed the same scalar expressions before the selected group.
The checker derives expression facts through the source prefix, checks the full scalar operation, and uses live aliases to replay its operands.
A full identity scan covers source parameters, results, operands, and nested region arguments.
Generated result identities must be distinct and above that source bound.
The candidate is admitted under the original contract.

The shared path theorem composes exact memory substitution and the fourteen extra execution steps through selected nested loops.
It preserves complete final memory for every completing original source execution.
All production proofs are shared compiler proofs.
Kernel planning supplies paths, base identities, fresh ranges, and the schedule.
Normalize later sites first when groups share outer constants.

Read the [pass guide](../src/forms/index_lanes/README.md) and AWQ reproducer.
The packet pass currently accepts serial stages.
Mapped packet preservation and wide timing remain pending.

## Parallel FP16 output reduction

`parallel-half-dot-fp16/v1` constructs a candidate from the immutable original
source. The session must select `fp16-rounded-dot/v1` and retain exact history.
For the AWQ GEMV source:

```python
compiler.apply(compiler.propose("parallel-half-dot-fp16", [13, 2, 8],
                               integers=[32]))
```

The finite constructor checks the source site, scratch declarations, all SSA
roles, the publication protocol, the guarded output, and numerical syntax.
Local partials and the leader sum use FP32. The result is stored as FP16.
Every thread publishes a partial and validity word. All threads reach the
barrier. The leader runs the original ordered reduction when the guard fails.

The shared whole-output proof joins original slot values, active-write
coverage, caller-memory framing, and scratch retirement. The request supplies
no semantic proof callback. The original caller domain is unchanged.
The numerical step removes the exact-history tag and consumes the selected
output budget. A second application is refused.

The [experiment guide](../bench/problems/awq_gemv/optimizations/parallel_k/README.md)
contains the complete workflow and current finite source limits.


## Coalesce owned workgroups

Apply `gpu.coalesce_workgroups/v1` to an admitted compiler-owned stage. The request
uses an empty site list, one integer group count, and no strings. Its constructor
checks launch divisibility, target limits, scratch use, and existing four-byte
alignment. The proved exact execution step preserves caller observations and
the current numerical policy. The tracked catalog adds a zero recipe.

```python
compiler.apply(compiler.propose("parallel-half-dot-fp16", [13, 2, 8], integers=[32]))
compiler.apply(compiler.propose("gpu.coalesce_workgroups", [], integers=[8]))
```

For 4096 outputs, this example changes 4096 blocks of 32 threads to 512 blocks
of 256 threads. See [the guide](COALESCED_WORKGROUPS.md) for the coordinate map,
shared proof, refusal cases, and validation.

## Ordered worker-loop tiling

Use [the ordered tiling guide](../src/forms/loop_tile_ordered/README.md) after
`parallel-half-dot-fp16` and before hints or `gpu.coalesce_workgroups`.
The compiler derives the lane range and constant stride from source and launch facts.
The pass retains the original arithmetic steps, their order, the carried values, and the caller domain.
Each full tile executes an inner offset loop. A cleanup loop handles remaining rows.
The guide gives an executable API example and the shared proof files.

## Factor a tiled index quotient

`index.factor_tiled_quotient/v1` is an exact pass for a canonical ordered worker tile.
Its request selects the wrapper path and supplies `[width, stride, divisor_identity]`.
The compiler derives the fixed divisor and index bounds from checked setup facts.
The complete group, cleanup, and wrapper proof preserves caller memory and adds zero numerical error.
See the [pass guide](../src/forms/tile_quotient/README.md) and [shared composition interface](LOCAL_REPLACEMENT_PASSES.md).

## Participant coarsening

The [participant coarsening guide](COARSENED_PARTICIPANTS.md) gives a 32-to-16-thread example, the checked source fragment, and the complete-prefix proof structure. Apply `gpu.coarsen_participants/v1` to an admitted owned stage. Catalog version 11 binds the new entry.

The [constant lookup guide](../src/forms/constant_lookup/README.md) describes the
source-derived keys and words, raw-bit guard, publication proofs, and native
correspondence boundary.

## Owned bridge for a complete launch

`source.own_complete_launch/v1` takes empty sites, integers and strings.
It accepts an admitted complete launch with no explicit participant plan, dynamic scratch or attributions.
Kernel, launch, participants, ABI and caller schema stay identical, so owned-stage consumers such as `memory.readonly_cache` can apply after `loop.map_output_folds`.
Soundness: `complete_owned_stage_refines` in [CompleteOwnedSource.v](../src/framework/CompleteOwnedSource.v).
See the [bridge guide](../src/forms/own_complete_launch/README.md).

## Transformation sequences

`source.transform_sequence/v1` applies a finite list of base-catalog passes as one step.
A late failure rejects the whole sequence, and the sequence cannot invoke itself.
The integer list begins with the element count, then each element's version, site count, integer count, string count, sites and integers; the string list holds each name followed by its strings.
Soundness: `source_sequence_complete_memory` and `source_sequence_signature_preserved` in [the sequence extension](../src/forms/source_sequence/Extension.v).
See the [sequence guide](../src/forms/source_sequence/README.md) for the encoder.

## Lane output-fold mapping

```python
compiler.apply(compiler.propose("loop.map_output_folds_lanes", [outer], integers=[G, T, R, C]))
```

The grid has `G*T` blocks of `R*C` threads.
Row owner `(block/T)*R + thread/C` has stride `G*R`; column owner `(block%T)*C + thread%C` has stride `T*C`.
Folds, carries, FMA or mul/add, and stores remain unchanged.
Soundness: `prepared_lane_refines` in [SourceRefinement.v](../src/forms/loop_output_fold_lanes/SourceRefinement.v).
See the [lane guide](../src/forms/loop_output_fold_lanes/README.md).

## Serial loop tiling

`loop.tile_serial/v1` reuses the exact ordered full-group and cleanup construction of `loop.tile_ordered` on admitted serial stages.
The callback is copied unchanged and runs in increasing order, with no reassociation.
Soundness: `forward_complete_serial_stages_refine` in [ForwardSerialRefinement.v](../src/framework/ForwardSerialRefinement.v), with the local law `checked_ordered_tile_evaluation` in [Checked.v](../src/forms/loop_tile_ordered/Checked.v).
See the [serial tiling guide](../src/forms/loop_tile_serial/README.md).

## Packed arithmetic and FP16 vector loads

`floating.pack_half2/v1`, `integer.pack_int4_decode/v1`, `integer.pack_int4_fp32/v1` and `memory.fp16.vector_load/v1` replace scalar operations with a typed macro whose scalar expansion is the original sequence, so the decoded program is unchanged.
Serial stages use `identical_serial_stages_refine` in [LaunchRefinement.v](../src/framework/LaunchRefinement.v); owned stages use `transport_owned_decoded_outcome` in [OwnedDecodedTransport.v](../src/framework/OwnedDecodedTransport.v).
Native correspondence uses `decode_normalized_half_pair_sound` (half2), `native_int4_pair_matches_source`, `native_raw_int4_matches_source` and `fp16_load_run_reads_initial_memory`.
The packed passes need the approved packed FP16 target capability; the INT4 passes and vector loads also need 64-bit indices.
See the [half2](../src/forms/floating_half2/README.md), [paired INT4](../src/forms/integer_int4_pair/README.md), [exact INT4 FMA](EXACT_INT4_FMA.md) and [vector load](../src/forms/fp16_vector_load/README.md) guides.

## Integer subgroup reduction

`loop.reduce_i32_subgroup/v1` with `integers=[32]` partitions each readonly i32 fold over a 32-lane warp; each 128-thread block emits four outputs.
Its source step composes the ternary-dot and output-fold steps with `checked_source_refinement_trans` in [the subgroup extension](../src/forms/integer_subgroup/Extension.v).
Native selection rechecks the original body and caller separation through `source_api_subgroup_physical_admission` in [SourceSubgroupAdmission.v](../src/framework/SourceSubgroupAdmission.v).
See the [subgroup guide](I32_SUBGROUP_NATIVE.md).

## Readonly input cache

`memory.readonly_cache/v1` takes one integer, the argument position.
On a complete owned stage it cooperatively copies a dense I32 or FP32 readonly view into workgroup scratch before one publication barrier; guarded loads retain the original global load as fallback.
Soundness: the owned rule uses `transport_owned_decoded_outcome`; native correspondence uses `cache_complete_copy_matches_actual_source_load` in [ReadonlyCachePublication.v](../src/analyses/cache/ReadonlyCachePublication.v).
See the [cache guide](../src/forms/readonly_cache/README.md).

## Reassociated FP32 FMA carries

`floating.reassociate_fma_carries/v1` takes sites `[root; outer; row]` and one power-of-two lane count from 2 to 1024.
It interleaves a serial FP32 FMA fold into lane carries with a fixed balanced join; every output is within `reassociated_fma_output_budget`.
Soundness: `reassociated_fma_refines` in [FmaRefinement.v](../src/forms/reassociate_fma_carries/FmaRefinement.v), with the certificate of [KernelRelation.v](../src/forms/reassociate_fma_carries/KernelRelation.v).
See the [reassociation guide](../src/forms/reassociate_fma_carries/README.md).

## Ordered shared-tree join

`floating.ordered_shared_tree/v1` takes empty parameters.
It derives the published-partial tree from the current source and evaluates it in physical warp zero with full-mask XOR shuffles, with no reassociation and no numerical budget.
Soundness: the owned rule uses `transport_owned_decoded_outcome`; native correspondence uses `ordered_actual_publication_matches_source_tree` in [OrderedSubgroupExecution.v](../src/analyses/reduction/OrderedSubgroupExecution.v).
See the [shared-tree guide](../src/forms/ordered_shared_tree/README.md).

## Balanced parallel FP16 join

`parallel-half-dot-fp16-tree/v1` takes the same request as `parallel-half-dot-fp16`.
The leader joins validated partials with a balanced FP32 tree under the `fp16-rounded-dot/v1` budget.
Soundness: `checked_tree_parallel_stage_numerically_refines` in [TreeParallelNumericalRefinement.v](../src/numerics/output/TreeParallelNumericalRefinement.v).
See the [balanced join guide](../src/forms/parallel_reduction_tree/README.md).

## Readonly member fusion

`loop.fuse_current_readonly_members/v1` and `loop.fuse_current_readonly_flat_members/v1` take empty parameters.
They fuse the two current coarsened members' reduction loops when their controls are equal.
The first keeps separate private bodies; the flat variant uses one fresh common scope, so `floating.pack_half2` can pair their arithmetic.
Soundness: `fused_owned_stage_refines` in [FusedOwnedStage.v](../src/forms/fuse_readonly_members/FusedOwnedStage.v) and `flat_fused_owned_stage_refines` in [FlatFusedOwnedStage.v](../src/forms/fuse_readonly_flat_members/FlatFusedOwnedStage.v).
See [member fusion](READONLY_MEMBER_FUSION.md) and [common-scope fusion](READONLY_SCOPE_FUSION.md).
The unregistered experimental request `loop.fuse_readonly_members` is described in the [experimental benchmarking guide](EXPERIMENTAL_BENCHMARKING.md).

## Ordered FP32 tiled GEMM

`contraction.ordered_fp32_tiles/v1` takes `[BM, BN, BK, WM, WN, LM, blocks]`. It maps an ordered FP32 GEMM source (an FMA body or a strict multiply/add body) exactly through `loop.map_output_folds`, with one block per output tile.
Contract-facts emission for the handle it produces selects the shared/register-tiled CUDA-core kernel.
Soundness: `source_api_ordered_tile_gemm_refinement` in [OrderedTileGemmRefinement.v](../src/core/OrderedTileGemmRefinement.v), which is exact and has no device premise.
See [ordered tiled GEMM](ORDERED_TILE_GEMM.md).

`contraction.ordered_fp32_tiles_balanced/v1` takes the seven integers above followed by `[r1, BM2, BN2, WM2, WN2, LM2]`. It is the same exact mapping, with a grid of the full tiles of the first `r1*BM` rows followed by the tiles of a second, smaller tile of the same thread count for the remaining rows, so that the last wave of blocks is cut finer.
Soundness: `source_api_ordered_tile_gemm_balanced_refinement` in [OrderedTileGemmBalancedRefinement.v](../src/core/OrderedTileGemmBalancedRefinement.v), which is exact and has no device premise. See [balanced last wave](ORDERED_TILE_GEMM.md#balanced-last-wave).

## Ordered FP32 implicit-GEMM convolution

`contraction.ordered_fp32_conv/v1` takes `[BM, BN, BK, WM, WN, LM, blocks]`. It maps the strict 2D/3D convolution source exactly through `loop.map_output_folds`.
Contract-facts emission for the handle it produces selects the ordered GEMM kernel ([ORDERED_TILE_GEMM.md](ORDERED_TILE_GEMM.md)), whose B words are fetched at their convolution input addresses.
Soundness: `source_api_ordered_tile_conv_refinement` in [OrderedTileConvRefinement.v](../src/core/OrderedTileConvRefinement.v), which is exact and has no device premise.

With `[MB, C, TR, NT, grid]` it maps the strict gather form of a grouped, strided, padded transposed convolution exactly through `loop.map_output_folds`.
Contract-facts emission for that handle selects the exact phase (sub-pixel) kernel: each output is contracted over the terms of its phase class only, with the source's select-guarded FMA.
Soundness: `source_api_ordered_phase_conv_refinement` in [OrderedPhaseConvRefinement.v](../src/core/OrderedPhaseConvRefinement.v), which is exact and has no device premise.
See [ordered implicit-GEMM convolution](ORDERED_TILE_CONV.md).

## TF32 tensor-core contraction

`contraction.tf32_mma/v1` takes `[grid]` and maps a Conv1d source with `tf32-rna/v1` operands exactly.
In a session bound to `a100-tf32-mma/v1`, contract-facts emission selects the A100 `mma.sync` TF32 kernel.
Soundness: `source_api_tf32_mma_refinement` in [Tf32MmaNativeRefinement.v](../src/numerics/output/Tf32MmaNativeRefinement.v), with the device premises `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds` as hypotheses.
It also maps a 2D or 3D convolution source (unit stride and dilation, no padding or bias, any in-channel count). Emission then selects the looped kernel of `emit/Tf32ConvPrinter.v`, under `source_api_tf32_conv_refinement` in [Tf32ConvNativeRefinement.v](../src/numerics/output/Tf32ConvNativeRefinement.v), with the same premises.
See [TF32 contraction](TF32_MMA_CONTRACTION.md).
