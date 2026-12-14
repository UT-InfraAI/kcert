# Compiler reference

This reference describes the public source compiler built from the current shared registry.
Use [getting started](GETTING_STARTED.md) for a complete example.
Use [background](BACKGROUND.md) for terminology.

## Supported source

| Property | Current public support |
| --- | --- |
| Envelope | One GPU container module, one GPU module, one selected kernel function |
| Initial launch | One block and one thread |
| Control | Instruction sequences, nested bounded serial `scf.for`, and typed readonly `scf.if` regions |
| Region results | Ordered scalar loop carry lists, one scalar conditional result, and result-free kernel return |
| Scalar parameters | Checked integer and index parameters |
| Buffers | Static rank-one identity-layout `i8`, `i16`, `i32`, `i64`, or `f16`/`f32` memrefs |
| Integer scalar types | Selected `i1`, `i8`, `i16`, `i32`, `i64`, and index operations |
| Index representation | Selected 64-bit target index semantics |
| FP16/FP32 source operations | Exact loads/stores, valid raw constants, addition, FP32 subtraction, multiplication, FP32 division, strict FP32 `math.sqrt`, declared FP32 software `math.exp {kcert.arithmetic = "fp32-exp-software/v2"}`, declared approximate FP32 `math.exp {kcert.arithmetic = "fp32-exp-approx/v1"}` , `arith.divf {kcert.arithmetic = "fp32-div-approx/v1"}`, `math.log {kcert.arithmetic = "fp32-log-approx/v1"}`, `math.log1p {kcert.arithmetic = "fp32-log1p-approx/v1"}` and `math.erf {kcert.arithmetic = "fp32-erf-approx/v1"}`, OLE/OGT/UNO comparison, select, signed/unsigned integer conversion, FP16/FP32 format conversion, and FP16/FP32 FMA |
| FP16/FP32 arithmetic flags | Absent or empty (`fastmath<none>`) fast-math flags; other flags and explicit rounding-mode attributes refuse; nearest-even addition, subtraction, multiplication, division, square root, FMA, integer conversion and FP16 truncation |
| Serial memory dependencies | Permitted with checked bounds, permissions, and required initialization |

Current public intake supports ordered lists of integer, index, FP16, and FP32 scalar loop carries with checked initialization and yield types.
The [scalar control guide](SCALAR_CONTROL_GUIDE.md) gives two-carry loops, lazy readonly branches, scope rules, and mapped wrapper examples.
Typed serial loops also accept bounded dynamic lower values with a checked positive constant step. [The ordered GEMV guide](ORDERED_GEMV_PASSES.md) gives a cleanup-loop example.
The [typed-loop guide](TYPED_LOOP_GUIDE.md) explains this extension.
A readonly conditional has one scalar result and complete typed branches. Its branches permit nested readonly loops and supported scalar instructions.
Branch stores, barriers, scratch declarations, scalar FP parameters, memref carries, and arbitrary vector operations require further intake support.
Signed and unsigned integer-to-FP16/FP32 conversion has shared public admission.
The [FP16 guide](FP16_PUBLIC_GUIDE.md) explains storage, arithmetic, mapping, and native comparisons.
The [literal guide](FLOATING_LITERAL_GUIDE.md) describes exact decimal rounding,
raw hexadecimal constants, signed zero, infinity, and NaN payload retention.
FP16 extension and nearest-even FP16 truncation use shared public admission.
The [mixed-precision guide](MIXED_PRECISION_FOLDS.md) gives conversions, bounded shifts, and ordered fold observations.
FP32 `math.fma` has shared public admission and emission. [The FMA guide](FP32_FMA_PUBLIC_GUIDE.md) describes its completion guarantee and the separate fusion obligation.
Strict FP16 FMA uses a checked [direct native intrinsic](FP16_FMA_GUIDE.md).
Strict FP32 `math.sqrt` uses shared unary semantics and a checked
[nearest-even native intrinsic](FP32_SQRT_GUIDE.md); FP16 and relaxed flags are refused.
Strict FP32 `arith.subf` is IEEE subtraction `x + (-y)`, proved equal to Flocq `Bminus` and to
addition of the sign-flipped bit pattern; see the [subtraction guide](FP32_SUBTRACT_GUIDE.md). FP16 subtraction is refused.
Strict FP32 `arith.divf` rounds once to nearest-even; FP16 division and relaxed flags are refused. See the [floating compute model](FLOATING_COMPUTE_MODEL.md).
Declared FP32 `math.exp {kcert.arithmetic = "fp32-exp-software/v2"}` has the strict software semantics and error bound in the [software exponential guide](FP32_SOFTWARE_EXP_GUIDE.md);
unannotated `math.exp`, other versions, other widths and nonempty fast-math flags are refused.
The declared approximate profiles `fp32-exp-approx/v1` (relative error `2^-20`) and
`fp32-div-approx/v1` (relative error `2^-21`) are fixed graphs of strict primitives with
proved bounds; see the [approximate operations guide](FP32_APPROX_GUIDE.md).
The declared logarithms `fp32-log-approx/v1` (relative error `2^-21` for `x > 0`) and
`fp32-log1p-approx/v1` (relative error `2^-20` for `x > -1`, accurate near zero) have no
additive term; unannotated `math.log` and `math.log1p` are refused. See the [logarithm guide](FP32_LOG_GUIDE.md).
The declared error function `fp32-erf-approx/v1` satisfies `|y - erf x| <= 2^-22 |erf x| + 2^-150` for every
finite input, with exact signed zeros, `erf(+-inf) = +-1` and canonical NaN; unannotated `math.erf` is refused.
Its printed expansion branches on `|x| < 1`. See the [error function guide](FP32_ERF_GUIDE.md).
The declared hardware profiles `fp32-exp-hw/v1`, `fp32-div-hw/v1` and `fp32-log-hw/v1` emit `ex2.approx.f32`,
`rcp.approx.f32` and `lg2.approx.f32`; their meaning uses the hardware model of the memory configuration
(theorems that need its bounds take `fp32_hardware_documented hw` as a hypothesis; no axioms),
and the target library and the CPU model use the witness model. See the [hardware operations guide](FP32_HW_APPROX_GUIDE.md).
Floating-to-integer conversion requires further public support.
The [minimum model](MINIMUM_A100_MODEL.md) separates these scope boundaries.

Readable views require initialization across their complete static capacity.
Writable views can begin with uninitialized bytes when their source operations need no initial reads.
Aliases require valid descriptors and the applicable contract conditions.
Parallelization additionally checks iteration independence and its narrower source shape.

Dense caller allocations have a 1 MiB limit.
[Compact byte sources](SHARED_LAUNCH_AND_BUFFER_SUPPORT.md) support larger capacities with checked initialization and bounded observation windows.
The wire uses signed 64-bit JSON integers and rejects out-of-range fields.
Stored integer bytes can represent every admitted bit pattern.

### Integer operation families

The primitive totality rule accepts these checked families with matching types and supported properties:

| MLIR operations | Modeled behavior |
| --- | --- |
| `arith.constant` | A canonical typed integer or index literal |
| `arith.addi`, `arith.subi`, `arith.muli` | Modular integer arithmetic; checked index facts where memory or control needs bounds |
| `arith.andi`, `arith.ori`, `arith.xori` | Bitwise operations |
| `arith.cmpi` | Supported signed and unsigned integer comparison predicates |
| `arith.extsi`, `arith.extui`, `arith.trunci` | Checked integer width conversions |
| `arith.index_cast`, `arith.index_castui` | Checked signed or unsigned integer/index conversions |
| `arith.select` | Typed selection from a defined condition |

Overflow properties must be empty or the supported explicit no-flag representation.
Positive constant `arith.divui` and `arith.remui` on a nonnegative bounded index have shared interval admission rules.
These rules support group and column indexing with derived result bounds.
The [remainder guide](INDEX_REMAINDER_ADMISSION.md) gives checked conditions and examples.
The `integer.constant-shift` rule admits `arith.shli`, `arith.shrsi`, and `arith.shrui` on integer types when the amount is a source constant below the bit width.
The `integer.bounded-shift` rule also accepts a source-derived integer interval contained in `[0, bit_width)`.
An unsigned index cast retains a fitting interval through `integer.index-cast-range/v1`.
[The mixed-precision guide](MIXED_PRECISION_FOLDS.md) shows an AWQ bit extraction example.
Integer constant facts retain the canonical source bits.
The rule checks operand types, supported properties, and a fresh result binding.
Oversized amounts, variable amounts without bound evidence, exact flags, and overflow promises reject admission.
Other division forms and remainder require further admission evidence.
[ScalarShiftAdmission.v](../src/analyses/admission/ScalarShiftAdmission.v) supplies the shared completion proof.
An admitted index value still needs a checked interval before it can justify a memory access.
[ScalarTotality.v](../src/spec/ir/ScalarTotality.v) and [NormalizedPrimitive.v](../src/spec/ir/NormalizedPrimitive.v) define the current families and decoding.

### Integer-to-floating conversion

The registered `integer.to-float/v1` rule accepts `arith.sitofp` and `arith.uitofp` with a defined integer operand and a fresh floating result.
It uses the declared width and signedness, and preserves the modeled rounding and overflow behavior.
Public text supports conversion to FP16 and FP32 with nearest-even rounding.
The shared certificate covers both formats and the modeled rounding modes.
[FloatingConversionTotality.v](../src/spec/ir/FloatingConversionTotality.v) proves defined result storage for every defined integer input.
[IntegerToFloatAdmission.v](../src/analyses/admission/IntegerToFloatAdmission.v) connects it to the composable rule interface.
Floating-to-integer conversion needs additional definedness premises and remains outside this rule.

## Construct a session

The default `PINS` comes from `KCERT_TOOLCHAIN_PINS` when that environment variable is set before Python imports the compiler.
Otherwise it uses `docs/toolchain_pins.json`.
An explicit `pins=` argument selects a different file for that session and its native build.
The [installation guide](INSTALLATION.md#5-activate-the-environment-and-select-local-paths) explains local path configuration and receipt binding.

```python
Compiler(source, contract, witness, *, device, numerical_policy="exact",
         executable=ROOT / "outputs/public/source_core",
         pins=PINS, request_timeout=60, persistent=True, profile=None)
```

`persistent=True` (the default) keeps one `--session` compiler process that retains the checked admission and schedule between requests.
`persistent=False` starts a fresh process that replays the whole schedule for every request; it is several times slower.

Import `Session`, `Rejected`, and `InternalError` from `kcert` (see [Pipeline Session API](reference/pipeline-session.md) and [API stability](API_STABILITY.md)).
`source` is MLIR text (`bytes`, `str`, or `Path`).
`contract` and `witness` are decoded JSON objects (or file paths; `witness` may be omitted and synthesized).
`device` is a symbolic label for model-only use or a CUDA device label (`"cuda:0"`) for native use.

`request_timeout` is a positive finite number of seconds per extracted-checker request.
It controls host waiting time and leaves legality and evaluator budgets unchanged.
The compiler derives target and numerical metadata from the selected checked source.
`profile` selects a [target profile](TARGET_PROFILES.md). The default `None` selects `a100@v0` (or the profile named by `KCERT_PROFILE`) and sends no profile field. The other profile is `h100@v0`.
`description["target_profile"]` records the selected profile.

`numerical_policy` selects a compiled numerical profile. The default `"exact"`
uses the target's exact profile. FP16 output folds can select `"fp16-rounded-dot/v1"`
or `"fp32-rounded-dot/v1"`. The A100 also has an explicit opt-in
`"a100-mma-fp16/v1"` profile for the reviewed sequential tile envelope.
The extracted checker derives the output scope from
the original source and rejects an unsupported profile or output structure.

`description["numerical_contract"]` records the selected profile, source binding,
and output scope. `description["numerical_evidence"]` records the candidate's
proved contribution. Exact passes have zero added error under each supported
profile. `parallel-half-dot-fp16` supplies a proved numerical execution step
under `fp16-rounded-dot/v1`. Its execution recipe and `output_budgets(caller)`
record the contribution derived from the immutable original source.

Read the [numerical contract guide](AWQ_GEMV_NUMERICAL_CONTRACT.md#select-a-policy-in-the-compiler)
for a complete example.

## Python operations

| Operation | Result |
| --- | --- |
| `admission_capabilities()` | Built admission guarantee and registered rule descriptions |
| `description` | Current candidate identity, generation, target, launch, ABI, registry, and admission metadata |
| `problem` | Immutable source, contract, witness, normalization, build, policy, and target identity data |
| `propose(name, sites, version=1, stage="normalized-gpu", integers=None, strings=None)` | Data-only request bound to the current candidate |
| `apply(proposal)` | Accepted new description; raises `Rejected` on failure |
| `query(name, sites, witness, version=1, candidate=None)` | Bound analysis result and status |
| `validate_caller(caller)` | Boolean contract acceptance |
| `execute_original(caller)` | Concrete modeled source observation |
| `execute(caller)` | Concrete modeled candidate observation |
| `emit()` | Current emitted MLIR bytes |
| `artifact()` | Tuple of emitted bytes and replay dictionary |
| `replay(receipt)` | Reconstructed exact emitted bytes |
| `check_resources(receipt)` | Boolean acceptance of a bound resource request |

The adapter deep-copies constructor data and checks immutable bindings on every request.
An executable change invalidates an existing session.
The public request path reconstructs admission and the transformation schedule.
Persistent admitted-session caching remains planned work.

Execution probes have bounded evaluator and observation limits.
Small dense callers return an `allocations` observation.
Windowed callers return a `windows` observation with explicit finite comparison scope.
Use native execution for benchmark-scale work.

## Instruction paths

Paths are lists of zero-based instruction positions in the current decoded body.
Each additional component descends into a loop body.
The API currently requires the client to identify sites.

```text
[3]       fourth function-body instruction
[3, 1]    second instruction inside that loop
[4, 1, 2] third instruction inside the nested loop at [4, 1]
```

Operand exchange preserves positions.
Parallelization inserts seven mapping instructions before its selected loop.
For the unchanged increment source, `[3]` becomes `[10]`.
For the unchanged FP32 addition source, `[2]` becomes `[9]`.

## Passes

All registered passes have version one and stage `normalized-gpu`.

| Name | Sites | Integer parameters | Accepted stage |
| --- | --- | --- | --- |
| `integer.add.swap` | Selected addition path | `[]` | Serial source |
| `integer.multiply.swap` | Selected multiplication path | `[]` | Serial source |
| `loop.parallelize` | One top-level loop path | `[grid_x, block_x]` | Independent flat serial elementwise loop |
| `loop.vectorize` | One mapped top-level loop path | `[4]` or `[8]` | Supported mapped elementwise loop |
| `loop.map_rectangular` | One top-level outer loop path | `[grid_x, block_x]` | Independent serial rectangular loops with readonly row setup |
| `loop.map_output_folds_lanes` | One top-level outer loop path | `[row_groups, column_tiles, row_lanes, column_lanes]` | Executed 2D lane owners, retained ordered folds, source-bound caller capacity, physical collective admission and complete caller-memory refinement; see [lane mapping](../src/forms/loop_output_fold_lanes/README.md) |
| `loop.output-group` | One top-level row loop path | `[grid_x, block_x]` | Independent serial rows with affine grouped stores and shared readonly inputs |
| `loop.map_output_folds` | One top-level outer loop path | `[grid_x, block_x]` | Independent output loops with readonly serial folds and same-index in-place epilogue updates; strict bounded output-loop hints retained |
| `loop.map_output_folds_tiled` | outer channel/output loop | batch groups, block threads, column tiles; optional `static_launch`, `static_grid`, `static_block` | exact ordered fold with proved disjoint column ownership; strided stores `(S*P)*row + k*P + column` and same-index in-place epilogue updates per owner; see [tiled mapping](TILED_OUTPUT_FOLD_MAPPING.md) |
| `loop.unroll_hint` | One loop path, including conditional branches in owned stages | `[count]`, 2 through 64 | Serial or admitted owned source; bounded advisory LLVM count; decoded execution unchanged |
| `floating.ordered_max` | One FP32 carry-loop path, including nested serial sites | `[]` | Exact canonical first-tie, last-NaN max suffix; equal fuel count and poison behavior |
| `parallel-half-dot-fp16` | Original dot path | `[lanes]` | Source-bound nested FP16 output context, selected FP16 policy, and retained exact history |
| `loop.distribute_carries` | Original outer, output and 32-carry fold paths | `[rows; columns; group; shift]` | Checked independent FP32 carry components, fixed reduction, readonly inputs and separated FP16/FP32 output |
| `loop.warp_fold_tree` | Empty | `[32, warps]`, warps 1 through 32 | Serial source with F families of 32 independent FP32 carries, the explicit power-of-two tree `s[j] + s[j+h]` in source order, and a lane-uniform epilogue with one store; contract-facts emission selects one warp per output with XOR shuffles; see [warp-fold tree](WARP_FOLD_TREE.md) |
| `contraction.ordered_fp32_tiles` | Empty | `[BM, BN, BK, WM, WN, LM, blocks]` | Serial ordered FP32 GEMM (caller rows and K, constant pitch and columns, FMA or strict multiply/add body); `TM`, `TN` multiples of 4; tile within the caller bounds; scratch at most 48 KB; exact mapping; contract-facts emission for this handle selects the shared/register-tiled kernel; see [ordered tiled GEMM](ORDERED_TILE_GEMM.md) |
| `contraction.ordered_fp32_tiles_balanced` | Empty | `[BM, BN, BK, WM, WN, LM, blocks, r1, BM2, BN2, WM2, WN2, LM2]` | The source of `contraction.ordered_fp32_tiles` with a row-major A and no mask; both tiles valid and printable with the same thread count, the second tile's shared buffers no larger than the first's, `r1 >= 1` full tile rows of `BM` below the second tile's rows; exact mapping with a grid of both tile grids; contract-facts emission prints one kernel with the full-tile text for the first blocks and the second tile's text for the rest ([balanced last wave](ORDERED_TILE_GEMM.md#balanced-last-wave)) |
| `contraction.tf32_mma` | Empty | `[grid]`, 1 through 65535 | Conv1d source with `tf32-rna/v1` spelled on both operands and an FP32 FMA fold (`ic` outer, tap inner), OC a multiple of 16 up to 512, IC a multiple of 8, KW 1 through 5; exact mapping; in an `a100-tf32-mma/v1` session contract-facts emission selects the `mma.sync` TF32 kernel under the proved output budget; see [TF32 contraction](TF32_MMA_CONTRACTION.md) |
| `source.own_complete_launch` | Empty | `[]` | Existing admitted complete launch, no attributions or dynamic scratch; exact invocation/result identity for owned-stage consumers |
| `gpu.coarsen_participants` | Empty | `[factor]` | Admitted owned stage, exact block division, checked pure setup, one root barrier, and identity layouts |
| `gpu.coalesce_workgroups` | Empty | `[groups]` | Admitted owned stage, exact launch division, supported 32-bit scratch, one root barrier, and checked target alignment |
| `loop.fuse_current_readonly_members` | Empty | `[]` | Two checked current coarsened members; fused loop with separate private bodies and exact source publications |
| `loop.fuse_current_readonly_flat_members` | Empty | `[]` | Two checked current coarsened members with readonly primitive chains; one fresh common scope, complete launch admission, and exact caller output |
| `loop.tile_serial` | Typed serial loop path through admitted prefixes and void output loops | `[width, stride]`, width 2 through 64 | Source-derived bounds, exact callback order, complete full groups/cleanup, candidate re-admission and complete caller-memory refinement |
| `loop.reindex` | Typed serial loop path through admitted prefixes and void output loops | `[0, width, stride]` (split), width 2 through 1048576; `[2]` (coalesce) | Split: the `loop.tile_serial` construction and proof with a wider width policy. Coalesce: a carry-free perfect nest becomes one flat loop with `i0 = i / B`, `i1 = i mod B`, exact. Interchange is not registered yet ([loop.reindex](passes/loop.reindex.md)) |
| `loop.tile_ordered` | One FP32/I1 strided owned worker-loop path before coalescing | `[width, stride]`, width 2 through 64 | Checked launch-derived stride, lane and row ranges, straight callback body, exact decoded replacement, and complete phase admission |
| `floating.half-dot.fma` | One FP32 reduction-loop path, including nested serial sites | `[]` | Serial ordered dot with a recognized FP16 operand prefix |
| `floating.pack_half2` | First of two adjacent FP16 adds or multiplies | `[]` | Strict independent lanes; checked scalar expansion; serial or decoded-identical owned stage; approved packed target capability |
| `integer.pack_int4_decode` | First of two adjacent i32-to-FP16 conversions | `[]` | Static equal load addresses, mask 15, bit positions 16 apart; checked source context; approved packed target capability |
| `memory.fp16.pack` | One canonical group path, including nested serial sites | `[8]` | Serial source with 14 canonical index primitives and eight FP16 accesses |
| `memory.fp16.vector_load` | Empty | `[]` | Every run of eight consecutive FP16 lanes of one rank-one view; serial or decoded-identical owned stage; see the [vector load guide](../src/forms/fp16_vector_load/README.md) |
| `memory.constant_lookup` | Empty | `[]` | 15 source-derived `cmpi eq`/`select` pairs with literal keys 0 through 14 and an FP32 or i32 default; 64-bit indices; serial, launched or owned stage; retained primitive expansion and guarded 64-byte workgroup table; see the [lookup guide](../src/forms/constant_lookup/README.md) |
| `memory.readonly_cache` | Empty | `[argument_position]` | Complete owned sm_80 stage with 64-bit indices and 1-1024 x-only threads; one static dense identity I32/FP32 global view that is readable, fully initialized, 4-aligned and separated from every store; copied to workgroup scratch before one barrier; guarded fallback load; see the [cache guide](../src/forms/readonly_cache/README.md) |
| `integer.packed_dot4` | Empty | `[]` | Four checked signed-byte products from arbitrary i32 words, modular accumulator, and retained scalar intermediates; serial or admitted owned stage; see the [dot4 guide](../src/forms/integer_packed_dot4/README.md) |
| `loop.reduce_i32_subgroup` | Empty | `[32]` | Serial source with a checked sixteen-product ternary dot or readonly i32-load fold; sm_80 with 64-bit indices; full-warp modular i32 partition, four outputs per 128-thread block, non-aliased output and source-bound group count; retained scalar reference; see the [subgroup guide](I32_SUBGROUP_NATIVE.md) |
| `memory.store.sink` | One store path, including nested serial sites | `[]` | Serial store followed by a pure primitive or a separated caller-view load |
| `memory.load.hoist` | First instruction of one adjacent pair, including nested serial sites | `[]` | Serial independent arithmetic/load pair with a load second |
| `sequence.readonly.swap` | First instruction of one adjacent pair, including nested serial sites | `[]` | Serial independent arithmetic/load pair |
| `sequence.schedule` | Common serial body path prefix | Nonnegative current pair positions | Supported serial scheduling laws; one final admission |
| `index.zero.replace` | One serial rank-one memory path | `[existing_base_id]` | Source-derived add-zero alias; scalar prefixes and nested loop descent |
| `index.lanes.rematerialize` | One eight-lane serial memory-group path | `[base_id, fresh_base, 8]` | Source-derived fresh replay; scalar prefixes and nested loop descent |
| `index.narrow_readonly` | One serial straight-line readonly loop path, including nested serial sites | `[32]`; strings empty or `["wide_sums"]` | Source-derived nonwrapping index add/multiply and positive-constant unsigned div/rem narrowed to unsigned i32 with widened results; `wide_sums` narrows only multiply/div/rem and keeps additions index-typed, so an unrolled loop's loads share one 64-bit base with constant offsets; original loop controls, parameters and view types retained; a request with no narrowing refuses; see the [narrowing guide](../src/forms/index_narrow/README.md) |

The experimental `loop.fuse_readonly_members` request is not a registered verified pass; the [experimental benchmarking guide](EXPERIMENTAL_BENCHMARKING.md) describes its unverified artifacts. The registered fusion passes are `loop.fuse_current_readonly_members` and `loop.fuse_current_readonly_flat_members`.

`sequence.schedule` requires one mode string per integer position: `store-sink`, `load-hoist`, or `readonly-swap`.
The script must contain at least one move.
All other current string parameter lists are empty.
The [lane-rematerialization guide](../src/forms/index_lanes/README.md) defines fresh ranges, extra decoded steps, group order, and exact source replay.
The [zero-index guide](../src/forms/index_zero/README.md) defines source-derived facts and scoped index substitution.
The [batch guide](../src/forms/batch_schedule/README.md) defines positions, nested prefixes, atomic refusal, and proof composition.
The [load and SSA scheduling guide](../src/forms/load_schedule/README.md) explains operand independence, ordinary aliases, and nested paths.
The checked A100 table also supports [eight-lane FP16 transport](FP16_PACKET_TRANSPORT.md).
The registered `memory.fp16.pack` consumer accepts canonical adjacent scalar groups.
Its packet node retains the original decoded scalar instructions.
Packing paths count existing transport nodes by their scalar expansion lengths.
The [pass guide](../src/forms/fp16_packet/README.md) defines the accepted pattern and current serial-stage limit.
The registered `loop.vectorize` pass accepts width four or width eight for its existing I32/FP32 fragment; width eight uses two four-lane transports per access.
The [pass catalogue](VERIFIED_PASSES.md) describes computation changes, premises, proof sources, and current limitations.
Pass availability comes from `description["registry"]` and the pass records in [StrictPassCatalog.v](../src/core/StrictPassCatalog.v) and [PassCatalog.v](../src/numerics/registry/PassCatalog.v).
Historical form directories have their own interfaces and registration status.

## Analyses

The following witnesses use exact JSON shapes.
Python `None` becomes JSON `null`.

| Name | Sites | Witness |
| --- | --- | --- |
| `memory.primitive-effect` | Instruction path | `"scalar"`, `"read"`, or `"write"` |
| `ssa.operand-dependency` | Instruction path | `{"position": p, "operand": ssa_id}` |
| `scalar.index-range` | Entry path `[]` | `{"index": ssa_id, "extent": size, "lower": lo, "upper": hi}` |
| `memory.initialized-read` | Entry path `[]` | `{"view": ssa_id, "index": ssa_id}` |
| `memory.iteration-independence` | Loop path | `None` |
| `floating.half-dot-step` | FP32 carried-loop path | `None` |

Range query upper bounds are exclusive.
The [dot-step query](HALF_DOT_SOURCE_COUPLING.md) checks an FP16 operand prefix and an ordered FP32 arithmetic tail.
Its shared proofs connect actual source execution to scalar and ordered-loop traces.
The registered parallel reduction uses the complete shared numerical output proof.
It selects a [capacity-dependent product guard](CAPACITY_DEPENDENT_DOT_GUARDS.md)
from the original source. The source context uses signed index headroom; the
pass checks its own arithmetic capacity.
Further numerical transformations require their own refinement proofs.
Entry queries use generated initial facts and normalized SSA identities.
The public API currently exposes no automatic SSA identifier or nested-site discovery service.

| Status | Meaning |
| --- | --- |
| `proved` | Checked evidence establishes the requested fact |
| `violated` | The checker establishes a contradiction to the requested fact |
| `unproved` | Available rules establish neither requested success nor violation |
| `stale` | The query identifies a different current candidate |

After a rewrite, query the new candidate again.
Passes establish their required premises through their own sound checks.

## Rejection

`Rejected` inherits from `ValueError` and can contain a copied `diagnostic` dictionary.
Intake diagnostics can identify a source `path` and a checker `reason`.
The [admission chapter](SOURCE_ADMISSION_MODEL.md#discover-capabilities-and-use-rejection-paths) gives an executable example.

Common pass rejection reasons are `unknown-pass`, `wrong-version`, `wrong-stage`, `stale-candidate`, and `unproved-premise`.
A failed `apply` leaves the current Python description and schedule unchanged.
An unproved premise can reflect missing checker support or unmet semantic conditions.
Inspect the source, contract, pass fragment, and diagnostics before deciding which extension is needed.

## Internal errors

An internal failure of the extracted compiler is never reported as a refusal.
Examples are stack or heap exhaustion, an assertion, a failed internal lookup, or an extracted-natural overflow.
The wire answers `{"ok": false, "reason": "internal-error", "exception": NAME}`.
`NAME` is the OCaml exception, for example `Stack_overflow`.
Every operation can return this answer.
Refusals such as `caller-rejected`, `rewrite-rejected`, `source-admission-rejected` and `malformed-request` only cover genuine refusals and malformed requests.

The Python frontend raises `InternalError` from `kcert` for this answer.
It also raises `InternalError` when the compiler process exits abnormally.
`InternalError` inherits from `RuntimeError`, not from `Rejected` or `ValueError`.
Code that skips refused candidates therefore stops on an internal error instead of skipping it.
`error.exception` holds `NAME`.
The sealed OCaml interface raises `Public_source.Internal_error NAME` in the same cases.

Both compilers use the default stack: 8 MiB for bytecode and the `ulimit -s` stack for native code.
The extracted list and string concatenations are tail-recursive.
The tiled GEMM `dense_caller(50, 9)` execution and the TF32 emission with 2240 contraction terms also complete with a 1 MiB stack.
If a larger request answers `internal-error` with `Stack_overflow`, increase the stack and run the request again:

- bytecode: set `OCAMLRUNPARAM=l=<words>`, for example `l=64M`;
- native code: set `ulimit -s <KiB>` in the shell that starts the compiler.

Run `make bytecode-public-smoke` to run a subset of the public API tests with the bytecode compiler.
Most API tests select the native compiler by default.

## Command line

Check host readiness (`source_core`, LLVM/MLIR 22, `ptxas`, `cuobjdump`, libdevice, NVIDIA driver, and target profile) with `kcert doctor`:

```sh
python3 -m kcert.cli doctor --profile a100@v0
```

Use the Python `kcert.Session` API (`Session.lower`, `Session.recipe`, `Session.replay`, `Session.build`) for admitting programs, applying verified rewrites and passes, replaying recipes, and building binaries. See [`docs/examples/quickstart.py`](examples/quickstart.py) for an end-to-end example.

## Native artifacts

| Operation | Meaning |
| --- | --- |
| `runtime.launch.source.device_identity()` | Actual `cuda-uuid:<hexadecimal-bytes>` identity |
| `runtime.build.source_artifact.build(compiler, directory)` | Build and resource-check an accepted candidate; return its receipt path |
| `runtime.build.source_artifact.verify(path, compiler)` | Verify receipt, tools, exact files, replay, resource bindings, and binary bytes |
| `runtime.launch.source.execute(compiler, path, caller)` | Execute and compare the supported source-derived native observation |

The [user guide](REPOSITORY_USER_GUIDE.md#build-and-validate) gives a complete native excerpt.
The current high-level build operation loads the function to inspect limits and requires a CUDA context.
Some experiment runners provide a separate artifacts-only path for offline lowering.

## Correctness boundary

Public source intake requires total admission for the entire declared contract domain.
Registered transformations preserve complete modeled observations and candidate completion.
Composition retains the immutable original source relation.

The [packed FP16 guide](../src/forms/floating_half2/README.md) gives a two-lane example,
source checks, exact stage transport, and native measurements.
The [common-scope fusion guide](READONLY_SCOPE_FUSION.md) explains catalog version 14
and its composition with checked half2 arithmetic and workgroup coalescing.

Exact floating passes preserve deterministic reference bits.
The parallel reduction preserves the selected source-bound numerical relation.
Supported native arithmetic descriptors permit alternative NaN encodings in active arithmetic output cells.
Other initialized bytes remain exact under the stated comparison scope.
The native arithmetic descriptor supports flat FP16/FP32 elementwise loops, complete FP16/FP32 output groups, and FP32 rectangular row-major loops with a constant pitch.
The [output-group guide](ARITHMETIC_OUTPUT_GROUPS.md) gives the source form, checked lane coverage, proof premises, and refusal cases.
The rectangular descriptor derives its active cell count as the caller row count multiplied by the source pitch.
Arithmetic NaN encodings can differ only in those output cells.
On exact stages, non-NaN results retain exact checks. Numerical stages use the
checked caller-bound output budget. Inputs, inactive output, and allocation
padding retain exact checks in both cases.
The [FP32 guide](FP32_POINTWISE_GUIDE.md#descriptor-scope) gives the FP32 descriptor schemas and examples.
The [FP16 guide](FP16_PUBLIC_GUIDE.md#native-comparisons) gives the format-specific descriptor and its exact framing rules.
Unsupported arithmetic observation descriptors are rejected by the native wrapper.

External parser, converter, printer, compiler, ABI, driver, and device correspondence remain explicit premises.
The declared hardware profiles `fp32-exp-hw/v1`, `fp32-div-hw/v1` and `fp32-log-hw/v1` add no axiom and one more premise: the named device premise `a100_fp32_approx_instructions_conformance hw ex2 rcp lg2`, that `ex2.approx.f32`, `rcp.approx.f32` and `lg2.approx.f32` compute a hardware model `hw` with the documented properties (`spec/target/HardwareArithmetic.v`).
The premise is a hypothesis of `hardware_native_instruction_refinement`. The [hardware guide](FP32_HW_APPROX_GUIDE.md) states the model, the hypothesis, their audit, the premise and its validation.
The [refinement chapter](SOURCE_REFINEMENT_MODEL.md) explains the quantified statement and audit boundaries.

The [output-fold guide](OUTPUT_FOLD_MAPPING.md) gives the pass limits and a max-reduction example.

Masked ordered FP32 folds use [source-derived native observation scopes](MASKED_ORDERED_FOLD_OBSERVATION.md).


## Native argument metadata

`Compiler.emit(argument_metadata="contract-noalias")` and
`Compiler.artifact(argument_metadata="contract-noalias")` select a compiler-owned
native emission recipe for serial, numerical, and compiler-owned GPU stages.
The parameter-preservation theorem connects each stage to the original caller signature.
The selected numerical relation remains unchanged. The default `none` recipe retains
ordinary source-emission syntax. Discover available recipes and the actual
Boolean mask through `compiler.description["argument_metadata"]`.

The Coq analysis marks a pointer argument only when the immutable caller schema
explicitly separates it from every other pointer argument. Scalar arguments and
incompletely separated pointers remain unmarked. This preserves aliases allowed
by the original contract. Universal proofs connect every marked argument to
complete distinct allocations and canonical physical/virtual mapping ranges.
For example, two input pointers may alias each other while a third output
pointer is separate from both. Only the output receives the promise. The
ordinary instruction printer retains the actual accepted body.

`contract-bounds` emits unsigned index predicates proved from existing scalar
requirements. `contract-facts` composes those predicates with pointer separation.
The descriptor's `index_upper_bounds` lists exclusive bounds or `null` at each
actual argument position. A bound is emitted only for an index argument with an
explicit ordered nonnegative clause whose exclusive upper bound is strictly
below the signed index limit. Missing, negative, wide and non-index clauses omit
the fact and preserve the original caller domain. The compiler checks the actual
SSA argument identity, bound representation and fresh predicate names, then
prepends `arith.constant`, unsigned `arith.cmpi` and `llvm.intr.assume` operations.
Universal proofs establish that each predicate is true for every original valid
caller after the composed pass chain.
Both recipes also assume pointer alignment. For each pointer argument whose
buffer requirement states a power-of-two alignment larger than the view's
element storage size, the prologue extracts the aligned pointer and assumes
that its residue is zero. An alignment equal to the element size is the natural
ABI alignment and is not emitted: the pointer-to-integer extraction would
otherwise stop LLVM from selecting non-coherent readonly loads (`ld.global.nc`)
without adding a fact.
`contract_native_alignment_plan_true` proves that every valid caller maps the
view at such an address. LLVM can then remove the alignment guard of an FP16
load run. The ordinary instruction body follows
unchanged. These recipes do not accept caller-supplied assumptions or text.

`runtime.build.source_artifact.build` accepts the same `argument_metadata` option.
Receipts bind the recipe, exact emission, immutable source/contract, full pass
replay and compiler identity. Replaying a native artifact starts from its original
source and receipt. Native annotations do not broaden the source-intake grammar.
Unknown recipes and resealed recipe/contract changes refuse. Tracked numerical
execution handles currently expose only ordinary emission. LLVM's interpretation
of these promises remains inside the existing external backend boundary.
See the shared request and proof links.
The native index-bound request
records the predicate proofs, supported fragment and cross-source validation.

## Factor a tiled index quotient

`index.factor_tiled_quotient/v1` is an exact pass for a canonical ordered worker tile.
Its request selects the wrapper path and supplies `[width, stride, divisor_identity]`.
The compiler derives the fixed divisor and index bounds from checked setup facts.
The complete group, cleanup, and wrapper proof preserves caller memory and adds zero numerical error.
See the [pass guide](../src/forms/tile_quotient/README.md) and [shared composition interface](LOCAL_REPLACEMENT_PASSES.md).

The [paired INT4 guide](../src/forms/integer_int4_pair/README.md) explains the source checks and native arithmetic proof. Catalog version 15 adds this shared pass.

The [paired-decode study](PAIRED_INT4_DECODE.md) gives the verified AWQ recipe and measured results.
