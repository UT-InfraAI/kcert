# Pipeline Session API (`kcert.Session`)

`kcert.Session` is KCert's immutable multi-stage compilation frontend for L1, L2, and L3 GPU programs. A single `kcert.program/v1` MLIR module and `kcert.program-contract/v1` contract drive source-to-source graph rewrites, certified 1→1 and K→M GPU lowerings, deterministic recipe replay, and incremental native builds. For the legacy single-kernel client, see [Python API and CLI](api.md) and [Pass pipelines](../guides/pipelines.md).

The stable `kcert.session/v1` surface, schema versions, and deprecation policy are in `docs/API_STABILITY.md`.

## 1. Architecture

| Layer | Location | Role |
| --- | --- | --- |
| Python frontend | `kcert/` | Immutable `Session`, MLIR parser/pretty-printer, contract normalization, untrusted AST synthesizers (`fuse`/`expand`), `SubgraphRegistry`, incremental builder, CPU launch planner & optional CUDA wrapper. Zero dependencies on CUDA, PyTorch, or `bench/`. |
| Persistent OCaml worker | `extract/public/` → `outputs/public-native/source_core --worker` | Stateless newline-delimited JSON protocol over stdin/stdout, process-shared `WorkerClient` with LRU caching (`KCERT_WORKER_CACHE_CAPACITY`) and transparent crash respawn. |
| Additive Coq core | `spec/ir/PipelineProgram.v`, `framework/ProgramSession.v`, `framework/ProgramSubgraph.v`, `core/ProgramCheck.v`, `core/ProgramExpandCheck.v`, `core/SubgraphRegistry.v`, `numerics/registry/OnlineSoftmaxRegisteredPass.v` | Sole acceptor for admission, graph rewrites, 1→K expansions, K→M subgraph lowerings, and emission. Existing single-kernel `Compiler` and `SourcePipeline` theorems remain unchanged. |
| External exporters & search | `runtime/export/program_builder.py`, `bench/export/`, `runtime/search/reduction_placement.py` | Generic MLIR program builder, untrusted L1/L2/L3/quantization benchmark exporters, and external placement search helpers kept strictly outside `kcert/`. |

## 2. Pipeline MLIR Format (`kcert.program/v1`)

A pipeline module carries `kcert.schema = "kcert.program/v1"` and defines an entry `func.func @pipeline` alongside serial `func.func` stage bodies:

```mlir
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<256xf32>, %out: memref<256xf32>, %rows: index) {
    %tmp = memref.alloc() : memref<256xf32>
    %c0 = arith.constant 0 : index
    %c128 = arith.constant 128 : index
    %count = arith.muli %rows, %c128 : index
    %half = memref.subview %tmp[%c0] [128] [1]
      : memref<256xf32> to memref<128xf32, strided<[1], offset: ?>>
    func.call @scale(%x, %tmp, %count) {kcert.stage = "scale"}
      : (memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @copy(%half, %out) {kcert.stage = "copy"}
      : (memref<128xf32, strided<[1], offset: ?>>, memref<256xf32>) -> ()
    return
  }

  func.func @scale(%x: memref<256xf32>, %y: memref<256xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %two = arith.constant 2.0 : f32
    scf.for %i = %c0 to %n step %c1 {
      %v = memref.load %x[%i] : memref<256xf32>
      %r = arith.mulf %v, %two : f32
      memref.store %r, %y[%i] : memref<256xf32>
    } {kcert.id = "main_loop"}
    return
  }

  func.func @copy(%src: memref<128xf32>, %dst: memref<256xf32>) { ... }
}
```

Key constructs parsed by `kcert/program.py`:

- **`memref.alloc()`**: internal scratch buffers with persistent-scratch semantics (zero-initialized once at setup; unobservable outside `@pipeline`). Dead allocations unreferenced by any remaining stage are elided from hybrid output and launch arenas.
- **`memref.subview`**: unit-stride rank-1 subviews with a constant SSA offset and `strided<[1], offset: ?>` layout.
- **`arith.constant` / `arith.muli`**: constant index arguments (`PConst`) and linear scaled index arguments (`%count = arith.muli %rows, %c128`, represented as `PScaledArg`).
- **`func.call @sym(...) {kcert.stage = "..."}`**: ordered pipeline stages. A single standalone `func.func` or legacy `gpu.func` module is also accepted as a 1-stage shorthand.
- **`{kcert.id = "..."}` labels**: optional symbolic site labels inside serial stage bodies, queryable via `session.labels(stage_id)` and usable as `at="main_loop"` in `session.lower(...)`.
- **Hybrid lowered MLIR (`session.mlir()`)**: once any stage is lowered, emits `module attributes {gpu.container_module, kcert.schema = "kcert.program/v1"}` mixing remaining serial `func.call`s with `gpu.launch_func @device::@kernel` calls and a `gpu.module @device { ... }` block.

## 3. Contracts (`kcert.program-contract/v1`) and Recipes (`kcert.recipe/v1`)

### Program contract

Contracts describe public `@pipeline` parameters (internal `memref.alloc` buffers are managed automatically). Both `kcert.program-contract/v1` and legacy `kcert.source-contract/v1` / `v2` are accepted (see also [Caller contracts](../concepts/contracts.md)):

```python
contract = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 256},
        {"argument": 1, "role": "output", "alignment": 256},
    ],
    "scalars": [
        {"argument": 2, "lower": 0, "upper": 2},
    ],
    "separations": [[0, 1]],
    "values": [],
}
```

- `role` shorthands expand automatically: `"input"` (`readable=True, writable=False`, full-capacity `initialized`), `"output"` (`readable=False, writable=True, initialized=[]`), and `"state"` (`readable=True, writable=True`, full-capacity `initialized`). Explicit `readable`/`writable`/`initialized` fields are also supported.
- If `witness=None` is passed to `Session(...)`, KCert synthesizes a minimal valid witness satisfying bounds, alignments, separations, and value premises (`finite-magnitude`, `no-subnormal`).

### Deterministic recipes and replay

`session.recipe()` returns a self-contained `kcert.recipe/v1` JSON object containing:

- `schema_version` (integer `1`; recipes without it load as version 1), `problem_identity`, `compiler_sha256`, `pins_sha256`, `target`, `allowed_policies`
- `blobs`: content-addressed map `sha256 -> normalized JSON AST` for synthesized `fuse` and `expand` candidates
- `steps`: ordered list of `reorder`, `prune_dead`, `fuse`, `expand`, and `lower` records (recording resolved numeric `sites` for 1→1 passes or `family`/`variant`/`params` for K→M subgraphs)

`Session.replay(mlir, contract, recipe, ...)` verifies `problem_identity`, `compiler_sha256`, `pins_sha256`, and every blob SHA-256 digest before re-checking every step through the sealed core, reproducing the exact `candidate_identity` and emitted MLIR.

## 4. `kcert.Session` API

```python
from kcert import Session, Rejected, InternalError, discover_subgraphs

s0 = Session(
    mlir,
    contract,
    witness=None,
    target="h100@v0",
    device="cuda:0",
    allowed_policies=("exact",),
)
```

Every transform returns a **new immutable `Session`** (`generation + 1`) and leaves the parent session unchanged. Any rejected rewrite raises `Rejected` with a structured `.code` and `.diagnostic` dictionary.

### Layer 1: source-to-source graph rewrites (serial → serial)

- **`s.reorder(first, second) -> Session`**: swaps two stages when the Coq core proves buffer accesses are non-conflicting (respecting both serial and `native_launch` stages).
- **`s.prune_dead(stages=None) -> Session`**: removes dead stages whose writes are never observed by public outputs or downstream live stages.
- **`s.fuse(stages, *, via="same_index", name=None, mode=None, candidate=None, **params) -> Session`**:
  - `via="same_index"`: producer-consumer loop fusion; auto-infers `mode` (`"drop"`, `"keep"`, or `"inplace"`), folds 3+ stage chains left-to-right, and accepts an optional custom 2-stage `candidate=` MLIR/AST.
  - `via="horizontal"`: fuses two independent same-domain stages into a single loop.
- **`s.expand(stage, *, via, names=None, policy=None, **params) -> Session`**: 1→K certified source expansions checked by `ProgramExpandCheck.v` with strictly monotonic internal `alloc_id`s:

| `via` strategy | Output stages | Default policy | Key parameters |
| --- | --- | --- | --- |
| `split_k` | 2 (`partials`, `reduce`) | `fp32-split-k/v1` | `slices`, optional `m`, `n`, `k`, `body`, `transposed`, `b_transposed` |
| `nhwc_layout` | 3 or 4 (NCHW↔NHWC + conv) | `fp32-reassociated-conv/v1` | `b`, `ic`, `oc`, `h`, `w`, `kh`, `kw`, optional `sh`, `sw`, `ph`, `pw`, `dh`, `dw`, `keep_nhwc_output`, `rounded` |
| `bn_split_stats` | 2–5 (channel-split BN stats) | `fp32-reassociated-stats/v1` | `split`, `moments` (`"two_pass"` \| `"shifted"`), `chunking` (`"contiguous"` \| `"strided"`), optional `c`, `d`, `eps`, `fused_update` |
| `winograd_f2x2` | 4 (`mode="gemm"`) or 1–2 (`mode="direct"`) | `fp32-winograd-f2x2/v1` | `mode` (`"gemm"` \| `"direct"`), `b`, `ic`, `oc`, `h`, `w`, `ph`, `pw` |
| `space_to_depth` | 3 (input/weight regroup + stride-1 conv) | `fp32-reassociated-conv/v1` | `b`, `ic`, `oc`, `h`, `w`, `kh`, `kw`, `s=2`, `ph`, `pw` |
| `pack_phase_weights` | 2 replacing 1 (`pack_weights`: the exact block-tap permutation of the weights into a fresh internal buffer; `packed_conv`: the phase-template convolution reading its weights through that layout, for `contraction.tf32_phase_blocktap`) | `exact` (`bitwise-outside/v1`) | none (shape from the source: step 2, dilation 1, output = 2 x input, `IC % 8 == 0`, `OC % 64 == 0`, width a multiple of 16). [Pass and proof](https://github.com/ut-infraai/kcert/blob/main/docs/passes/expand.pack_phase_weights.md) |

### Layer 2: GPU lowering (`s.lower(...)`)

```python
s.lower(target, pass_or_family, *, at=None, names=None, policy=None, **params) -> Session
```

- **1→1 stage passes**: pass a single `stage_id` and a registered pass name (see [Pass catalogue](passes.md)): e.g. `"loop.parallelize"` (`grid=..., block=...`), `"loop.vectorize"` (`width=...`), `"loop.unroll_hint"` (`count=...`), `"loop.tile_serial"` / `"loop.tile_ordered"` (`tile=...`), `"loop.map_output_folds"` (`groups=..., block=..., tiles=...`), and `"contraction.*"`. Target sites using `at="kcert.id_label"` or `at=[site_idx, ...]`.
- **K→M and 1→1 certified native subgraphs (`SUBGRAPH_REGISTRY`)**: pass a contiguous stage slice (or single stage) and one of five families in `kcert/subgraphs.py`:

| Family | Variants | Arity | Default policy |
| --- | --- | --- | --- |
| `cta.stable_row` | `tail`, `pipeline`, `ordered_tree`, `serial_residual`, `pooled_max` | 3–6 | `exact` (`tail`) / `tf32-rne/v1` (others) |
| `cta.norm` | `groupnorm16`, `groupnorm512`, `instance_norm`, `column_batchnorm` (`groupnorm_rna`, `groupnorm_vector`, `groupnorm_packed32`: retired, `retired_variant`) | 1–6 | `exact` (`tf32-rne/v1` with a GEMM) |
| `contraction.strided_leaf` | `fused_leaf`, `wide_pointwise`, `wide_tma_rne`, `direct_rne`, `compact_volume` | 1, 2, 9, 14 | `tf32-rne/v1` / `a100-tf32-mma/v1` |
| `contraction.tf32_mma_bmm` | `guarded`, `premised` | 1 | `a100-tf32-mma/v1` |
| `attention.online_softmax` | `row` (`kind="softmax"\|"logsumexp"\|"log_softmax"`; `mode="attention"` currently returns `unsupported_variant`) | 2 (`logsumexp`) or 3 | `fp32-online-softmax/v1` |
| `reduction.cta_row_reduce` | `single` (1 stage), `fused` (2–8 stages) | 1–8 | `fp32-reassociated-stats/v1` |

External searchers can query untrusted placement hints via `kcert.discover_subgraphs(session)` or the external helpers in `runtime/search/reduction_placement.py`:

```python
from runtime.search.reduction_placement import (
    discover_session_placements,
    apply_session_placement,
)

candidates = discover_session_placements(s0, families=("cta.stable_row",))
s1 = apply_session_placement(s0, candidates[0], names=["softmax_row"], vector_width=4)
```

### Inspection, modeled execution, emission, and build

- **Read-only views**: `s.stages() -> tuple[StageInfo, ...]`, `s.labels(stage) -> dict[str, list[int]]`, `s.mlir(stage=None) -> str`, `s.summary() -> dict` (`kcert.session-summary/v1`), `s.registry() -> dict`, `s.recipe() -> dict`, plus properties `target`, `problem_identity`, `candidate_identity`, `compiler_sha256`, `pins_sha256`, and `generation`.
- **Validation & modeled execution**: `s.validate_caller(caller) -> bool` checks a deployment caller against the contract; `s.execute(caller, *, original=False) -> dict` runs the Coq-extracted reference evaluator on serial stages (`original=True` always evaluates the generation-0 program; `original=False` raises `Rejected(code="native_execution_requires_gpu")` if a `native_launch` stage is present).
- **Emission & incremental build**:
  - `s.emit_one(stage, *, argument_metadata="contract-facts", min_blocks_per_sm=None) -> bytes` and `s.emit(...) -> dict[str, bytes]`.
  - `s.emission_assurance(stage, *, argument_metadata="contract-facts", min_blocks_per_sm=None) -> dict[str, str]` reports the verified printer label for a single stage (`{"label": "proved", "theorem": ...}`, `{"label": "async-sync-proved", "theorem": ...}`, or `{"label": "general"}`, with `"+occupancy-hint"` when `min_blocks_per_sm` or a conv occupancy hint is attached). `s.build()` records the same assurance dict on every stage entry in `manifest.json`.
  - `s.build(out_dir, *, cache_dir=None, allow_serial=False, argument_metadata="contract-facts", min_blocks_per_sm=None, inspection_context=nullcontext) -> BuildReceipt` writes per-stage `.mlir` files and `manifest.json` (`kcert.build-receipt/v1`), reusing content-addressed stage artifacts from `cache_dir` keyed by `stage_identity`. Refuses unlowered serial stages unless `allow_serial=True`.

## 5. Exporters (`bench/export/` & `runtime/export/`) and Launch Wrapper (`kcert/launch.py`)

### Benchmark exporters

`bench/export/` (built on the generic `runtime/export/program_builder.py`) translates KernelBench L1/L2/L3 and quantization definitions into `ExportedProgram` bundles (`.mlir`, `.contract`, `.allowed_policies`, `.stage_hints`, and `.open_session(...)`):

- `export_l1_kernel(...)` / `export_l1_stages(...)`
- `export_l2_chain(chain, *, name="l2_chain", collapse_scaled=True, fold_constants=True, auto_label=True, preserve_internal_buffers=False, preserve_premised_buffers=True)`
- `export_l2_pipeline(spec, *, name="l2_pipeline", public_inputs=None, public_outputs=None, public_state=None, collapse_scaled=True, fold_constants=True, auto_label=True, preserve_premised_buffers=True)`
- `export_l2_gemm_problem(problem_number, *, dims=None, tile=None, **kwargs)`
- `export_l3_model(problem, *, apply_hoist=True, apply_counters=True, apply_rnn_split=False, apply_dead_elim=False, stage_slice=None, auto_label=True, fresh_workspaces=True, allow_partition=False, tf32=False, prefer_wgmma=False)` (returns an `ExportedProgram`, or a list of `ExportedProgram | ExternalOpBoundary` when `allow_partition=True`).
- `export_quant_kernel(...)` / `export_quant_pipeline(...)` / `export_quant_problem(...)`

### CPU launch planner and CUDA pipeline wrapper

`kcert/launch.py` consumes `Session.build()`'s `manifest.json`:

- `load_build_manifest(build_dir_or_manifest) -> dict`: validates `kcert.build-receipt/v1`, launch shapes, ABI tokens, and artifact files.
- `prepare_launch_plan(build_dir_or_manifest, *, buffers=None, scalars=None, internal_base_addrs=None, allow_serial=False) -> LaunchPlan`: runs purely on CPU without CUDA; lays out referenced internal `memref.alloc`s in a 256B-aligned persistent scratch arena, resolves subview byte offsets, evaluates `PScaledArg` scalars, and binds TMA `tensor_maps`.
- `CompiledPipeline.from_build(build_dir_or_manifest, *, cubin_dir=None, optimization_recipe="baseline", pins_path=None, allow_serial=False, compile_cubins=True)`: lazily compiles emitted `.mlir` artifacts to PTX/cubin via the pinned NVVM toolchain (`compile_stage_mlir_to_cubin`), allocates the persistent scratch arena once on `.load()`, and binds or launches stages via `.prepare(buffers, scalars=None, *, cuda_graph=False, check_values=False) -> PreparedLaunch` and `.launch(buffers, scalars=None, *, stream=None, check_values=False)`. `prepare()` enforces the structural caller contract; `check_values=True` also scans value premises.
  - **Buffer duck-type (no PyTorch required)**: values in `buffers` may be PyTorch tensors, raw `int` CUDA device pointers, or any custom device-buffer object exposing `.data_ptr() -> int` and `.nbytes` (or `.numel()` and `.element_size()`), plus an optional `.is_contiguous() -> bool` method. Providing `.nbytes` enables byte-size contract checking in `check_caller_contract()`.

## 6. Building `source_core` and Running the CPU Test Suite

Build the native extracted compiler binary (writes `outputs/public-native/source_core`):

```sh
python3 src/extract/build_public.py --backend native
```

Run the CPU session test suite against the native binary:

```sh
KCERT_SOURCE_CORE=outputs/public-native/source_core \
  python3 -m unittest discover -s test/session -v
```
