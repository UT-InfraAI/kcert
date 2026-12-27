# KCert API stability (`kcert.session/v1`)

This document states which parts of the `kcert` Python package are stable.
It also gives the version rules and the deprecation policy.
The API reference is in [`reference/pipeline-session.md`](reference/pipeline-session.md).
The tests in [`test/local/test_api_stability.py`](../test/local/test_api_stability.py) pin the stable Python surface and the schema versions.

## 1. Versions

| Item | Where | Current value |
| --- | --- | --- |
| Package version | `kcert.__version__` | `0.1.0` (`1.0.0` will be the first major stable release) |
| Session API name | `kcert.SESSION_API` | `kcert.session/v1` |
| Recipe schema | `recipe["schema"]`, `recipe["schema_version"]` | `kcert.recipe/v1`, `1` |
| Build receipt schema | `manifest.json` `schema`, `schema_version`; `BuildReceipt.schema_version` | `kcert.build-receipt/v1`, `1` |
| Session summary schema | `Session.summary()["schema"]` | `kcert.session-summary/v1` |
| Program contract schema | contract `schema` | `kcert.program-contract/v1` (legacy `kcert.source-contract/v1` and `v2` are accepted) |
| Program MLIR schema | module attribute `kcert.schema` | `kcert.program/v1` |
| Pass versions | `Session.registry()["passes"][i]["version"]` | `1` for every registered pass |

### 1.1 Package semantic versions

The package uses [semantic versioning](https://semver.org) with [PEP 440](https://peps.python.org/pep-0440/) spelling.

- **Major** (`2.0.0`): a breaking change to the stable surface in section 2. Major `1` is `kcert.session/v1`. A new major version also changes `SESSION_API`.
- **Minor** (`1.1.0`): additive changes. Examples are a new pass, a new keyword argument with a default, a new receipt field, or a new error code. A minor release can deprecate a stable item (section 4).
- **Patch** (`1.0.1`): fixes that do not change the stable surface.
- Pre-release tags (`.devN`, `rcN`) give no stability promise.

A new extracted checker (`source_core`) with a different SHA-256 is not an API change.
But recipes record `compiler_sha256` and `pins_sha256`, and `Session.replay` refuses a different checker or pin set (`replay_mismatch`).

### 1.2 JSON schema versions

Each versioned JSON document has a `schema` string and an integer `schema_version`.

- `schema_version` is the major version of the schema. It agrees with the `/vN` suffix of `schema`.
- Additive fields do not change `schema_version`. Readers must ignore unknown fields.
- A field removal, a rename, or a change of meaning increments `schema_version` and the `/vN` suffix.
- A document without `schema_version` defaults to version `1` and loads and replays without change.
- A reader refuses a `schema_version` that it does not read. Recipes fail with `invalid_recipe`. Receipts fail with `invalid_manifest`.

### 1.3 Pass versions

Every pass, family, and policy name has its own version.

- A pass name with a `version` (from `Session.registry()`) has fixed accepted parameters and a fixed recorded recipe step.
- A change to the meaning of a pass gives a new version. The old version stays available for at least one minor release, so that old recipes replay.
- A policy name has a `/vN` suffix (for example `tf32-rne/v1`). A change to the numerical budget of a policy gives a new suffix. A policy name does not change meaning.

## 2. Stable surface

### 2.1 Top-level names

The names in `kcert.__all__` are stable:

| Name | Kind |
| --- | --- |
| `Session` | Class: the immutable compilation session |
| `BuildReceipt` | Frozen dataclass returned by `Session.build()` |
| `Rejected` | Exception (`ValueError` subclass): the verified core refused the request |
| `InternalError` | Exception (`RuntimeError` subclass): the checker failed internally |
| `LaunchShape` | Frozen dataclass: `grid`, `block`, `dynamic_smem` |
| `StageInfo` | Frozen dataclass: `id`, `symbol`, `state`, `policy`, `reads`, `writes`, `dead`, `launch`, `stage_identity` |
| `SUBGRAPH_REGISTRY` | Mapping from family name to `SubgraphSpec` (do not change it) |
| `SubgraphSpec` | Frozen dataclass: `family`, `variants`, `stage_arity`, `default_policy`, `allowed_params`, `infer_defaults`, `retired_variants` |
| `SubgraphMatch` | Frozen dataclass: `stages`, `family`, `variant`, `inferred_params` |
| `discover_subgraphs` | Function: `discover_subgraphs(session) -> list[SubgraphMatch]` (untrusted placement hints) |
| `ExtendedAdmissionResult` | Frozen dataclass returned by `admit_extended_mlir()` |
| `admit_extended_mlir` | Function: `admit_extended_mlir(mlir_src, *, target="a100@v0", ...) -> ExtendedAdmissionResult` (ExtendedSourceIR admission and proved GPU MLIR emission) |
| `TILE_SUBGRAPH_FAMILY` | Constant string (`"tile.compile"`) naming the unified Trainium/TPU tile lowering family |
| `TileSchedule` | Frozen 12-field dataclass specifying scratchpad tiling, buffering, banking, engine split/offload, and target-gated hardware extensions |
| `VALID_TILE_POLICIES` | Constant tuple `("exact", "bounded")` of accepted `tile.compile` numerical policies |
| `lower_tile` | Function: `lower_tile(session, stages, *, schedule=None, policy="bounded", symbol=None) -> Session` (generic Trainium/TPU lowering via `tile.compile`) |
| `validate_tile_policy` | Function: `validate_tile_policy(policy) -> str` (validates a `tile.compile` policy against `VALID_TILE_POLICIES`) |
| `ProvedEmission` | Frozen dataclass returned by `emit_proved()` |
| `emit_proved` | Function: `emit_proved(emitter, *, target="a100@v0", ...) -> ProvedEmission` (invokes a proved Rocq emitter) |
| `emitters` | Submodule providing typed wrappers over `emit_proved()` |
| `TrainingKernelEmission` | Frozen dataclass returned by training backward and optimizer emitters |
| `emit_training_backward` | Function: `emit_training_backward(kind, *, m, n=1, d=1, ...) -> TrainingKernelEmission` (proved training backward / optimizer emitter dispatch) |
| `emit_rmsnorm_backward` | Function: emits a proved `rmsnorm_bwd` kernel (`TrainingKernelEmission`) |
| `emit_layernorm_backward` | Function: emits a proved `layernorm_bwd` kernel (`TrainingKernelEmission`) |
| `emit_cross_entropy_backward` | Function: emits a proved `cross_entropy_bwd` kernel (`TrainingKernelEmission`) |
| `emit_flash_attn_backward` | Function: emits a proved `flash_attn_bwd` kernel (`TrainingKernelEmission`) |
| `emit_fused_adamw` | Function: emits a proved `fused_adamw` kernel (`TrainingKernelEmission`) |
| `training` | Submodule providing verified LLM training backward and fused AdamW emitters |

The module attributes `kcert.__version__` and `kcert.SESSION_API` are also stable.

Stable fields of the exceptions:

- `Rejected(reason, *, code=None, diagnostic=None)`: the attributes `reason`, `code`, and `diagnostic` are stable. The `code` strings in section 2.8 are stable. The message text and the other keys of `diagnostic` are not stable.
- `InternalError(message, *, exception=None)`: the attribute `exception` is stable. Its text is not stable.

`BuildReceipt` fields: `out_dir`, `problem_identity`, `candidate_identity`, `stages`, `cache_hits`, `cache_misses`, `manifest_path`, and `schema_version`.

### 2.2 `Session`

Constructor:

```python
Session(mlir, contract, *, witness=None, target="h100@v0", device="cuda:0",
        allowed_policies=("exact",), executable=DEFAULT_CORE, pins=DEFAULT_PINS,
        request_timeout=60.0, cache_capacity=None)
```

The default of `executable` comes from the environment variable `KCERT_SOURCE_CORE`, then the repository build output.
Parameters with a leading underscore (`_worker`) are internal.
`emit_one`, `emit`, `mlir` and `build` unconditionally raise `Rejected(code="unverified_emission")` for any kernel text outside `VERIFIED_ASSURANCE`.

Class method:

- `Session.replay(mlir, contract, recipe, *, witness=None, device="cuda:0", executable=DEFAULT_CORE, pins=DEFAULT_PINS, request_timeout=60.0) -> Session`

Transforms. Each returns a new `Session` and leaves the parent unchanged:

- `reorder(first, second)`
- `drop_param(buffer, *, names=None, candidates_ast=None, precomputed_digests=None)`
- `prune_dead(stages=None)`
- `fuse(stages, *, via="same_index", name=None, mode=None, candidate=None, **params)`
- `expand(stage, *, via, names=None, policy=None, through=None, **params)` (`through`: the downstream stage a two-stage expansion such as `collapse_conv_transpose_mean` replaces too)
- `lower(target, pass_or_family, *, at=None, names=None, policy=None, **params)`
- `lower_subgraph(family_or_stages, family=None, *, stages=None, names=None, policy=None, **params)`

Read-only views:

- Properties: `target`, `problem_identity`, `candidate_identity`, `compiler_sha256`, `pins_sha256`, `generation`, `normalization_receipt`
- `mlir(stage=None) -> str`, `stages() -> tuple[StageInfo, ...]`, `labels(stage) -> dict[str, list[int]]`
- `summary() -> dict` (`kcert.session-summary/v1`), `registry() -> dict`, `recipe() -> dict` (`kcert.recipe/v1`)
- `stage_description(stage) -> dict`

Validation and execution:

- `validate_caller(caller) -> bool`
- `output_budgets(stage, caller) -> dict`
- `execute(caller, *, original=False) -> dict`

Emission and build:

- `emit_proved(emitter, **params) -> ProvedEmission`
- `emit_one(stage, *, argument_metadata="contract-facts", min_blocks_per_sm=None) -> bytes`
- `emit(*, argument_metadata="contract-facts", min_blocks_per_sm=None) -> dict[str, bytes]`
- `stage0_assurance(stage, *, argument_metadata="contract-facts", min_blocks_per_sm=None) -> str | None`
- `emission_assurance(stage, *, argument_metadata="contract-facts", min_blocks_per_sm=None) -> dict[str, str]` (`label`, and `theorem` for a proved kernel, with `supporting` lemmas for `loop.persistent_rnn`; the [labels](TRUST_BOUNDARY.md#emission-assurance-labels))
- `build(out_dir, *, cache_dir=None, allow_serial=False, argument_metadata="contract-facts", min_blocks_per_sm=None, inspection_context=nullcontext) -> BuildReceipt`

The `argument_metadata` values `"contract-facts"`, `"contract-bounds"`, `"contract-noalias"`, and `"none"` are stable.
The `inspection_context` hook is experimental (section 3).

The method names are stable. The parameter names, kinds, and defaults are stable.
The content of `stage_description()` and the `registry()` keys other than those in section 2.3 are not stable.

### 2.3 Rewrites, families, and passes

`Session.registry()` gives the names that the verified core accepts.
The names below are stable at `kcert.session/v1`.

| Registry key | Stable names |
| --- | --- |
| `graph_rewrites` | `reorder`, `prune_dead`, `fuse`, `expand` |
| `fusion_families` (`fuse(via=...)`) | `same_index`, `horizontal` |
| `expand_families` (`expand(via=...)`) | `split_k`, `nhwc_layout`, `bn_split_stats`, `winograd_f2x2`, `space_to_depth` |
| `subgraph_lowerings` (`lower(stages, family)` / `lower_subgraph(...)`) | `cta.stable_row`, `cta.norm`, `contraction.strided_leaf`, `contraction.tf32_mma_bmm`, `attention.online_softmax`, `attention.fused_online_sdpa`, `reduction.cta_row_reduce`, `tile.compile` |
| `profiles` (`Session(target=...)`) | `a100@v0`, `h100@v0` (plus Trainium/TPU tile profiles `trn1@v0`, `trn2@v0`, `tpu_v5e@v0`, `tpu_v6e@v0` for `tile.compile`) |

The `expand` strategy `round_tf32_rna` works but is not in `registry()["expand_families"]`; it is experimental.

Stable 1→1 passes (`lower(stage, pass_name, ...)`), all at version `1`:

| Group | Passes |
| --- | --- |
| Loop mapping | `loop.parallelize`, `loop.vectorize`, `loop.map_rectangular`, `loop.map_output_folds`, `loop.map_output_folds_tiled`, `loop.map_output_folds_lanes`, `loop.output-group`, `loop.unroll_hint`, `loop.tile_serial`, `loop.register_product` |
| Warp and subgroup | `loop.reduce_i32_subgroup`, `loop.warp_fold_tree`, `loop.warp_row_softmax`, `loop.warp_row_layernorm` |
| Memory | `memory.fp16.pack`, `memory.store.sink`, `memory.load.hoist`, `memory.fp16.vector_load`, `memory.constant_lookup`, `memory.readonly_cache` |
| Sequence and index | `sequence.readonly.swap`, `sequence.schedule`, `index.zero.replace`, `index.lanes.rematerialize`, `index.narrow_readonly`, `source.transform_sequence` |
| Integer | `integer.add.swap`, `integer.multiply.swap`, `integer.pack_int4_decode`, `integer.pack_int4_fp32`, `integer.ternary_dot16`, `integer.packed_dot4` |
| Floating point | `floating.ordered_max`, `floating.pack_half2`, `floating.ordered_shared_tree`, `floating.half-dot.fma` |
| Contraction (FP32) | `contraction.ordered_fp32_tiles`, `contraction.ordered_fp32_tiles_balanced`, `contraction.ordered_fp32_tiles_epilogue`, `contraction.ordered_fp32_conv`, `contraction.ordered_fp32_conv_epilogue`, `contraction.ordered_fp32_conv_tail`, `conv.depthwise_nhwc` |
| Contraction (TF32) | `contraction.tf32_mma`, `contraction.tf32_mma_gemm`, `contraction.tf32_mma_gemm_epilogue`, `contraction.split_tf32_mma`, `contraction.split_tf32_conv`, `contraction.tf32_phase_staged`, `contraction.tf32_phase_epilogue`, `contraction.tf32_row_packed`, `contraction.tf32_row_conv_epilogue`, `contraction.tf32_row_conv_interleave`, `contraction.tf32_window_narrow`, `contraction.tf32_window_prerounded`, `contraction.tf32_window_prerounded_periodic`, `contraction.tf32_wgmma` |

The registry also reports the checked BF16 and FP8 native passes with their `policy` key.
These passes are stable under the policies `bf16-dot-native/v1` and `fp8-block-gemm-native/v1`.

Some passes are available only in some programs, so `registry()` does not list them.
Examples are `loop.persistent_rnn`, `loop.stage_row_scans`, and `loop.tile_ordered`.
These passes are experimental until the registry lists them.

Each subgraph family has stable variants. `SUBGRAPH_REGISTRY[family].variants` gives the list:

| Family | Variants | Default policy |
| --- | --- | --- |
| `cta.stable_row` | `tail`, `pipeline`, `ordered_tree`, `serial_residual`, `pooled_max` | `exact` |
| `cta.norm` | `groupnorm512`, `instance_norm`, `nhwc_bn_stats`, `krsc_pack`, `stem_im2col` (`groupnorm_rna`, `groupnorm_vector`, `groupnorm_packed32`, `groupnorm16`, and `column_batchnorm` were retired and return `retired_variant`) | `exact` |
| `contraction.strided_leaf` | `fused_leaf`, `wide_pointwise`, `wide_tma_rne`, `direct_rne`, `direct_rne_epilogue`, `weight_stream_rne`, `compact_volume`, `conv_nhwc_splitk` | `tf32-rne/v1` |
| `contraction.tf32_mma_bmm` | `guarded`, `premised` | `a100-tf32-mma/v1` |
| `attention.online_softmax` | `row` (`attention` returns `unsupported_variant`) | `fp32-online-softmax/v1` |
| `attention.fused_online_sdpa` | `strict`, `tf32_qk`, `tf32_mma`, `strict_warp`, `tf32_mma_pruned` | `fp32-fused-online-sdpa/v1` |
| `reduction.cta_row_reduce` | `single`, `fused` | `fp32-reassociated-stats/v1` |
| `tile.compile` | `default` | `bounded` |

The variant can change the policy. `SubgraphSpec.allowed_params` gives the stable keyword parameters of each family.

### 2.4 Pass keyword parameters

`lower()` maps keyword parameters to the checker's typed `(integers, strings)` request.
These keyword parameters are stable:

| Pass | Keywords |
| --- | --- |
| `loop.parallelize` | `grid`, `block` (both required) |
| `loop.vectorize` | `width` (required) |
| `loop.unroll_hint` | `count` (required) |
| `loop.tile_serial`, `loop.tile_ordered` | `tile` or `size` (one is required) |
| `loop.map_output_folds*` | `groups`, `block`, `tiles` |
| `contraction.tf32_wgmma` | `grid`, `k_unroll`, `variant` |
| other `contraction.*` | `tile`, `grid`, `block`, `variant` |
| every pass | `version` (default `1`) |

The generic form `integers=[...]`, `strings=[...]` is stable as a recipe record (`step["params"]`).
Its positional meaning for each pass is not stable as a call form (section 5).

### 2.5 Policy names

Pass a policy name in `Session(allowed_policies=...)` or in `policy=`.
These policy names are stable:

| Policy | Meaning |
| --- | --- |
| `exact` | Bitwise equal to the source program |
| `bounded` | Bounded numerical policy for `tile.compile` (Trainium NKI and TPU Mosaic; hardware premises recorded in receipt) |
| `a100-tf32-mma/v1` | A100 TF32 MMA contraction budget |
| `tf32-rne/v1` | TF32 round-to-nearest-even operand budget |
| `tf32-rna/v1` | TF32 round-to-nearest-away operand budget (chains with a later lowering) |
| `fp16-rounded-dot/v1` | FP16 dot product with rounded accumulation |
| `fp32-exp-approx/v1`, `fp32-log-approx/v1` | FP32 approximate exponential and logarithm |
| `fp32-split-k/v1` | Reassociated split-K reduction |
| `fp32-reassociated-conv/v1` | Reassociated convolution (`nhwc_layout`, `space_to_depth`) |
| `fp32-collapse-tf32-conv/v1` | Depth collapse of `ConvTranspose3d -> mean` with a TF32-operand 2-D conv (`collapse_conv_transpose_mean`, `form="tf32"`; chains with a later lowering) |
| `fp32-reassociated-stats/v1` | Reassociated row and batch-norm statistics |
| `fp32-winograd-f2x2/v1` | Winograd F(2x2, 3x3) convolution |
| `fp32-online-softmax/v1` | Online softmax |
| `fp32-fused-online-sdpa/v1`, `fp32-norm-fused-online-sdpa/v1` | Fused online attention (FP32) |
| `tf32-mma-fused-online-sdpa/v1`, `tf32-mma-norm-fused-online-sdpa/v1`, `tf32-rna-fused-online-sdpa/v1`, `tf32-rna-fused-online-sdpa-wide/v1` | Fused online attention (TF32) |
| `bf16-dot-native/v1`, `fp8-block-gemm-native/v1` | Checked BF16 and FP8 native kernels (single-stage sessions only) |

The summary relations `bitwise/v1`, `bitwise-outside-internal/v1`, and `mixed-budget/v1` are stable.

### 2.6 Recipe schema (`kcert.recipe/v1`, `schema_version` 1)

| Field | Type | Notes |
| --- | --- | --- |
| `schema` | string | `"kcert.recipe/v1"` |
| `schema_version` | integer | `1`; optional in older v1 recipes (defaults to `1`) |
| `problem_identity` | string | Checked on replay |
| `compiler_sha256` | string | Checked on replay |
| `pins_sha256` | string | Checked on replay |
| `target` | string | Target profile |
| `allowed_policies` | list of strings | |
| `blobs` | object | SHA-256 to normalized candidate AST; each digest is checked on replay |
| `steps` | list | One record for each transform, in order |

Each step has `op` in `reorder`, `prune_dead`, `fuse`, `expand`, or `lower`.
The step fields that `Session.replay` reads are stable:

- `reorder`: `first`, `second`
- `prune_dead`: `stages`
- `fuse`: `stages`, `via`, `name`, `mode` or `modes`, `candidate_blob`, `fused_args`
- `expand`: `stage`, `via`, `policy`, `params`, `new_buffers`, `names`, `candidate_blobs`, `candidate_args`, `candidate_reads`, `candidate_writes`
- `lower` (1→1 pass): `stages` (one stage), `pass`, `version`, `sites`, `params` (`integers`, `strings`), `policy`
- `lower` (subgraph): `stages`, `family`, `names`, `policy`, `version`, `params`

### 2.7 Build receipt schema (`kcert.build-receipt/v1`, `schema_version` 1)

`Session.build()` writes `manifest.json`. `kcert.launch.load_build_manifest()` reads it.

| Field | Type | Notes |
| --- | --- | --- |
| `schema` | string | `"kcert.build-receipt/v1"` |
| `schema_version` | integer | `1`; optional in older v1 receipts (defaults to `1`) |
| `problem_identity`, `candidate_identity` | string | |
| `compiler_sha256`, `pins_sha256` | string | |
| `target` | string | |
| `argument_metadata` | string | |
| `public_params`, `buffers` | list | Program parameters and buffers |
| `contract` | object | Caller contract: `buffers`, `scalars`, `separations`, `values`; a native subgraph stage raises the `alignment` of the public buffers it binds to its `required_alignment` (16); optional in older v1 receipts |
| `stages` | list | One record for each stage |

Stable stage record fields: `id`, `symbol`, `state`, `policy`, `stage_identity`, `artifact`, `cached`, `kind`, `args`, `argument_abi`, and `launch` (`grid`, `block`, `dynamic_smem`, optional `cooperative`).
Every stage record has `emission_assurance` (the `Session.emission_assurance` object; optional in older v1 receipts).
The optional fields `stage0_assurance` (`"ots-proved"`, `"ots-proved+occupancy-hint"`, or `"generic-serial"`, on `contraction.ordered_fp32_tiles` stages; no field means no claim), `numerical_steps`, `relation`, `native_value_precondition`, `bindings`, `tensor_maps`, `tensor_map_passing`, and `subgraph_binding` are experimental.
New receipt sections (for example, the toolchain record) are additive in version 1.

### 2.8 Error codes

`Rejected.code` values are stable. A new code can come in a minor release.
A code is not removed or given a new meaning inside a major version.

| Area | Codes |
| --- | --- |
| Intake | `parse_error`, `unsupported_type`, `invalid_pipeline_op`, `invalid_contract`, `duplicate_stage`, `duplicate_label`, `program_invalid`, `witness_rejected`, `contract_derivation_failed` |
| Request shape | `invalid_params`, `invalid_mode`, `invalid_fuse_arity`, `invalid_metadata`, `invalid_native_policy_scope`, `malformed_request`, `request_too_large` |
| Names | `unknown_stage`, `unknown_target`, `unknown_target_profile`, `unknown_rewrite`, `unknown_fusion_family`, `unknown_expand_family`, `unknown_subgraph_family`, `unsupported_variant`, `ambiguous_target` |
| Checker refusal | `template_refused`, `already_lowered`, `non_adjacent`, `live_intermediate`, `aliasing_conflict`, `policy_not_allowed`, `stage_admission_rejected`, `schedule_replay_rejected`, `numerical_budget_unavailable`, `emission_rejected`, `index_overflow`, `invalid_buffer` |
| Callers and execution | `caller_rejected`, `native_execution_requires_gpu` |
| Recipes and replay | `invalid_recipe`, `missing_blob`, `blob_digest_mismatch`, `replay_mismatch` |
| Build and launch | `unlowered_stages`, `unverified_emission`, `invalid_manifest`, `toolchain_mismatch`, `caller_contract_violation`, `value_premise_violation`, `value_premise_unchecked` |

## 3. Experimental and internal

These items can change in a minor release without a deprecation period:

- Modules and names that `kcert.__all__` does not export. Examples are `kcert.session`, `kcert.recipe`, `kcert.build`, `kcert.worker`, `kcert.synthesize`, and `kcert.program`.
- All names with a leading underscore, for example `Session(_worker=...)` and `kcert.session._map_pass_params`.
- `kcert.launch` (`load_build_manifest`, `prepare_launch_plan`, `check_caller_contract`, `check_value_premises`, `CompiledPipeline` with `check_values=False` on `prepare()` and `launch()`). These functions read stable receipts, but their Python signatures remain experimental.
- `build(inspection_context=...)`.
- The `expand` strategy `round_tf32_rna` and passes that `registry()` does not list (section 2.3).
- `contraction.tf32_wgmma` string variants that select a guard mode (`"conv-gw"`, `"conv-premised"`, `"conv-pingpong"`), planned to be replaced by a typed `guards=` option.
- `value_premises` in `pipeline_contract.json` that select guard-free kernels, planned to be replaced by a typed `guards=` option.
- The content of `stage_description()`, `output_budgets()`, and `Rejected.diagnostic` beyond `code`.
- The worker JSON protocol of `source_core --worker`.
- Placement hints from `discover_subgraphs()`. The function is stable, but the hints that it returns can change.
- Benchmark exporters in `bench/export/` and `runtime/export/`. They are not part of the `kcert` package.

## 4. Deprecation policy

1. Deprecate a stable item in a minor release `1.N`. Document the replacement in this file and in the release notes.
2. In `1.N`, use of the old item gives a `DeprecationWarning` that names the replacement. The old item continues to operate without change.
3. Remove the item in the next minor release `1.(N+1)` at the earliest. A removal in a minor release applies only to deprecated items.
4. A recipe that uses a deprecated pass or option continues to replay in `1.N`. In `1.(N+1)`, KCert can refuse it with `invalid_recipe` or `invalid_params`.
5. Schema fields are not removed inside a `schema_version` (section 1.2).
6. Experimental items (section 3) can change without a warning. Record the change in the release notes.

## 5. Ad-hoc flags to replace with typed options

These string flags and per-name parameter tables operate today. They are stable as recorded recipe data, so that old recipes replay.
A later minor release replaces them with typed options under the deprecation policy above. This file does not change them.

| Current form | Where | Problem | Proposed typed option |
| --- | --- | --- | --- |
| `strings=["conv-gw"]`, `["conv-premised"]`, `["conv-pingpong"]` on `contraction.tf32_wgmma` | `extract/public/public_source.ml`; benchmark recipes | A string selects the guard mode and the thread count | `guards="checked" \| "unchecked"` on `Session` / `build()`; a separate `schedule="pingpong"` option |
| `value_premises` in `pipeline_contract.json` | A100 TF32 GEMM, conv, phase-conv lowerings | A contract field silently selects guard-free kernels | `guards=`; derive the premises and record them in the receipt |
| `strings=["wide"]`, `["conv"]`, `["tma"]`, `["presplit-inkernel"]` on `contraction.tf32_wgmma` | Benchmark recipes | Kernel shape in an untyped string list | `variant=` with a closed enumeration from `registry()` |
| `strings=["small-64x64w2"]`, `["tail-128x128"]`, `["tile-setup"]` on `contraction.tf32_mma_gemm` | Benchmark recipes | Tile shape encoded in a string | `tile=(m, n)`, `warps=`, `tail=` keywords |
| `strings=["static_launch"]` on `loop.map_output_folds_tiled` | Benchmark recipes | A launch mode as a string | `launch="static"` keyword |
| `strings=["single"]`, `["tree"]` on `loop.warp_row_softmax` | Benchmark recipes | Reduction shape as a string | `reduction="single" \| "tree"` keyword |
| `integers=[...]` for `contraction.ordered_fp32_*`, `contraction.tf32_mma*`, `contraction.tf32_window_*`, `contraction.split_tf32_mma`, `index.narrow_readonly`, `loop.warp_fold_tree`, `loop.warp_row_layernorm`, `loop.persistent_rnn`, `loop.stage_row_scans` | Recipes and `lower(..., integers=...)` | Positional integers with a meaning for each pass | Named keywords for each pass, from a parameter schema in `registry()` |
| `_map_pass_params` name table (`grid`/`block`, `width`, `count`, `tile`/`size`, `groups`/`block`/`tiles`, `tile`/`grid`/`block`/`variant` for `contraction.*`) | `kcert/session.py` | A Python table with name prefixes; the checker does not publish it | A parameter schema for each pass in `registry()` that the Python frontend reads |
| `loop.map_output_folds*` keywords | `kcert/session.py` | Optional keywords become positional integers in a fixed order; an absent keyword moves the next one | Named fields in the request |
| `fuse(mode="drop" \| "keep" \| "inplace")` | `kcert/session.py` | Untyped string | An enumeration |
| `argument_metadata="contract-facts" \| "contract-bounds" \| "contract-noalias" \| "none"` | `emit_one`, `emit`, `build` | Untyped string | An enumeration |
| `expand(..., moments=, chunking=)`, `expand(via="winograd_f2x2", mode=)`, `attention.online_softmax` `kind=`/`mode=` | `kcert/synthesize/expand.py`, `kcert/subgraphs.py` | Untyped strings | Enumerations |
