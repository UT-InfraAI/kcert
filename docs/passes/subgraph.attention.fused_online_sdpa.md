---
name: attention.fused_online_sdpa
kind: subgraph
version: 1
category: subgraph
targets: [h100@v0]
policies: [fp32-fused-online-sdpa/v1, tf32-rna-fused-online-sdpa/v1, tf32-rna-fused-online-sdpa-wide/v1, tf32-mma-fused-online-sdpa/v1, fp32-norm-fused-online-sdpa/v1, tf32-mma-norm-fused-online-sdpa/v1]
dtypes: [fp32, tf32]
---

### `attention.fused_online_sdpa` (v1)

```python
session.lower(
    stages,
    "attention.fused_online_sdpa",
    *,
    names=None,
    policy=None,
    variant="strict",       # "strict" | "strict_warp" | "tf32_qk" | "tf32_mma" | "tf32_mma_pruned"
    pairs=None,
    length=None,
    dim=None,
    causal=False,
    scale_word=None,
    wide_inputs=False,
    source_tf32=False,
    norm_inputs=False,
)
```

Lowers a 1-, 4-, or 6-stage scaled dot-product attention subgraph (`QK -> [mask/scale/fill] -> softmax -> PV`) into a single Flash-style online-softmax `native_launch` kernel on H100, eliminating the `O(L^2)` score and probability scratch buffers. Preserves the selected signed-output numerical budget against the unfused reference under checked operand-magnitude (and, for MMA variants, no-subnormal) premises.

**Parameters**
- **`stages`** (`Sequence[str]`) — 1 (fused scalar SDPA), 4 (`qk -> stats -> apply -> pv`, non-causal, unscaled), or 6 (`qk -> mask -> scale -> fill -> softmax -> pv`, causal with `length == 512` and `scale_word`) contiguous unlowered stages.
- **`variant`** (`str`) — Execution schedule: `"strict"` (FP32 FMA QK/PV), `"strict_warp"` (warp-striped PV + pruned causal tiles), `"tf32_qk"` (TF32-RNA Q/K), `"tf32_mma"` (warp TF32 MMA for QK + warp-striped FP32 FMA for PV), or `"tf32_mma_pruned"` (TF32 MMA with pruned causal bounds).
- **`pairs`**, **`length`**, **`dim`** (`int`) — Attention head-batch pairs (`> 0`), sequence length (`1 <= length <= 16384`; `512` for 6-stage causal), and head dimension (`1 <= dim <= 128`; multiple of `32` for `tf32_mma`, `strict_warp`, `tf32_mma_pruned`), with `pairs * length * dim < 2^31`. Inferred from constant stage args if omitted.
- **`causal`** (`bool`), **`scale_word`** (`int | None`) — Causal masking flag and raw IEEE-754 `f32` bit pattern of the score scale factor (inferred for 6-stage slices).
- **`wide_inputs`** (`bool`) — For `tf32_qk`, widens Q/K magnitude allowance under `tf32-rna-fused-online-sdpa-wide/v1`.
- **`source_tf32`** (`bool`) — Set when the 6-stage source QK/PV GEMMs already contain TF32 `arith.bitcast` rounding.
- **`norm_inputs`** (`bool`) — For 6-stage `strict`/`strict_warp`/`tf32_mma`/`tf32_mma_pruned`, uses row-norm input bounds (`fp32-norm-fused-online-sdpa/v1` or `tf32-mma-norm-fused-online-sdpa/v1`).

**Returns**
- `Session` with `stages` replaced by one `native_launch` stage (`grid = pairs * ceil(length / 64)`, `block = 64`, policy matching `variant`/`wide_inputs`/`norm_inputs`) and intermediate score/stats/probability scratch buffers dropped.

**Input -> Output IR**
```mlir
// Input (4-stage non-causal or 6-stage causal SDPA with materialized L x L score buffers)
//   qk(%Q, %K, %S, ...) -> [mask -> scale -> fill ->] softmax(%S, %P, ...) -> pv(%P, %V, %O, ...)

// Output (1 native_launch stage; score/stats/prob buffers dropped)
//   fused_online_sdpa(%Q, %K, %V, %O, %active [, %source_mask])  // block=64, dynamic_smem=...
```

**Notes**
- Dynamic shared memory per 64-query CTA is `768 * dim` bytes for `strict`/`tf32_qk`, or `3 * 64 * dim * 4 + 64 * 64 * 4 + 64 * dim * 4 + 64 * 4 = 1024 * dim + 16640` bytes for `tf32_mma`, `strict_warp`, and `tf32_mma_pruned`; must fit the device opt-in shared-memory limit.
- Requires `h100@v0`; MMA variants record device premises `h100_mma_tf32_numerical_conformance` and `h100_mma_tf32_native_responds` and require `no-subnormal` premises on `Q` and `K`.
- Deployment callers are re-verified via the cached Coq checker (16-byte alignment, extent coverage, upstream write-stability of `Q`/`K`/`V`/mask, value premises, and mask word validity for 6-stage causal SDPA).

**Raises**
- `Rejected(code="non_adjacent" | "already_lowered")` — Non-contiguous slice or already-lowered stage.
- `Rejected(code="policy_not_allowed")` — Required SDPA policy is absent from `Session.allowed_policies` or mismatches explicit `policy=`.
- `Rejected(code="live_intermediate")` — A dropped score, stats, or probability buffer is public or read by a retained stage.
- `Rejected(code="template_refused")` — Non-H100 target, mismatched SDPA template/dataflow, shared-memory or `dim` constraint failure, missing value/normal premises, or caller check refusal.
- `Rejected(code="invalid_params" | "unsupported_variant")` — Unknown parameter, invalid stage arity, or unsupported `variant`.
