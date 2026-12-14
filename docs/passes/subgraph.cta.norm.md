---
name: cta.norm
kind: subgraph
version: 1
category: subgraph
targets: [a100@v0, h100@v0]
policies: [exact, tf32-rne/v1]
dtypes: [fp32, tf32]
---

### `cta.norm` (v1)

```python
session.lower(
    stages,
    "cta.norm",
    *,
    names=None,
    policy=None,
    kind=None,           # "groupnorm16" | "groupnorm512" | "instance_norm" | "column_batchnorm"
    grid=132,
    rows=16384,
    columns=4096,
    ordered_fp32=False,
    statistics=False,
    with_gemm=False,
)
```

Lowers a contiguous 1- to 6-stage normalization subgraph (GroupNorm, InstanceNorm, or Column BatchNorm, standalone or paired with a GEMM producer) into verified Hopper `native_launch` kernel(s). Standalone normalization variants preserve exact source-order FP32 words (`exact`), while GEMM-fused variants apply `tf32-rne/v1` under their proved `wgmma` budgets. The retired GroupNorm variants `groupnorm_rna`, `groupnorm_vector`, and `groupnorm_packed32` are refused with `retired_variant`.

**Parameters**
- **`stages`** (`Sequence[str]`) — 1 to 6 contiguous unlowered stage IDs in `@pipeline` order (`groupnorm16`: 2 with `statistics=True`, else 3–4; `groupnorm512`: 6; `instance_norm` / `column_batchnorm`: 5 or 6 with `with_gemm=True`).
- **`kind`** (`str | None`) — Normalization template selector (also accepted via `variant=`); inferred from stage count and flags if omitted. The inference once chose a retired variant for 1 stage, for 2 stages without `statistics`, and for `ordered_fp32`; those slices are now refused with `retired_variant`.
- **`ordered_fp32`** (`bool`) — Selected the retired `groupnorm_packed32`; accepted only to refuse it.
- **`statistics`** (`bool`) — For `groupnorm16`, lowers a 2-stage `[mean, variance]` statistics-only slice instead of the full normalize tail.
- **`with_gemm`** (`bool`) — For `instance_norm` and `column_batchnorm`, binds a leading TF32-RNE `wgmma` GEMM stage alongside the normalization suffix.
- **`grid`** (`int`) — Persistent CTA grid size for the GEMM producer when `with_gemm=True` (default `132`).
- **`rows`**, **`columns`** (`int`) — Matrix dimensions for `column_batchnorm` (inferred from input extent if omitted).
- **`names`** (`Sequence[str] | None`) — Optional stage IDs for emitted `native_launch` stage(s).

**Returns**
- `Session` with the matched slice (or its normalization suffix for `groupnorm16` arity 4, `groupnorm512`, or producer-only for `column_batchnorm` `with_gemm=True`) replaced by 1 or 2 `native_launch` stages.

**Input -> Output IR**
```mlir
// Input (example: 3-stage GroupNorm16 tail or 6-stage GEMM + InstanceNorm)
//   mean -> variance -> normalize    |    gemm -> mean_p -> mean -> var_p -> var -> normalize

// Output (1 or 2 native_launch stages; internal stats scratch dropped)
//   groupnorm16 (exact FP32 CTA kernel, smem=0)
//   [instance_norm_gemm (wgmma TF32-RNE, grid-constant TMA)] + instance_norm (exact FP32)
```

**Notes**
- Requires `h100@v0`; variants that emit a TF32 `wgmma` GEMM (`with_gemm=True`) record `h100_mma_tf32_numerical_conformance`.
- Partial-replacement variants keep the upstream producer intact in `@pipeline` (e.g., `groupnorm512` replaces stages `1..5`) and still verify scratch liveness against it.

**Raises**
- `Rejected(code="non_adjacent")` — `stages` is not a contiguous slice in `@pipeline`.
- `Rejected(code="already_lowered")` — Any stage in `stages` is already a `native_launch`.
- `Rejected(code="policy_not_allowed")` — Required policy (`exact` or `tf32-rne/v1`) is not in `Session.allowed_policies`.
- `Rejected(code="live_intermediate")` — A dropped statistics scratch buffer is public or read by a retained stage.
- `Rejected(code="template_refused")` — Non-H100 target, mismatched normalization AST/bindings, or witness caller-check failure (16-byte alignment or extent).
- `Rejected(code="invalid_params" | "unsupported_variant")` — Unknown parameter, invalid stage arity, or unsupported `kind`.
- `Rejected(code="retired_variant")` — `kind` is `groupnorm_rna`, `groupnorm_vector`, or `groupnorm_packed32` (given or inferred), refused by the core's `sg_retired_norm`.
