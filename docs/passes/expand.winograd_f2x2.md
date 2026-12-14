---
name: expand.winograd_f2x2
kind: expand
version: 1
category: expand
targets: [a100@v0, h100@v0]
policies: [fp32-winograd-f2x2/v1]
dtypes: [fp32]
---

### `expand.winograd_f2x2` (v1)

```python
session.expand(
    stage: str,
    *,
    via: Literal["winograd_f2x2"] = "winograd_f2x2",
    mode: Literal["gemm", "direct"] = "gemm",
    names: Sequence[str] | None = None,
    b: int | None = None,
    ic: int | None = None,
    oc: int | None = None,
    h: int | None = None,
    w: int | None = None,
    ph: int = 0,
    pw: int = 0,
    policy: str | None = None,
) -> Session
```

Rewrites a stride-1, 3x3 FP32 2D convolution into Winograd `F(2x2, 3x3)` form, reducing spatial multiplies per 2x2 output tile from 36 to 16 (2.25x). Supports a 4-stage batched-GEMM decomposition (`mode="gemm"`, checked by `program_expand_winograd_gemm_check`) and a Coq-synthesized 1- or 2-stage direct consumer (`mode="direct"`, checked by `winograd_prepare`), both under `fp32-winograd-f2x2/v1`.

**Parameters**
- **`stage`** (`str`) — ID of an unlowered serial 3x3 2D Conv stage with `>= 2` read buffers (`x`, `w`) and `>= 1` write buffer (`y`).
- **`mode`** (`"gemm" | "direct"`, default `"gemm"`) — `"gemm"` decomposes into 4 serial stages (`U`, `V`, `M`, `Y`); `"direct"` delegates synthesis to Coq `winograd_prepare` (1 stage for transposed weight layout, or 2 stages `[pack, winograd]` for forward `[OC, IC, 3, 3]` layout).
- **`b`, `ic`, `oc`, `h`, `w`** (`int | None`) — Required for `mode="gemm"` (`b, ic, oc > 0`, `h, w >= 2`). Output dims `oh = h + 2*ph - 2`, `ow = w + 2*pw - 2`; tile grid `th = ceil(oh / 2)`, `tw = ceil(ow / 2)`, `tiles = b * th * tw > 0`.
- **`ph`, `pw`** (`int`, default `0`) — Zero-padding for `mode="gemm"`; must satisfy `0 <= ph <= 1` and `0 <= pw <= 1`.
- **`names`** (`Sequence[str] | None`, default `None`) — Optional stage names: 4 for `mode="gemm"` (default `["{stage}_wg_u", "{stage}_wg_v", "{stage}_wg_m", "{stage}_wg_y"]`), 1 for `mode="direct"` transposed (`["{stage}_winograd"]`), or 2 for `mode="direct"` forward (`["{stage}_pack", "{stage}_winograd"]`).
- **`policy`** (`str | None`, default `None`) — Defaults to `"fp32-winograd-f2x2/v1"`.

**Returns**
- `Session` replacing `stage` under `fp32-winograd-f2x2/v1`:
  - `mode="gemm"`: appends 3 internal `f32` buffers (`U`: `16*oc*ic`, `V`: `16*ic*tiles`, `M`: `16*oc*tiles`) and 4 serial stages.
  - `mode="direct"`: appends 0 buffers (transposed) or 1 internal `f32` packed-weight buffer of extent `16*ic*oc` (forward), plus 1 or 2 serial stages.

**Input -> Output IR**
```mlir
// Input (1 serial 3x3 Conv2D stage)
func.call @conv3x3(%X, %W, %Y) {kcert.stage = "conv3x3"}

// Output (mode="gemm": 4 serial stages + internal %u, %v, %m)
func.call @conv3x3_wg_u(%W, %u)     {kcert.stage = "conv3x3_wg_u"} // U = G g G^T
func.call @conv3x3_wg_v(%X, %v)     {kcert.stage = "conv3x3_wg_v"} // V = B^T d B
func.call @conv3x3_wg_m(%u, %v, %m) {kcert.stage = "conv3x3_wg_m"} // 16 batched [OC, IC] x [IC, tiles] GEMMs
func.call @conv3x3_wg_y(%m, %Y)     {kcert.stage = "conv3x3_wg_y"} // Y = A^T M A
```

**Notes**
- `mode="direct"` requires `finite-magnitude` premises with `magnitude_below_power <= 20` on both input and weight buffers, unit stride/dilation, 1 group, `ic <= 2^20`, and even output dimensions.
- `mode="gemm"` exposes 16 independent `[OC, IC] x [IC, tiles]` GEMMs in `wg_m` (lowerable by GEMM/MMA passes) at the cost of `4 * 16 * (oc*ic + ic*tiles + oc*tiles)` bytes of internal scratch; `winograd_tile_cover` proves exact tile coverage including odd `oh`/`ow`.

**Raises**
- `Rejected(code="unknown_stage" | "already_lowered" | "policy_not_allowed")` — Invalid stage state or disallowed policy.
- `Rejected(code="invalid_params")` — Unknown `mode`, missing `(b, ic, oc, h, w)` in `mode="gemm"`, or wrong `len(names)`.
- `Rejected(code="template_refused")` — `h < 2`, `w < 2`, `ph > 1`, `pw > 1`, or Coq `winograd_prepare` / `program_expand_winograd_gemm_check` refusal.
