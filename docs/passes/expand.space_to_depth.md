---
name: expand.space_to_depth
kind: expand
version: 1
category: expand
targets: [a100@v0, h100@v0]
policies: [fp32-reassociated-conv/v1]
dtypes: [fp32]
---

### `expand.space_to_depth` (v1)

```python
session.expand(
    stage: str,
    *,
    via: Literal["space_to_depth"] = "space_to_depth",
    b: int,
    ic: int,
    oc: int,
    h: int,
    w: int,
    kh: int,
    kw: int,
    s: int = 2,
    ph: int = 0,
    pw: int = 0,
    names: Sequence[str] | None = None,
    policy: str | None = None,
) -> Session
```

Decomposes a strided FP32 2D NCHW convolution (uniform stride `s >= 2`) into 3 serial stages: space-to-depth input regrouping (`s2d_input`), filter phase regrouping (`s2d_weight`), and an unpadded stride-1 NCHW convolution (`conv_s1`) over `ic2 = ic * s * s` channels. Verified by `program_expand_space_to_depth_check` (`space_to_depth_bijection`) under `fp32-reassociated-conv/v1`.

**Parameters**
- **`stage`** (`str`) — ID of an unlowered serial 2D Conv stage with `>= 2` read buffers (`x`, `w`) and `>= 1` write buffer (`y`).
- **`b`, `ic`, `oc`, `h`, `w`, `kh`, `kw`** (`int`) — Positive convolution geometry (`> 0`); original extents must match `b*ic*h*w`, `oc*ic*kh*kw`, and `b*oc*oh*ow`.
- **`s`** (`int`, default `2`) — Uniform spatial stride; must satisfy `s >= 2`.
- **`ph`, `pw`** (`int`, default `0`) — Zero-padding. Regrouped dimensions `h2 = ceil((h + 2*ph) / s)`, `w2 = ceil((w + 2*pw) / s)`, `kh2 = ceil(kh / s)`, `kw2 = ceil(kw / s)` must satisfy `kh2 <= h2`, `kw2 <= w2`, `h2 - kh2 + 1 == oh`, and `w2 - kw2 + 1 == ow` where `oh = (h + 2*ph - kh) // s + 1` (and similarly `ow`).
- **`names`** (`Sequence[str] | None`, default `None`) — Optional 3-element list; defaults to `["{stage}_s2d_input", "{stage}_s2d_weight", "{stage}_conv_s1"]`.
- **`policy`** (`str | None`, default `None`) — Defaults to `"fp32-reassociated-conv/v1"`.

**Returns**
- `Session` appending 2 internal `f32` scratch buffers (`s2d_x` of extent `b * ic2 * h2 * w2`, `s2d_w` of extent `oc * ic2 * kh2 * kw2`) and replacing `stage` with 3 serial stages under `fp32-reassociated-conv/v1`.

**Input -> Output IR**
```mlir
// Input (1 strided Conv2D stage, stride s >= 2)
func.call @conv_s2(%X, %W, %Y) {kcert.stage = "conv_s2"}

// Output (3 serial stages + internal %s2d_x, %s2d_w with ic2 = ic * s * s)
func.call @conv_s2_s2d_input(%X, %s2d_x)           {kcert.stage = "conv_s2_s2d_input"}
func.call @conv_s2_s2d_weight(%W, %s2d_w)          {kcert.stage = "conv_s2_s2d_weight"}
func.call @conv_s2_conv_s1(%s2d_x, %s2d_w, %Y)     {kcert.stage = "conv_s2_conv_s1"}
```

**Notes**
- Folds spatial stride `s` and zero-padding into the input/weight regroup stages, eliminating bounds checks from the inner convolution loop and exposing an unpadded stride-1 convolution (`conv_s1`) that can be further expanded via `expand.nhwc_layout` or lowered with stride-1 convolution/GEMM passes.
- Increases channel depth by `s^2` (`ic2 = ic * s * s`), which improves tensor-core / vector alignment when `ic` is small (e.g., RGB `ic = 3` -> `ic2 = 12` for `s = 2`) while zero-padding out-of-range filter taps.
- Internal scratch footprint is `4 * (b * ic2 * h2 * w2 + oc * ic2 * kh2 * kw2)` bytes.

**Raises**
- `Rejected(code="unknown_stage" | "already_lowered" | "policy_not_allowed")` — Invalid stage state or disallowed policy.
- `Rejected(code="invalid_params")` — `s < 2` or `len(names) != 3`.
- `Rejected(code="template_refused")` — Regrouped output shape mismatch `(h2 - kh2 + 1, w2 - kw2 + 1) != (oh, ow)` or Coq `program_expand_graph_check` / `program_expand_space_to_depth_check` refusal.
