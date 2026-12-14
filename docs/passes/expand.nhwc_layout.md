---
name: expand.nhwc_layout
kind: expand
version: 1
category: expand
targets: [a100@v0, h100@v0]
policies: [exact, fp32-reassociated-conv/v1]
dtypes: [fp32]
---

### `expand.nhwc_layout` (v1)

```python
session.expand(
    stage: str,
    *,
    via: Literal["nhwc_layout"] = "nhwc_layout",
    b: int | None = None,
    ic: int | None = None,
    oc: int | None = None,
    h: int | None = None,
    w: int | None = None,
    kh: int | None = None,
    kw: int | None = None,
    sh: int = 1, sw: int = 1, ph: int = 0, pw: int = 0, dh: int = 1, dw: int = 1,
    keep_nhwc_output: bool = True,
    rounded: bool = False,
    names: Sequence[str] | None = None,
    policy: str | None = None,
) -> Session
```

Expands a serial FP32 NCHW 2D convolution into 3 or 4 serial stages: `NCHW -> NHWC` input transpose, `OIHW -> KRSC` weight transpose, NHWC-ordered `kh -> kw -> ic` convolution, and (when `keep_nhwc_output=True`) an `NHWC -> NCHW` output transpose. Verified by `program_expand_nhwc_check` (`nhwc_layout_bijection`); preserves `exact` (`bitwise-outside/v1`) when `ic == 1` and `fp32-reassociated-conv/v1` when `ic > 1` due to loop-order reassociation.

**Parameters**
- **`stage`** (`str`) — ID of an unlowered serial 2D Conv stage with `>= 2` read buffers (`x`, `w`) and `>= 1` write buffer (`y`).
- **`b`, `ic`, `oc`, `h`, `w`, `kh`, `kw`** (`int`) — Positive convolution geometry (`> 0`). `b`, `oc`, `ic`, `kh`, `kw` may be inferred from a 7-deep `scf.for` nest; `h` and `w` must be supplied. Output dims `oh, ow = (h + 2*ph - dh*(kh-1) - 1) // sh + 1` (and similarly for `w`) must be `> 0`, with extents `b*ic*h*w`, `oc*ic*kh*kw`, and `b*oc*oh*ow`.
- **`sh`, `sw`, `ph`, `pw`, `dh`, `dw`** (`int`, defaults `1, 1, 0, 0, 1, 1`) — Stride, zero-padding, and dilation.
- **`keep_nhwc_output`** (`bool`, default `True`) — If `True`, emits 4 stages with an internal `y_nhwc` buffer and trailing `NHWC -> NCHW` stage; if `False`, emits 3 stages writing `y` directly in NCHW order.
- **`rounded`** (`bool`, default `False`) — Recorded in `checked_params`.
- **`names`** (`Sequence[str] | None`, default `None`) — Optional list of 4 (if `keep_nhwc_output=True`) or 3 stage names; defaults to `["{stage}_x_nhwc", "{stage}_w_krsc", "{stage}_conv_nhwc", "{stage}_y_nchw"]`.
- **`policy`** (`str | None`, default `None`) — Defaults to `"exact"` if `ic == 1`, else `"fp32-reassociated-conv/v1"`.

**Returns**
- `Session` appending 2 (or 3 when `keep_nhwc_output=True`) internal `f32` scratch buffers and replacing `stage` with 3 or 4 serial stages.

**Input -> Output IR**
```mlir
// Input (1 NCHW Conv2D stage)
func.call @conv(%X, %W, %Y) {kcert.stage = "conv"}

// Output (keep_nhwc_output=True: 4 serial stages + internal %x_nhwc, %w_krsc, %y_nhwc)
func.call @conv_x_nhwc(%X, %x_nhwc)               {kcert.stage = "conv_x_nhwc"}
func.call @conv_w_krsc(%W, %w_krsc)               {kcert.stage = "conv_w_krsc"}
func.call @conv_conv_nhwc(%x_nhwc, %w_krsc, %y_nhwc) {kcert.stage = "conv_conv_nhwc"}
func.call @conv_y_nchw(%y_nhwc, %Y)               {kcert.stage = "conv_y_nchw"}
```

**Notes**
- Places `ic` as the innermost reduction loop over contiguous channel-major memory (`[B, H, W, IC]` and `[OC, KH, KW, IC]`), enabling coalesced channel loads and downstream NHWC contraction lowerings.
- Allocates `4 * (ext_x + ext_w + (ext_y if keep_nhwc_output else 0))` bytes of internal scratch.
- With `keep_nhwc_output=True`, the trailing flat `NHWC -> NCHW` stage can be fused with a subsequent elementwise activation via `fuse.same_index`.

**Raises**
- `Rejected(code="unknown_stage" | "already_lowered" | "policy_not_allowed")` — Invalid stage state or disallowed policy.
- `Rejected(code="invalid_params")` — Missing geometry parameters or wrong `len(names)`.
- `Rejected(code="template_refused")` — Buffer extent mismatch or Coq `program_expand_graph_check` / `program_expand_nhwc_check` refusal.
