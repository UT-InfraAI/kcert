---
name: expand.collapse_conv_transpose_mean
kind: expand
version: 1
category: expand
targets: [a100@v0, h100@v0]
policies: [fp32-reassociated-conv/v1, fp32-collapse-tf32-conv/v1]
dtypes: [fp32, tf32]
---

### `expand.collapse_conv_transpose_mean` (v1)

```python
session.expand(
    stage: str,
    *,
    via: Literal["collapse_conv_transpose_mean"] = "collapse_conv_transpose_mean",
    through: str,
    b: int,
    ic: int,
    oc: int,
    d: int,
    h: int,
    w: int,
    kd: int,
    kh: int,
    kw: int,
    sd: int = 1,
    sh: int = 1,
    sw: int = 1,
    pd: int = 0,
    ph: int = 0,
    pw: int = 0,
    dd: int = 1,
    dh: int = 1,
    dw: int = 1,
    opd: int = 0,
    oph: int = 0,
    opw: int = 0,
    bias: bool = True,
    batches: str | None = None,
    form: Literal["auto", "serial", "gpu", "tf32"] = "auto",
    names: Sequence[str] | None = None,
    policy: str | None = None,
) -> Session
```

Collapses two contiguous serial stages — a 3D transposed convolution (`ConvTranspose3d`, `groups=1`) followed by a depth mean (`mean(dim=D)` over output depth `od`) — into a 2D transposed convolution over depth-summed planes divided by `od`, eliminating the 3D intermediate tensor and reducing multiply-adds by `~od`x. Verified by `program_expand_range_graph_check` and `program_expand_collapse_ctm_check` (`DepthCollapse.v`, `DepthCollapseFp32.v`, `DepthCollapseTf32.v`).

**Parameters**
- **`stage`** (`str`) — ID of the serial `ConvTranspose3d` producer stage (writing intermediate 3D buffer `t`).
- **`through`** (`str`) — ID of the immediately following serial depth-mean consumer stage (reading `t` and writing 2D output `y`); `t` must be internal and unread downstream.
- **`b`, `ic`, `oc`, `d`, `h`, `w`, `kd`, `kh`, `kw`** (`int`) — Positive 3D transposed-convolution geometry; `od <= 2^24` so `od` is an exact FP32 integer.
- **`sd`, `sh`, `sw`, `pd`, `ph`, `pw`, `dd`, `dh`, `dw`, `opd`, `oph`, `opw`** (`int`) — Per-axis stride, padding, dilation, and output padding (PyTorch `ConvTranspose3d` conventions). When `pd == 0` and `(d - 1) * sd + (kd - 1) * dd < od`, uses the uncropped `P = 1` channel form (summing input over depth and weights over `kd`); otherwise uses `P = kd` planes per input channel.
- **`bias`** (`bool`, default `True`) — Whether the original convolution includes a per-output-channel bias buffer of extent `oc`.
- **`batches`** (`str | None`, default `None`) — Name of the pipeline scalar index parameter holding batch size `B` (required for GPU and TF32 forms).
- **`form`** (`"auto" | "serial" | "gpu" | "tf32"`, default `"auto"`):
  - `"tf32"` (requires `policy="fp32-collapse-tf32-conv/v1"`, `batches`, `sh == sw == dh == dw == 1`, `oph == opw == 0`, `ph < kh`, `pw < kw`): emits 3 stages — `<stage>_ctm_planes` (lowerable with `loop.map_output_folds_tiled`), `<stage>_ctm_weights` (`w / od`, lowerable with `loop.parallelize` + `loop.vectorize`), and `<stage>_ctm_conv2d` (TF32-faithful gather form with bias add, lowerable directly with `contraction.tf32_mma` under `a100-tf32-mma/v1`).
  - `"gpu"` / `"auto"` with `batches` (same 2D unit-stride conditions, under `fp32-reassociated-conv/v1`): emits 4 strict-FP32 stages — mirrored zero-padded `<stage>_ctm_planes` (`loop.map_output_folds`), `<stage>_ctm_weights` (`loop.parallelize` + `loop.vectorize`), `<stage>_ctm_conv2d` (lowerable with `contraction.ordered_fp32_conv`), and `<stage>_ctm_epilogue` (`/ od + bias`, un-mirroring output, `loop.parallelize` + `loop.vectorize`).
  - `"serial"` (general 2D strides/dilations, under `fp32-reassociated-conv/v1`): emits 3 serial stages (`planes`, `weights`, `conv2d`).
- **`names`** (`Sequence[str] | None`, default `None`) — Optional 3-element (`serial`/`tf32`) or 4-element (`gpu`) stage name list.
- **`policy`** (`str | None`, default `None`) — Defaults to `"fp32-collapse-tf32-conv/v1"` when `form="tf32"`, else `"fp32-reassociated-conv/v1"`.

**Returns**
- `Session` replacing `[stage, through]` with 3 (`serial`/`tf32`) or 4 (`gpu`) serial stages and dropping the dead 3D intermediate buffer `t`.

**Input -> Output IR**
```mlir
// Input (2 adjacent stages with 3D intermediate %t)
func.call @conv_transpose3d(%X, %W, %bias, %t, ...) {kcert.stage = "conv"}
func.call @depth_mean(%t, %Y, ...)                  {kcert.stage = "mean"}

// Output (form="tf32", 3 stages, %t dropped)
func.call @conv_ctm_planes(%X, %x2, ...)                 {kcert.stage = "conv_ctm_planes"}
func.call @conv_ctm_weights(%W, %w2)                     {kcert.stage = "conv_ctm_weights"}
func.call @conv_ctm_conv2d(%x2, %w2, %bias, %Y, ...)     {kcert.stage = "conv_ctm_conv2d"}
```

**Notes**
- Eliminates the full 3D intermediate buffer `%t` (`[B, OC, OD, OH, OW]`) and collapses the 3D convolution into a 2D convolution over `IC * P` channels (`P = 1` uncropped, `P = KD` cropped).
- For `form="tf32"`, lower `<stage>_ctm_conv2d` with `contraction.tf32_mma(at=[], policy="a100-tf32-mma/v1", grid=...)`; the session preserves `fp32-collapse-tf32-conv/v1` as an upstream policy.

**Raises**
- `Rejected(code="live_intermediate")` — The 3D intermediate `t` is public or read by a downstream stage.
- `Rejected(code="policy_not_allowed")` — Required policy not in `allowed_policies`.
- `Rejected(code="template_refused" | "invalid_params")` — Non-adjacent or lowered stages, shape/extent mismatch, `od > 2^24`, or 2D stride/padding outside the GPU/TF32 form domain.
