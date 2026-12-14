---
name: attention.online_softmax
kind: subgraph
version: 1
category: subgraph
targets: [a100@v0, h100@v0]
policies: [fp32-online-softmax/v1]
dtypes: [fp32]
---

### `attention.online_softmax` (v1)

```python
session.lower(
    stages,
    "attention.online_softmax",
    *,
    names=None,
    policy=None,
    mode="row",                     # "row" (mode="attention" is not yet enabled)
    kind=None,                      # "softmax" | "logsumexp" | "log_softmax"
    rows=None,
    width=None,
    steps=None,                     # tree factors, chosen from width if omitted
    lanes=None,
    rows2=None,
    exp_profile=None,               # "fp32-exp-approx/v1" | "fp32-exp-software/v2"
)
```

Lowers a three-pass row softmax or log-softmax, or a two-pass logsumexp, to one warp-shuffle `native_launch` kernel under `fp32-online-softmax/v1`. One extracted function, `online_softmax_kernel` ([OnlineSoftmaxKernel.v](../../src/numerics/registry/OnlineSoftmaxKernel.v)), makes the whole decision: it validates the tree, decodes the stage bodies and matches them against the accepted formulas, checks scratch liveness and the launch, and prints the kernel.

**Parameters**
- **`stages`** (`Sequence[str]`): contiguous unlowered stages in `@pipeline` order.
  - `softmax`: `row_max`, `exp_sum`, then `exp(x - M) / S` or `exp(x - M) * (1 / S)`.
  - `log_softmax`: `row_max`, `exp_sum`, then `(x - M) - log(S)` or `x - (log(S) + M)`.
  - `logsumexp`: `row_max`, then `exp_sum` ending in `log(S) + M`.
- **`mode`** (`str`): must be `"row"` (`"attention"` is reserved and raises `unsupported_variant`).
- **`kind`** (`str | None`): `"softmax"`, `"logsumexp"` or `"log_softmax"`; inferred if omitted. It must be the function the slice computes.
- **`rows`**, **`width`** (`int | None`): row count and width with `rows * width < 2^31`; inferred from buffer extents if omitted. The input holds exactly `rows * width` words.
- **`steps`**, **`lanes`**, **`rows2`** (`int | None`): `width = steps * lanes * rows2 * width2`. The kernel has `rows2` warps of `width2` lanes, and each thread reads `steps` packets of `lanes` elements. `width2` is a power of two up to 32, and is 32 when `rows2 > 1`; `rows2 <= 32`, `lanes <= 64`.
- **`exp_profile`** (`str | None`): the exponential of the source, `"fp32-exp-approx/v1"` or `"fp32-exp-software/v2"`. The kernel always uses `fp32-exp-approx/v1`, the more accurate of the two.
- **`names`** (`Sequence[str] | None`): optional ID for the new stage (default `"online_<kind>"`).

**Returns**
- `Session` with `stages` replaced by one `native_launch` stage: `grid = rows`, `block = rows2 * width2`, `dynamic_smem = 8 * rows2` bytes (0 when `rows2 = 1`). The row statistics buffers are dropped.

**Input -> Output IR**
```mlir
// Input
//   row_max(%x, %m, %n) -> exp_sum(%x, %m, %s, %n) [-> normalize(%x, %m, %s, %out, %n)]

// Output: each block reduces one row. The per-thread online pair (max, sum) is combined by nvvm.shfl.sync bfly
// within a warp and through shared memory across warps, first for the maximum, then for the rescaled sum.
//   online_softmax_row(%x, %out, %n)
```

**Notes**
- `online_softmax_kernel_refines` covers rows of finite words. For `softmax` it bounds the kernel's word and the source's word against the exact result, with the kernel's bound inside the source's. The logarithmic kinds have the same comparison; the `x - (log(S) + M)` form also needs `|x - M| <= 2^126`. The tree is the one the kernel runs.
- **All `-inf` rows** give the source program's word, also by that theorem. With a `-inf` seed every kind gives NaN, because the source computes `(-inf) - (-inf)`; `torch.logsumexp` gives `-inf` there. With a `-FLT_MAX` seed `logsumexp` gives `-inf` and the other two NaN. Rows mixing `-inf`, `+inf` or NaN with other words are tested on the GPU but outside the theorem.
- The MLIR printer and the symbolic decoding of the stage bodies are trusted, as for the other native subgraph kernels.
- The launch check runs at deployment and fails closed: after a compiler worker restart, replay the recipe before validating a caller. It requires 16-byte aligned views that start their buffers, a readable input, a writable output that does not overlap it, and row-loop bounds of the source stages that agree and stay within `rows`.
- Tree validation uses `u = 2^-24`, `K = steps + 1`, `A = (width2 - 1) + (rows2 - 1) + 1 + (steps - 1) + lanes * steps` and the least `kappa <= 40` with `width <= 2.7182^kappa`:
  1. Online load `<= 1/4`: `4 * (16 * K + A + kappa) + 1 <= 2^24`.
  2. Reference load `<= 1/4` for the source's `exp_profile`.
  3. Envelope containment: `16 * K + A <= 16 + (width - 1)` (for `fp32-exp-approx/v1`). This refuses very narrow rows, where the serial sum has fewer roundings than the tree.
- Works on `a100@v0` and `h100@v0` with no device premises.

**Raises**
- `Rejected(code="non_adjacent" | "already_lowered")` — Non-contiguous slice or already-lowered stage.
- `Rejected(code="policy_not_allowed")` — `"fp32-online-softmax/v1"` not in `Session.allowed_policies`, or another `policy` requested.
- `Rejected(code="unsupported_variant")` — `mode != "row"`.
- `Rejected(code="template_refused")`, with the cause in `reason`:
  - `source-slice`: the stages do not compute an accepted form at this `rows` and `width`, or two of their buffers are the same.
  - `kind`, `exp-profile`: the slice computes something other than the request.
  - `schedule`: the kernel does not support these factors.
  - `live_intermediate`: a dropped buffer is public, or a retained stage or native launch reads or writes it.
  - `caller`: the launch check refused the contract's caller.
  - A tree refusal: `row-length`, `steps`, `lanes`, `rows2`, `packet-count`, `combine-count`, `width-bound`, `online-load`, `reference-load` or `envelope`.
- `Rejected(code="invalid_params")`: unknown parameter, `kind` or `exp_profile`.
