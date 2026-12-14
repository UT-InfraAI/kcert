---
name: expand.bn_split_stats
kind: expand
version: 1
category: expand
targets: [a100@v0, h100@v0]
policies: [fp32-reassociated-stats/v1]
dtypes: [fp32]
---

### `expand.bn_split_stats` (v1)

```python
session.expand(
    stage: str,
    *,
    via: Literal["bn_split_stats"] = "bn_split_stats",
    split: int,
    moments: Literal["two_pass", "shifted"] = "two_pass",
    chunking: Literal["contiguous", "strided"] = "contiguous",
    fused_update: bool = False,
    names: Sequence[str] | None = None,
    c: int | None = None,
    d: int | None = None,
    eps: float = 1e-5,
    policy: str | None = None,
) -> Session
```

Expands a serial FP32 BatchNorm statistics stage (`x -> (save_mean, save_invstd)`) into 2 (`moments="shifted"`) or 4 (`moments="two_pass"`) serial stages by splitting each channel's spatial reduction `D` into `split` chunks of length `D / split`. Verified by `program_expand_bn_split_stats_check` under `fp32-reassociated-stats/v1`.

**Parameters**
- **`stage`** (`str`) — ID of an unlowered serial BatchNorm stats stage with `>= 1` read buffer (`x`, extent `C * D`) and `>= 2` write buffers (`mean`, `invstd`, each extent `C`).
- **`split`** (`int`) — Number of spatial chunks per channel; must satisfy `split >= 2` and `d % split == 0` (`chunk_len = d // split > 0`).
- **`moments`** (`"two_pass" | "shifted"`, default `"two_pass"`) — `"two_pass"` emits 4 stages (`partial_sum`, `reduce_mean`, `partial_var`, `reduce_invstd`); `"shifted"` emits 2 stages (`partial_shifted`, `reduce_shifted`) computing shifted 1st/2nd moments anchored at `x[ch * D]` in a single pass over `x`.
- **`chunking`** (`"contiguous" | "strided"`, default `"contiguous"`) — Spatial addressing within channel `ch`: `s * chunk_len + i` (`contiguous`, `bn_split_contiguous_bijection`) or `i * split + s` (`strided`, `bn_split_strided_bijection`).
- **`c`, `d`** (`int | None`, default `None`) — Channel count `C > 0` and per-channel spatial count `D > 0`; inferred from `extent(mean)` and `extent(x) // C` if omitted.
- **`eps`** (`float`, default `1e-5`) — Epsilon added to variance before `1 / sqrt(var + eps)`.
- **`fused_update`** (`bool`, default `False`) — Recorded in `checked_params`.
- **`names`** (`Sequence[str] | None`, default `None`) — Optional 4 names (`two_pass`) or 2 names (`shifted`).
- **`policy`** (`str | None`, default `None`) — Defaults to `"fp32-reassociated-stats/v1"`.

**Returns**
- `Session` appending 2 internal `f32` scratch buffers (`[C*split]` + `[C]` for `two_pass`, or two `[C*split]` buffers for `shifted`) and replacing `stage` with 4 or 2 serial stages under `fp32-reassociated-stats/v1`.

**Input -> Output IR**
```mlir
// Input (1 serial BatchNorm stats stage)
func.call @bn_stats(%X, %mean, %invstd) {kcert.stage = "bn_stats"}

// Output (moments="shifted": 2 serial stages + internal %part, %part2 : memref<(C*split)xf32>)
func.call @bn_stats_partial_shifted(%X, %part, %part2)             {kcert.stage = "bn_stats_partial_shifted"}
func.call @bn_stats_reduce_shifted(%X, %part, %part2, %mean, %invstd) {kcert.stage = "bn_stats_reduce_shifted"}
```

**Notes**
- Exposes `C * split` independent outer iterations in partial stages (avoiding under-occupancy when `C` is small and `D` is large); `strided` chunking gives coalesced accesses when threads map across `split`, while `contiguous` chunking gives sequential per-chunk reads.
- `moments="shifted"` halves global reads of `X` compared to `"two_pass"` and clamps `max(0.0, E[(x-a)^2] - (E[x-a])^2)` before `sqrt`, while `"two_pass"` avoids catastrophic cancellation on ill-conditioned inputs.
- Coq `program_expand_bn_split_stats_check` accepts 2 to 5 expanded stages reading/writing an internal `C * split` buffer.

**Raises**
- `Rejected(code="unknown_stage" | "already_lowered" | "policy_not_allowed")` — Invalid stage state or disallowed policy.
- `Rejected(code="invalid_params")` — `split < 2`, unknown `moments`/`chunking`, `d % split != 0`, or wrong `len(names)`.
- `Rejected(code="template_refused")` — Missing read/write buffers or Coq `program_expand_graph_check` / `program_expand_bn_split_stats_check` refusal.
