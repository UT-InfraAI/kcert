---
name: loop.persistent_rnn
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `loop.persistent_rnn` (v1)

```python
session.lower(
    stage,
    "loop.persistent_rnn",
    *,
    at=[],
    integers=[units, groups, threads],
)
```

Lowers a canonical serial LSTM or GRU layer stage into a terminal cooperative-grid persistent GPU kernel using grid-wide synchronization across timesteps. Preserves exact serial FP32 gate and cell word semantics (`exact`) under the target's cooperative-grid premise (`grid_premise`) with no added numerical error.

**Parameters**
- **`stage`** (`str`) — Serial (unlowered) stage ID matching the canonical LSTM or GRU serial layer template.
- **`at`** (`Sequence[int] | None`) — Must be empty (`[]`).
- **`integers`** (`list[int]`) — Three positive integers `[units, groups, threads]` specifying hidden-unit tile `U`, batch-group count `BS`, and threads per block `NT`, subject to `0 < units <= threads`, `0 < groups <= threads`, and `threads < 4096`.

**Returns**
- `Session` with `stage` transitioned to `state="lowered"` as a terminal cooperative-grid stage under `exact` (no further per-stage rewrites apply).

**Input -> Output IR**
```mlir
// Input (serial LSTM / GRU timestep, direction, batch, and hidden-unit loops)
scf.for %t = %c0 to %T step %c1 {
  // gate GEMV folds + cell state / hidden state update
}

// Output (terminal cooperative-grid persistent kernel with static workgroup scratch)
//   gpu.func @<kernel>(...) kernel   // grid-synchronized across timesteps t = 0..T-1
```

**Notes**
- Supported on `a100@v0` (`sm_80`) and `h100@v0` (`sm_90a`) only in exact sessions (disabled under TF32, BF16-native, and FP8-native policies).
- Coq `rnn_geometry_okb` checks exact divisibility and thread capacity: `hidden % units == 0`, `hidden % slices == 0`, `k_slice % 4 == 0`, `batch % groups == 0`, `4 * units * slices * groups <= threads`, and `4 * units * batch <= threads`.
- Dimension limits: `steps < 2^20`, `hidden < 2^12`, `batch < 2^12`, `threads < 2^12`, and index strides `< 2^24`; target must use 64-bit indices and natural alignments for 1/2/4/8-byte storage.
- Automatically attempts the LSTM template first (`rnn_serial_grid_propose`) and falls back to the GRU template (`gru_serial_grid_propose`), preserving source gate/cell primitives and attributes verbatim.

**Raises**
- `Rejected(code="invalid_params")` — Missing or unexpected parameters, or non-empty `strings`.
- `Rejected(code="premise_missing" | "pass_rejected")` — Non-empty `at`, `integers` length != 3, violated range/divisibility/thread-capacity checks, already-lowered stage, unsupported target/policy, or non-matching LSTM/GRU serial template.
- `Rejected(code="policy_not_allowed")` — `"exact"` not in `Session.allowed_policies`.
- `Rejected(code="unknown_stage")` — `stage` ID not found.
