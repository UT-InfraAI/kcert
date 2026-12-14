---
name: integer.multiply.swap
kind: pass
version: 1
category: integer
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [i1, i8, i16, i32, i64, index]
---

### `integer.multiply.swap` (v1)

```python
session.lower(
    target: str,
    "integer.multiply.swap",
    *,
    at: str | Sequence[int] | None = None,
    policy: str | None = None,
) -> Session
```

Exchanges the two operands of an admitted `arith.muli` instruction at the selected site. Preserves exact modular integer (or bounded `index`) semantics, complete caller-memory observations, and any retained numerical history with zero added error.

**Parameters**
- **`target`** (`str`) — Stage ID in the current `Session`.
- **`at`** (`str | Sequence[int] | None`) — `kcert.id` label or zero-based instruction path (descending into `scf.for` bodies and `scf.if` branches `0`/`1`) selecting an `arith.muli` with two distinct SSA operand identities. If `None`, resolves only when the stage has a single candidate operation.
- **`policy`** (`str | None`) — Optional numerical policy override; defaults to the stage's current policy and must be in `Session.allowed_policies`. No integer or string pass parameters are accepted.

**Returns**
- `Session` with `target` in `state="lowered"`, unchanged launch shape and policy, and exact bit-for-bit refinement.

**Input -> Output IR**
```mlir
// Input (serial or compiler-owned stage)
scf.for %i = %c0 to %n step %c1 {
  %x = memref.load %a[%i] : memref<4xi32>
  %p = arith.muli %x, %s : i32
  memref.store %p, %c[%i] : memref<4xi32>
}

// Output (operands swapped; SSA IDs, types, attributes, and paths unchanged)
scf.for %i = %c0 to %n step %c1 {
  %x = memref.load %a[%i] : memref<4xi32>
  %p = arith.muli %s, %x : i32
  memref.store %p, %c[%i] : memref<4xi32>
}
```

**Notes**
- Applies to serial stages and admitted compiler-owned stages (including after numerical parallelization and `gpu.coalesce_workgroups`), but rejects non-owned launched stages.
- Preserves all instruction paths, SSA result IDs, types, attributes, and static sites; composes directly with `integer.add.swap` without shifting subsequent paths.
- Performs only local commutation—no reassociation, overflow-flag modification, or floating-point rewriting.

**Raises**
- `Rejected(code="premise_missing")` — Site is out of range, not `arith.muli`, has identical operands, or the stage is a non-owned launched stage.
- `Rejected(code="invalid_params")` — Unexpected keyword, integer, or string parameters were supplied.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at=None` matched multiple/zero candidates or `at="<label>"` was not found.
- `Rejected(code="unknown_stage")` / `Rejected(code="policy_not_allowed")` — Unknown `target` stage or disallowed `policy`.
