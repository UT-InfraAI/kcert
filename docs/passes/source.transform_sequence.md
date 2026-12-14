---
name: source.transform_sequence
kind: pass
version: 1
category: source
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

### `source.transform_sequence` (v1)

```python
numbers, words = [len(steps)], []
for name, sites, ints, strs in steps:
    numbers += [1, len(sites), len(ints), len(strs), *sites, *ints]
    words += [name, *strs]

session.lower(
    stage,
    "source.transform_sequence",
    *,
    at=[],
    integers=numbers,
    strings=words,
)
```

Atomically applies a finite sequence of 1 to 256 base-catalog exact passes as a single compilation generation and replay entry. Each step invokes its existing Coq pass constructor and composes complete-memory refinement proofs (`checked_source_refinement_trans`); a failure at any step rejects the entire sequence with no partial state change.

**Parameters**
- **`stage`** (`str`) — Stage ID accepted by the first component pass (each subsequent pass operates on the output of its predecessor).
- **`at`** (`Sequence[int] | None`) — Must be empty (`[]`).
- **`integers`** (`list[int]`) — Packed payload `[count, version_0, |sites_0|, |ints_0|, |strs_0|, *sites_0, *ints_0, ...]`, with `1 <= count <= 256`, `1 <= version <= 100000`, `0 <= |sites| <= 64`, `0 <= site_i <= 100000`, `0 <= |ints| <= 4096`, `0 <= |strs| <= 4096`; all elements must be consumed exactly.
- **`strings`** (`list[str]`) — Packed payload `[name_0, *strs_0, name_1, *strs_1, ...]` matching the counts in `integers`; all elements must be consumed exactly.

**Returns**
- `Session` with `stage` updated by the composed exact pass sequence in one generation, preserving the original function parameter signature and complete caller memory (`exact`).

**Input -> Output IR**
```mlir
// Input (serial or owned stage before multi-step preparation)
//   S_0  --[pass_0]--> S_1 --[pass_1]--> ... --[pass_{k-1}]--> S_k

// Output (single public generation and single recipe step)
//   S_k  (complete-memory refinement S_0 <= S_k proved by composition)
```

**Notes**
- Non-recursive by construction: the compiled base catalog (`source_extension_base_registry`) excludes `source.transform_sequence`, so nested sequence calls are rejected.
- Every element independently checks its pass name, version, `NormalizedGpuStage` requirement, and component-specific premises; site paths for element `i` refer to the IR produced after elements `0 .. i - 1`.
- Useful for batching long preparation chains (e.g., load/store scheduling, `index.zero.replace`, `index.lanes.rematerialize`, `memory.fp16.pack`) without intermediate public handles or round-trips.
- Replay still re-executes every component constructor from the original source inside the sealed core.

**Raises**
- `Rejected(code="invalid_params")` — Missing or unexpected parameters.
- `Rejected(code="premise_missing")` — Non-empty `at`, `count` outside `1..256`, malformed or unconsumed `integers`/`strings` payload, recursive call to `source.transform_sequence`, unknown component pass/version, or any component pass refusal.
- `Rejected(code="policy_not_allowed" | "unknown_stage")` — `"exact"` disallowed or unknown stage ID.
