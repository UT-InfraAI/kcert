---
name: fuse.same_group
kind: fuse
version: 1
category: fuse
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

# `fuse.same_group`

**Status: `drop` and `keep` are implemented and checked** by `program_same_group_fuse_check3`
(core/ProgramGroupScaledCheck.v), which tries `program_same_group_fuse_check` (core/ProgramCheck.v, section 7) and
then the runtime-count checks of framework/SourcePipelineGroupScaled.v. Kernel theorems: `same_group_kernel_fusion`
(drop, analyses/samefusion/SameGroupForm.v) and `same_group_keep_kernel_fusion` (keep,
analyses/samefusion/SameGroupKeepForm.v). `inplace` is refused. The sections below describe the full design; see
[Implemented form](#implemented-form) for what the checker accepts today.

`fuse.same_group` fuses two adjacent exact source stages that communicate through a slice of an intermediate buffer
per iteration of a shared outer group loop. `fuse.same_index` is its special case with one element per group and
the consumer reading at its own induction index.

```python
# both stages stay serial source stages (Session.fuse refuses scheduled stages)
s = s.fuse(["stats", "normalize_gelu"], via="same_group", mode="drop")   # L2_34: mean/denom contracted to SSA
s = s.fuse(["stats", "norm_pool"], via="same_group", mode="keep")       # L2_3 after fuse.inline_producer
```

The fused stage is a serial source stage. Its GPU lowering is
[`loop.map_group_pipeline`](loop.map_group_pipeline.md). `fuse.same_group` is opt-in and
default emission is unchanged.

## Group interface

The checker reads both stages in **group form**. `loop.tile_serial` and [`loop.reindex`](loop.reindex.md)
produce this form from other index shapes. A stage is in group form when:

* its body is `prefix; for g in [0, G) step 1 { body_g }`, where `body_g` returns no result. The group loop may
  also be a row-major nest `for r in [0, R) { setup_r; for c in [0, C) { body } }` with `g = r*C + c`, the nest
  shape that `SameIndexNestForm` decodes. `R`, `C` and `G` are prefix constants or pipeline index bindings;
* for the intermediate view `T` and a prefix-constant **group stride** `S >= 1`, `Slice(g) = [g*S, g*S + S)`.

Every access to `T` in `body_g` has an index whose `IndexProvenance` affine form is `g*S + j`, where `0 <= j < S`
follows from an inner induction's bounds or `j` is a literal below `S`.

| Role | Requirement |
| --- | --- |
| Producer `A` | Writes `T` only inside `Slice(g)` in iteration `g` and covers all of it: one store at `g` when `S = 1`, or a store loop `for j < S { T[g*S + j] = … }`. Does not read `T`. |
| Consumer `B` | Reads `T` only inside `Slice(g)` in iteration `g`. Writes no view that `A` reads or writes, and no view that aliases one, using the pipeline's root separations. |
| Both | The same `G`, lower bound 0, step 1. |

Slices are pairwise disjoint (`g1 != g2` implies `Slice(g1) ∩ Slice(g2) = ∅`). The checker derives this
symbolically from `0 <= j < S` and never enumerates `G`.

## Candidate

`F = prefix_A; prefix_B; for g { body_A(g); body_B(g)' }`, with `F`'s parameters equal to `A`'s followed by `B`'s:

* `S = 1`: `B`'s loads of `T[g]` are replaced by the SSA value that `A` stores (array contraction to a scalar).
  Under `drop` the store is removed.
* `S > 1`: `A`'s store loop remains and `B` reads `T` back. Under `drop`, `T` must be internal and unread by later
  stages; it stays a pipeline scratch of `G*S` words. It is never a private `memref.alloca`: the normalized printer
  refuses private attributions.

## Modes and relations

| Mode | Relation |
| --- | --- |
| `keep` | `bitwise/v1`: every caller byte equal to the unfused pipeline |
| `drop` | `bitwise-outside/v1`: every caller byte equal except those of the dropped intermediate |
| `inplace` | not supported |

Runtime counts (scaled-argument table): when the row count is the public scalar `%rows` (and, for a flat drop consumer, its
count is `%rows * (P*S)`), the checker runs once with the counts fixed to 0 and records a `value_premises` entry
`{"kind": "scaled-slot", "param", "stride", "upper"}`: the slot holds `rows * stride` with `0 <= rows <= upper`
(`upper` from the contract's scalar bound). Keep mode binds both stages' row counts to the same slot (stride 1;
`group_slot_bounds` adds a stride-1 entry for every bounded public scalar) and bounds its slice facts by `upper`.

## Proof

The proof is loop fusion over disjoint slices on serial source semantics:

1. Iteration `g` of `B` observes exactly the bytes that iteration `g` of `A` wrote in `Slice(g)`.
2. Later `A` iterations do not touch `Slice(g)`.
3. `B` iterations do not touch `A`'s inputs.

The planned modules reuse `SameIndexIteration`/`SameIndexTransport`, generalized from index `i` to slice `g`, plus
the `IterationFootprints` frame lemmas. The proof uses no premise or axiom and makes no numerical-policy change.

## Trust boundary

The pass itself is an untrusted, decidable checker proved sound. Registering a new `via` family is a protected edit,
because the worker dispatches graph rewrites in `extract/public/rewrites.ml`. The dispatch turns the `same_index` handler into a
family-parameterized handler with no behaviour change for `same_index`, and adds the `same_group` branch and the
`extract/Export.v` export.

## Refusals

`template_refused` (`reason: same_group_check_refused`) when:

* the stage is not in group form;
* the bounds or `G` differ;
* an access to `T` is outside `Slice(g)`;
* the producer does not cover its slice;
* the consumer writes a view the producer uses.

`live_intermediate` under `drop` when `T` is public or read later.

## Implemented form

* Producer `A`: `prefix; for r < R { setup; for c < P { folds/primitives; T_1[o] = x_1; ...; T_k[o] = x_k } }`
  with `o = r*P + c` (checked by `IndexProvenance`), each `T_t` a rank-one caller view. Several intermediates
  (LayerNorm mean and denom) are handled at once.
* Consumer `B`: the serial flat loop `prefix; for i < N { body }` with any structured body. It reads each `T_t` only
  as `T_t[i divu S]` with `S` an index constant, and `N = R*P*S`.
* Candidate `F` (built by `kcert/synthesize/same_group.py`): `A`'s nest whose column body is `A`'s body without the
  stores, `b = o*S`, `e = b + S`, and `for i in [b, e) { B's body }` with the `T_t` loads replaced by `x_t`.
* Every `T_t` must be internal and unread by later stages; the relation is `bitwise-outside/v1` over the set of
  their allocations. The worker answer lists `intermediate_positions` and `intermediate_buffers`.
* Keep (`bitwise/v1`): producer `A` as above (`P = D*KA` columns), consumer `B` a row/column nest with
  `Q = D*KB` columns and any column body whose `T_t` loads stay in `[r*P + d*KA, r*P + d*KA + KA)` for column group
  `d`. Candidate (`kcert/synthesize/same_group.py`, `_synthesize_keep`): one row loop, then
  `for d < D { A's columns [d*KA, d*KA+KA) with stores; B's columns [d*KB, d*KB+KB) }`. The synthesizer picks the
  largest `D` dividing `gcd(P, Q)` whose concrete load spans fit, else `D = 1`.
* Regression: test/session/test_same_group_fusion.py (L2_34 stats + normalize_gelu scaled down, with the real
  bodies at constant counts, and the checked-in pipeline at runtime counts; L2_3-shaped stats + norm_pool keep at
  constant and runtime rows).

