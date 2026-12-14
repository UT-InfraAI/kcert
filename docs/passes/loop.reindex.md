---
name: loop.reindex
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

# `loop.reindex`

**Status: modes `split`, `coalesce` and `interchange` are registered.**

`loop.reindex` changes the structure of a serial loop nest and leaves its arithmetic unchanged, so that stages
which share data per group get matching outer loops. It is an enabler and removes no kernel time by itself. Today's
loop mappers (`loop.map_output_folds`, `loop.map_output_folds_tiled`) refuse a split nest. Apply it only
before a group fusion (`fuse.same_group`) and a group mapper.

```python
# L2_3: put stats (g < 2048) and pool (position < 16384) into the (n, c, d2) group form
s = s.lower("stats", "loop.reindex", at="col", integers=[0, 128, 1])    # g = d2*128 + g_i
s = s.lower("pool",  "loop.reindex", at="col", integers=[0, 1024, 1])   # position = d2*1024 + p_i
```

## Mode `split` (integers `[0, width, stride]`)

The selected loop `for i = lo to hi step stride { body }` becomes

```text
for _ = lo to lo + stride step stride {             // one trip; scopes the generated constants
  groups = hi / (width*stride); tail = lo + groups*(width*stride)
  for o = 0 to groups { for j = 0 to width {
    i = lo + o*(width*stride) + j*stride
    body                                            // copied unchanged
  } }
  for i = tail to hi step stride { body }           // no trip when width*stride divides hi
}
```

* Requirements are the `loop.tile_serial` checks: an admitted serial loop path, a source-derived constant
  `stride` equal to the requested one, `0 <= lo < stride`, bounded fresh identities, and carried values of admitted
  types. The `width` limit is 2 through 1,048,576 instead of 64. The index-overflow side conditions
  `hi + stride < 2^(n-1)` and `width*stride < 2^(n-1)` are checked from the source facts.
* Iterations run in their source order, so the step is exact (`bitwise/v1`) and needs no footprint condition.
  The candidate is the `loop.tile_ordered` construction. Its proof
  (`ordered_tile_decoded_instruction_joint_completion`) holds for any positive width.
  `forms/loop_reindex/Checked.v` reuses it with the wider width check of `forms/loop_reindex/Eligibility.v`.
* Parameters, the caller contract and the numerical policy stay the same. The candidate is re-admitted, and complete
  caller memory is refined exactly, as for every strict source step.

## Mode `coalesce` (integers `[2]`)

The selected loop must be a carry-free perfect nest, the inverse of a split:

```text
for i0 = lo to A step s {                 // lo = 0, s = 1 (exact source facts)
  for i1 = lo' to B step s' { body }      // lo' = 0, s' = 1, B >= 1; no iter_args on either loop
}
```

It becomes

```text
for _ = lo to s step s {                  // one trip; scopes the product
  t = A * B
  for i = lo to t step s {
    i0 = i / B; i1 = i mod B              // arith.divui / arith.remui, binding the source inductions
    body                                  // copied unchanged
  }
}
```

* The flat loop visits `(i0, i1)` in the source order, so the step is exact (`bitwise/v1`): the candidate returns
  the same environment and the same memory. The proof is `coalesce_instruction_joint_completion` in
  `analyses/reindex/CoalesceNest.v`. It runs the flat loop through the ordered-tile chunking lemma
  (`lane_counter_tiling_preserves_complete_execution`) with width `B` and compares each chunk with one outer
  iteration.
* Source checks (`forms/loop_reindex/CoalesceChecked.v`): both lower bounds are exactly 0 and both steps exactly 1
  by the admission facts. The inner trip count has a lower bound of at least 1. `A_end * B_end < 2^(n-1)` for the
  fact upper bounds, and both inductions and the body are below the fresh base. The candidate must equal
  `coalesce_runtime_instruction` of the decoded source and be admitted. Admission of `i / B` and `i mod B`
  needs an exact inner extent `B`, so a nest whose inner extent is only known as a range is refused.
* A split followed by a coalesce of its group nest gives one flat loop again. A coalesce followed by a split
  of the flat loop by `B` gives the group form.

### Group form for `fuse.same_group`

For a group `G = (n, c, d2)` of L2_3, every intermediate is a contiguous `Slice(g) = [g*S, g*S + S)`
(`y`/`z`/`normalized` S = 8192, `mean`/`denom` S = 128, `pooled` S = 1024). Such a group is reached by splits
alone, because the iteration order does not change. The finer group `(n, c, d2, h2)` needs an interchange, and its
slices are not contiguous (`mean` per group is `{0, 1, 64, 65}` + base), so it does not fit the `fuse.same_group` interface.

A decoder of the group form must see through the one-trip wrapper and show that the tail is empty
(`tail = hi`). For constant trip counts this follows from the admission facts.

## Mode `interchange` (integers `[1]`)

The selected loop must be a carry-free perfect nest with a straight-line body:

```text
for i = 0 to A step 1 {                   // exact source facts for 0 and 1; A, B read from index facts
  for j = 0 to B step 1 { body }          // no iter_args; body: scalar, floating, load, store only
}
```

It becomes `for j = 0 to B step 1 { for i = 0 to A step 1 { body } }`: the two loop operations swap, the body
is unchanged. Iterations run in a different order, so the final memory is not the same function as the source's.
The step is certified up to `byte_memory_equiv` (the same bytes at every allocation and address), which is what
`source_stage_refines` asks for; complete caller memory is still bitwise equal.

* **Footprint check** (`analyses/reindex/InterchangeFootprint.v`, `forms/loop_reindex/InterchangeChecked.v`).
  The body is walked with affine index facts over `(i, j)` (`IndexProvenance`: constants, sums, differences,
  products by constants), seeded with the two inductions and the exact index constants of the admission facts.
  Every load and store must use one index on a rank-one static parameter view (`memref<Nxf32>` and friends, so
  offset 0 and stride 1 by the input contract). Then, with `RI = A_end - 2`, `JI = B_end - 2` from the index facts:
  - each store's index `e = a*i + b*j + c` lies in `[0, 2^(n-1))` on the box `[0, RI] x [0, JI]` and is injective
    on it (`b != 0` and `|b|*(JI+1) <= |a|`, or `a != 0` and `|a|*(RI+1) <= |b|`);
  - every access to a stored argument uses the same index and width as each store to it, so iteration `(i, j)`
    reads and writes only its own element `e(i, j)` there (read-modify-write in place is fine);
  - every access to another argument, and every store to another stored argument, is separated from each store
    by a `separations` pair of the caller contract (distinct allocations).
* **Law.** `interchange_footprint_law` proves `iteration_footprint_law` for the iteration step: writes are the bytes
  of the stored elements, reads are those plus whole read-only allocations. The byte-level cases are in
  `analyses/reindex/StraightLineFootprint.v` (a store changes only its element's bytes and no header; a load or
  store on memories with equal headers that agree on the accessed bytes behaves alike).
  `interchange_iterations_independent` proves write-disjointness and the absence of cross-iteration
  read-after-write. `interchange_instruction_joint` (`analyses/reindex/InterchangeJoint.v`) runs both nests as
  `run_iterations` of one step over row-major and column-major pairs and applies `run_iterations_permutation`.
* **Equivalence interface.** `analyses/reindex/EquivReplacement.v` and `forms/loop_reindex/EquivStep.v` accept a
  local rewrite that returns the same environment and an equivalent memory, carry the rest of the region across
  the equivalence (`analyses/reindex/RegionMemoryEquiv.v`), and pass the stage's parameters and input contract
  to the local rewrite (`contract_environment`). That is how caller separation reaches the footprint check.
* **Scope.** v1 rewrites top-level nests of a stage body (the equivalence path does not descend into loops yet),
  and handles rank-one parameter views only. Views produced inside the stage (subviews, casts), nested nests,
  and bodies with inner loops or branches are refused.

## Reordering law (for `interchange`)

`analyses/reindex/IterationPermutation.v` proves, with no premise or axiom:

* `run_iterations_permutation`: let a deterministic per-iteration memory step change only its write footprint and
  depend only on its read and write footprints (`iteration_footprint_law`). If no iteration's write footprint meets
  another iteration's read or write footprint, then any permutation of a duplicate-free iteration order ends
  in a `byte_memory_equiv` memory, the same bytes at every allocation and address.
* `run_iterations_bijection`: the same for any bijection of `[0, N)`.
* `run_iterations_interchange`: the column-major order `t -> (t mod A)*B + t/A` of an `A x B` nest
  (`interchange_index_column_major`).
* `void_loop_iterations`: a carry-free `run_typed_for` loop is a `run_iterations` run of its body steps.


## Refusals

`premise_missing` with reason `unproved-premise` when the mode is not 0, 1 or 2, the width is outside `[2, 1048576]`,
the stride differs from the source step, the loop is not an admitted serial loop, or an index-range side condition
fails. Mode 2 also refuses a nest that is not perfect, carries values, has a nonzero lower bound or a non-unit
step, or whose product can overflow the index type. Mode 1 refuses a nest that is not perfect or carries values, a
body with anything but scalar, floating, load and store instructions, a store index that is not affine,
injective and in range, a load of a stored argument at another index (cross-iteration read-after-write), an
unseparated pair of a stored argument and any other accessed argument, and a nest below the top level.

## Trust boundary

The pass is untrusted. It is a decidable checker whose soundness reuses the `loop.tile_ordered` proofs (split,
coalesce) and the reordering law (interchange). It adds one entry to `core/StrictPassCatalog.v` and new files under
`forms/loop_reindex/` and `analyses/reindex/`. Split and coalesce share `certify_reindex_local_step`, interchange
uses `certify_reindex_equiv_step` (`forms/loop_reindex/EquivStep.v`). It changes no `spec/`, `emit/` or premise,
and it adds no axiom.

Labels (`extract/public/labels.ml`, the `loop.reindex` case): a split of loop `L` labels the one-trip wrapper `L`,
the group loops `L.outer` and `L.inner`, and the cleanup loop `L.tail`. Loops inside the body keep their labels
under `L.inner`; their copies under `L.tail` get a `.tail` suffix. A coalesce of `L` labels the one-trip wrapper
`L` and the flat loop `L.flat`, and drops the old inner label. An interchange of `L` with inner loop `K` labels the
new outer loop `K` and the new inner loop `L`, so each label stays with its induction. Other loops keep their labels.
