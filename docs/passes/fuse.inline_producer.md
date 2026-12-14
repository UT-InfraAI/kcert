---
name: fuse.inline_producer
kind: fuse
version: 1
category: fuse
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

# `fuse.inline_producer`: guarded producer inlining (form F3g)

`Session.fuse([a, b], via="inline_producer")` removes an elementwise intermediate between two exact stages.
The pass recomputes the producer `a` at each load of its output in the consumer `b`.
The consumer can be a reduction, a stencil or pooling window, or any `scf.for` nest.
The fused stage does not write the intermediate, and it does not read it on the normal path.

| Item | Value |
| --- | --- |
| Request | `s.fuse([producer, consumer], via="inline_producer", name=..., mode="drop")`; with several consumers, `s.fuse([producer, c1, c2, ...], via="inline_producer", name=[...])` |
| Mode | `"drop"` only. The intermediate must be internal. After the step, no stage reads it. |
| Relation | `bitwise-outside/v1`: all caller bytes are equal, except the bytes of the intermediate allocation. |
| Policy | `exact`. The pass does not change arithmetic. |
| Checker | One consumer: `program_same_index_fuse_check2` (core/ProgramCheck.v), F3g arm `guard_fusable`. Several consumers: `program_inline_multi_check` (core/ProgramInlineMulti.v) |
| Proof | `guard_kernel_fusion` (analyses/samefusion/InlineGuardForm.v), `guard_fusion_refines` (framework/SourcePipelineInlineGuard.v); several consumers: `guard_kernel_fusion_at` (analyses/samefusion/InlineGuardAt.v), `range_kernel_fusion_at` (analyses/samefusion/InlineRangeAt.v), `range_fusable_instance` (framework/SourcePipelineInlineRange.v), `program_inline_multi_check_sound` (core/ProgramInlineMulti.v) |
| Synthesizer | `kcert/synthesize/inline_producer.py` (untrusted) |
| Recipe step | `{"op": "fuse", "via": "inline_producer", "modes": ["drop"], ...}`; with several consumers also `"names"` and `"candidate_blobs"` (one per consumer), and `"value_premises"` when a consumer is unguarded. `Session.replay` checks the step again |

## Shape

The producer `A` must have this shape:

- One flat `scf.for` from the index constant 0, by the index constant 1, to a bound `N`.
  `N` is a kernel parameter of `A`. Its value can be a runtime value, for example `rows * 131072`.
- A straight-line body. The body ends in its only store `store v, T[i]` at the induction index `i`.
- `T` is a rank-one view with a static extent that is not more than 2^31.

The consumer `B` can be any nest of `scf.for` loops over scalar, floating, load, and store instructions.
`B` must read `T` only through single-index loads.

The synthesizer replaces each load `x = memref.load TB[e]` of `B` with this guarded site:

```mlir
%c = arith.cmpi slt, %e, %N : index
%x = scf.if %c -> (f32) {
  // A's body at i := %e
  scf.yield %v : f32
} else {
  %y = memref.load %TB[%e] : memref<...xf32>
  scf.yield %y : f32
}
```

The fused kernel parameters are the parameters of `A`, then the parameters of `B`.
The fused body is the prefix of `A`, then the full body of `B` with the guarded sites.

## Why the guard

Form F3 performs the same substitution without a guard.
F3 requires a pipeline index constant bound that covers `T`.
With a runtime bound, the checker cannot know that `A` wrote each word that `B` reads.
The guard makes the fused stage exact for all bounds:

- If `e < N`, `A` wrote `f(e)` at `T[e]`. The inlined branch computes the same value.
- If `e >= N`, `A` did not write `T[e]`. The fused stage reads the initial word, which is the word `B` reads.

The comparison is signed (`slt`). This agrees with the signed loop bound semantics (`loop_value`).
Thus a negative or very large `N` cannot select the inlined branch for an index that `A` did not write.
When the bound covers every word that `B` reads, the else branch does not execute.

## Several consumers

A producer often has more than one consumer.
In L2_3, `bias` writes `z`, and both `stats` and `normalize` (or the fused `norm_pool`) read `z`.
The two-stage form cannot drop `bias`, because a later stage still reads `z`.

`s.fuse([producer, c1, ..., ck], via="inline_producer")` rewrites the window from the producer to the last consumer in one step:

```text
[A; S1; ...; Sm]  ->  [S1'; ...; Sm']
```

- Each listed consumer `Si` becomes the guarded candidate of the two-stage form (the parameters of `A`, then those of `Si`).
- Each other stage of the window is kept unchanged.
- `A` is removed. Nothing writes the intermediate `T` after the step.

The default names are `<producer>_<consumer>`. You can pass `name=[...]` with one name per consumer.

The worker request is `check-graph-rewrite` with `via="inline_multi"`.
The check `program_inline_multi_check` accepts the step only if all of these conditions hold:

- `T` is an internal buffer, and `A` stores only into `T`.
- Each consumer pair `[A; Si]` passes the F3g check `guard_fusable` for the same position of `T`.
- Each kept stage of the window does not load `T`.
- No stage of the rewritten window stores into `T` or into an allocation that `A` loads.
  This condition holds the producer's inputs fixed until the last recomputation.
- No stage after the window loads `T`.

`program_inline_multi_check_sound` proves the step.
Every serial outcome of the rewritten pipeline is an outcome of the original pipeline on every allocation except the internal ones.
The proof uses `guard_kernel_fusion_at`.
This theorem is `guard_kernel_fusion` for any start memories of the consumer and the fused stage.

### The else branch after the drop

After the drop, nothing writes `T`, but each guarded site still has the branch `else { load T[e] }`.
The pass keeps `T` as an internal parameter that no stage writes, and the proof covers this case.
The else branch runs only for `e >= N`, where `A` never wrote `T[e]`.
In the original pipeline, the consumer reads the same initial word at that index.
Thus the relation stays exact, and `T` is not constrained.

### Unguarded consumers (form F3 at a runtime bound)

With several consumers, the session first synthesizes every consumer without the guard: each load `T[e]` becomes `A`'s body at `i := e`, with no branch and no load of `T`.
The checker accepts such a consumer only when it proves `e < N` at every inlined site (`range_fusable`, framework/SourcePipelineInlineRange.v):

- `N` must be bound to a slot of the pipeline's scaled-argument table: a slot holding `v * P`, where `v` is a public scalar with contract bound `0 <= v <= U`.
  A plain public scalar is the slot `v * 1`.
- The consumer's index scalars get affine facts `l <= z <= a * v + b` from their bindings (`v`, `s * v` for another scaled slot of `v`, an index literal) and from its constants, `addi`, `muli` by a constant, `divui` and `remui` by a positive constant, and its loop inductions (`range_sitesb`, analyses/samefusion/InlineRangeFacts.v).
- A site is accepted when its index fact has `a <= P` and `b < 0`, so `e < P * v = N` for every `v` in `[0, U]`.

The step records the slot facts it used as `value_premises` (`{"kind": "scaled-slot", "slot", "param", "stride", "upper"}`).
`program_inline_multi_check_sound` takes them as the premise `scaled_slots_hold`.
If any consumer is not provable, the session falls back to the guarded form for every consumer of the step.

In L2_3, `N = rows * 131072`, and every index that `stats` and `norm_pool` read is at most `131072 * rows - 1`, so both consumers are unguarded.
In L2_21 the consumers loop to a separate `groups` scalar, so the step stays guarded.

The fused stages still take `T` as an argument (their parameters are `A`'s followed by the consumer's), but no unguarded stage reads or writes it.
`s.drop_param("T")` then removes `T` from every stage that binds it, so the launch glue no longer allocates it (see [Dropping the intermediate](#dropping-the-intermediate)).
A guarded consumer still loads `T` in its else branch, so the drop is refused there.

The two-stage request `fuse([A, B], via="inline_producer")` takes the same path with one consumer: unguarded when the range check passes, guarded otherwise.

## Dropping the intermediate

```python
s = s.fuse(["normalize", "pool"], via="inline_producer", name="norm_pool")
s = s.fuse(["bias", "stats", "norm_pool"], via="inline_producer")
s = s.drop_param("z").drop_param("normalized")    # L2_3: frees both 1.07 GB intermediates
```

`drop_param(buffer)` keeps every stage id and body and removes the parameters bound to `buffer` (and their arguments).
The check `program_drop_param_check` (`core/ProgramDropParam.v`) requires the buffer to be internal, every stage that binds it to be replaced, no other stage to bind it, and the removed identities to occur nowhere in the body.
`program_drop_param_check_sound`: every serial outcome of the rewritten pipeline is byte-equal to an outcome of the original (`bitwise/v1`), with no premise.
The stages must be serial (unlowered); lower them after the drop.

## Trust

The pass adds no axiom, premise, hypothesis-policy entry, or specification change.
The decidable checks `guard_check`, `range_check` and `program_inline_multi_check` are proved sound against serial source semantics.
An unguarded consumer records the `scaled-slot` value premise (a contract bound and the launch glue's `v * P` slot); no new premise kind is introduced.
The two-stage request uses the existing `same_index` family.
The multi-consumer request dispatches through the worker arm `check_fuse_inline_multi` (`extract/public/rewrites.ml`) and exports `program_inline_multi_check` and `program_inline_multi_slots` in `extract/Export.v`, passing the pipeline's scaled-argument table to the checker.
`drop_param` dispatches through the worker arm `check_drop_param` and exports `program_drop_param_check`.

## Limits

- `mode="keep"` is refused (`invalid_mode`).
  The producer is never kept: list every consumer, and the step drops the producer (see [Several consumers](#several-consumers)).
- A producer that is not one flat loop, or a consumer that uses `T` other than by a load, is refused (`template_refused`).
- Each guarded site recomputes the producer. A consumer that reads a word many times recomputes it many times.

## Example: L2_3 `normalize -> pool`

```python
s = Session(p3 / "pipeline.mlir", contract, target="a100@v0", ...)
s = s.fuse(["normalize", "pool"], via="inline_producer", name="norm_pool")
s = s.lower("norm_pool", "loop.unroll_hint", at=[20, 3, 0], integers=[8])
s = s.lower("norm_pool", "loop.map_output_folds_tiled", at=[20], integers=[2048, 256, 64],
            strings=["static_launch"])
```

Then drop `bias` into both of its consumers:

```python
s = s.fuse(["bias", "stats", "norm_pool"], via="inline_producer")   # -> conv, bias_stats, bias_norm_pool, gelu
```
