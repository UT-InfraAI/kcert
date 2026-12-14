# Pass pipelines

This guide follows one compiler session from intake to a native binary, then shows how to chain several kernels into one checked pipeline.
You will learn what each session request does, what a replay record binds, and how mixed exact and TF32 stages compose.

## One session, step by step

A `kcert.Session` keeps two things:

- the **problem**: the source MLIR, caller contract, witness, target profile, allowed numerical policies, and compiler identity; it never changes;
- the **candidate**: the current stages, schedules, launches, cumulative refinements, and generation; each accepted transform returns a new immutable `Session` with `generation + 1`.

Generation zero is the admitted source.
Each accepted pass or graph rewrite increments the generation.
For the [quickstart](../get-started/quickstart.md) increment kernel, the sequence is:

| Generation | Program | Launch |
| --- | --- | --- |
| 0 | Original serial increment | One block, one thread |
| 1 | Addition operands exchanged | One block, one thread |
| 2 | Grid-stride increment | Two blocks, eight threads each |
| 3 | Width-four grouped increment and scalar tail | Two blocks, eight threads each |

Every generation is related to the original source under the original contract.

### Intake

`Session(...)` normalizes the MLIR text with the pinned parser and converter.
The extracted checker decodes the module, checks that the contract is satisfiable, and builds total source admission for every stage.
Because `Session` is immutable, every derived session shares the same verified problem identity and compiler hash.

### Pass requests

A `lower(...)` call names the stage (or stage slice), pass or subgraph family, optional site (`at=`), and typed parameters:

```python
s1 = s0.lower("increment", "loop.parallelize", at=[3], grid=2, block=8)
assert s1.generation == 1
```

The pass checks its premises and returns a derived `Session`.
If the pass refuses, it raises `Rejected` and leaves `s0` untouched so you can try another candidate.

### Emission and replay

`emit_one(stage)` / `emit()` return the emitted MLIR, and `recipe()` returns a self-contained `kcert.recipe/v1` record.
The recipe binds `problem_identity`, `compiler_sha256`, `pins_sha256`, `target`, `allowed_policies`, any synthesized candidate blobs, and the ordered transform steps.

```python
emission = s1.emit_one("increment")
recipe = s1.recipe()
replayed = Session.replay(source, contract, recipe, witness=witness, device="docs-a100-test")
assert replayed.candidate_identity == s1.candidate_identity
assert replayed.emit_one("increment") == emission
```

Replay re-admits the source and re-checks every recorded step in a fresh session.
If you edit emitted MLIR by hand, the result is outside the recorded construction.
To get a different candidate, apply another registered rewrite or pass.

### Build and launch

`s.build(out_dir)` emits verified `.mlir` artifacts and writes `manifest.json` (`kcert.build-receipt/v1`), reusing content-addressed stage artifacts when `cache_dir` is provided.
`kcert.launch.CompiledPipeline.from_build(receipt.manifest_path)` lowers the emitted MLIR through NVVM and LLVM to PTX and cubins, allocates the persistent scratch arena on `.load()`, validates structural caller-contract obligations in `.prepare()`, and launches the stages on the GPU.

## Chain several kernels

A single `kcert.program/v1` MLIR module composes multiple stages inside `func.func @pipeline`, with internal `memref.alloc()` scratch buffers and ordered `func.call @stage(...) {kcert.stage = "..."}` calls:

```python
from kcert import Session
from kcert.launch import CompiledPipeline

s0 = Session(program_mlir, program_contract, target="a100@v0", allowed_policies=("exact",))
s1 = s0.fuse(["producer", "consumer"], via="same_index", name="fused")
s2 = s1.lower("fused", "loop.parallelize", grid=2, block=8)
recipe = s2.recipe()
replayed = Session.replay(program_mlir, program_contract, recipe)
assert replayed.candidate_identity == s2.candidate_identity

receipt = s2.build("outputs/pipeline")
with CompiledPipeline.from_build(receipt.manifest_path) as pipeline:
    pipeline.load()
    pipeline.launch(buffers={0: in_ptr, 1: out_ptr}, scalars={2: n})
```

Each stage can be reordered (`reorder`), pruned when dead (`prune_dead`), fused (`fuse`), expanded 1→K (`expand`), or lowered via 1→1 passes or K→M subgraph families (`lower`).
See [Pipeline Session API](../reference/pipeline-session.md) for the full `kcert.program/v1` syntax and contract schema.

The sealed checker admits every stage, derives per-stage contracts from the program contract, and checks every rewrite, lowering, launch shape, and emission.
A proof shows that every accepted pipeline completes and that every candidate outcome refines the ordered original sources.

!!! warning "Initialize everything that any stage reads"
    Internal `memref.alloc()` buffers are zero-initialized once at pipeline setup and are unobservable outside `@pipeline`.
    For public input buffers, every region read by any stage must be covered by the program contract's initialization clauses.

### Mixed exact and TF32 stages

A `Session` can mix exact stages with budgeted TF32, FP16, or approximate-math stages by listing the permitted policies in `allowed_policies`:

```python
s0 = Session(
    program_mlir,
    program_contract,
    target="a100@v0",
    allowed_policies=("exact", "a100-tf32-mma/v1"),
)
s1 = s0.lower("depthwise", "conv.depthwise_nhwc")
s2 = s1.lower("pointwise", "contraction.tf32_mma_gemm", policy="a100-tf32-mma/v1")
print(s2.summary())
```

`s2.summary()` reports `public_relation` (`"bitwise-outside-internal/v1"` or `"mixed-budget/v1"`), the per-stage `relation` and `producers`, and the union of required `device_premises`.

The composition chains each stage's relation to its own source run.
A budget stage after exact stages has its budget relative to the exact intermediate.
A budget stage fed by another budget stage needs a separate end-to-end error bound, which the project states in real-valued form.

## Where to keep results

| What | Where |
| --- | --- |
| Generated MLIR, receipts, binaries, logs and raw samples | `outputs/<experiment>/` (not committed) |
| Source, contract, witness, plans and summarized results | `bench/<suite>/<kernel>/` |
| Live benchmark summaries and raw JSON records | `docs/results/` |

## Further reading

- [Python API and CLI](../reference/api.md)
- [Tensor cores and GEMM](tensor-cores.md): the TF32 stages that pipelines use.
- [Benchmarking methodology](benchmarking.md)
- Maintainer guides:
  [source compiler workflow](https://github.com/ut-infraai/kcert/blob/main/docs/SOURCE_COMPILER_WORKFLOW.md) and
  [source pipelines](https://github.com/ut-infraai/kcert/blob/main/docs/SOURCE_PIPELINES.md).
