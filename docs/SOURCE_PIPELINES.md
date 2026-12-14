# Ordered source pipelines

Multi-stage pipelines are authored and verified directly through `kcert.Session` (see [Pipeline Session API](reference/pipeline-session.md)) using a `kcert.program/v1` MLIR module and `kcert.program-contract/v1` contract. Each stage uses registered exact passes or, in a [mixed-policy pipeline](#mixed-policy-pipelines), a declared numerical budget policy. The sealed core independently admits every stage, checks every graph rewrite and lowering, and checks launch shapes, argument types, and internal/public allocations.

```python
from kcert import Session
from kcert.launch import CompiledPipeline

s0 = Session(program_mlir, program_contract, target="a100@v0", allowed_policies=("exact",))
s1 = s0.lower("producer", "loop.parallelize", grid=2, block=8)
s2 = s1.lower("consumer", "loop.parallelize", grid=2, block=8)
recipe = s2.recipe()
replayed = Session.replay(program_mlir, program_contract, recipe)
assert replayed.candidate_identity == s2.candidate_identity
receipt = s2.build("outputs/pipeline")

with CompiledPipeline.from_build(receipt.manifest_path) as pipeline:
    pipeline.load()
    pipeline.launch(buffers={0: in_ptr, 1: out_ptr}, scalars={2: n})
```

*(Note: the earlier `SourcePipeline` / `Compiler` Python adapter described in historical notes below was consolidated into `kcert.Session` and `kcert.launch.CompiledPipeline`; the underlying Coq pipeline composition theorems remain the same.)*

`argument` selects a zero-based position in the shared caller's argument list;
`index` supplies an immutable index scalar. The shared caller owns the allocation
table, including workspace. Every global argument must be used and every reused
argument must have the same normalized type. The example's argument 1 is the
producer's output and the consumer's input. The complete runnable example is
[the integer increment/double case](../test/compiler/pipeline_cases.py).

All regions read by any stage must be initialized at setup. Initialize private
workspace once before resident timing; producer writes may change its values.
The checker rejects unreadied scratch, even when a preceding producer would
write it. This bounded interface does not infer new initialization from writes.
Every stage's original contract still enforces permissions, bounds, alignment,
separation and scalar ranges. Pipelines that mix integer and floating target
categories are rejected. Approximate stages are admitted only as declared
budget stages of a mixed pipeline (see below).

## Mixed-policy pipelines

A pipeline may mix exact stages with TF32 budget stages, that is, sessions
bound to `a100-tf32-mma/v1`. Each budget stage takes a third element
that declares the producer of every caller view it reads:

```python
pipeline = SourcePipeline([
    (depthwise, [{"argument": 0}, {"argument": 1}, {"argument": 2}, {"argument": 5}]),
    (pointwise, [{"argument": 2}, {"argument": 3}, {"argument": 4}, {"argument": 6}],
     {"producers": [{"stage": 0}, "caller", None, None]}),
], shared_caller)
```

`producers` has one entry per binding:

- `{"stage": k}`: the view is written by the last earlier stage `k` that binds
  the same pipeline argument, and stage `k` is exact;
- `"caller"`: no earlier stage binds the argument;
- `None`: not declared.

The TF32 recipe's input and weight views must be declared, and exact stages
declare nothing.

A budget stage is the Conv1d recipe, a split-TF32 GEMM (relation
`split-tf32-output-budget/v1`) or a bias-free 2D/3D TF32 convolution (relation
`tf32-conv-output-budget/v1`, stage theorem
`Tf32PipelineStage.tg_mixed_stage_sound`), whose input and weight views must be
declared. The weight pre-layout pipeline of
[the stride-1 transposed convolutions](../bench/problems/kernelbench_conv_transpose_common/prelayout.py)
declares its pre-laid weight as produced by an exact gather stage. The
[live-phase pipeline](../bench/problems/kernelbench_conv_transpose_common/livephase.py) adds an exact
stage after the budget stage: it interleaves the dense TF32 result into the output, so each output word is
either a budget-stage word, copied bitwise, or +0.

The sealed core's `mixed-pipeline-check` re-admits every stage under its
policy, replays it, and runs the exact pipeline check over all components.
It also computes the static TF32 premises, which are the plan selected by
native emission and its caller bound sites, and checks the producer
declarations. The answer has schema `kcert.mixed-source-pipeline/v1` and
lists every stage's declared relation:

- `bitwise/v1` for exact stages;
- `tf32-output-budget/v1` for TF32 stages, together with their device premises.

The core refuses the following:

- mismatched compilers, targets or pins;
- any other policy;
- a budget stage whose input is not produced by a declared stage
  (`declared: false`);
- forged payloads.

Pipelines whose stages are all exact use the unchanged `pipeline-check`
request, schema and identities.

The proofs are in three files:

- [SourceMixedPipeline.v](../src/framework/SourceMixedPipeline.v) defines a stage's
  declared result semantics and relation. `mixed_pipeline_chained` proves that
  every pipeline result chains each stage's relation to its own source run, on
  the memory that stage actually read. Every stage's contract (permissions,
  bounds, alignment, separation, scalar ranges) holds on that memory, and its
  result is an initialized extension of it, which is the caller-memory frame.
  An exact stage relates by byte equality, so `exact_mixed_chain_source`
  recovers the composed source run.
- [MixedSourcePipeline.v](../src/core/MixedSourcePipeline.v) is the extracted
  checker.
- [Tf32PipelineStage.v](../src/numerics/output/Tf32PipelineStage.v) proves the TF32
  stage and the checker:
  - The stage result is a maximal run of the TF32 machine. Its published words
    replace the output view's active words. Each word equals the source word,
    or lies within `tc_output_budget` of it, computed from the memory the stage
    read.
  - `source_mixed_pipeline_bound_check_sound` holds under the hypotheses
    `a100_mma_tf32_numerical_conformance native` and
    `mma_tf32_native_responds native`. Like `source_api_tf32_mma_refinement`,
    it uses the four reviewed floating-foundation axioms.
  - `source_mixed_pipeline_exact_prefix` shows that a budget stage after exact
    stages reads the composed exact source prefix, so its budget is relative
    to the exact intermediate.

The composition chains the stages' declared relations. It does not bound the
end-to-end error of a budget stage that is fed by another budget stage.
The real-valued end-to-end bound is
[PolicyTransport.v](../src/spec/numerics/PolicyTransport.v):
- `policy_budget_stage` turns a stage relation of this form, a budget against
  the stage's own source run on the memory it read, into an envelope carry;
- `policy_chain_error` composes the carries of any mix of exact and budget
  stages;
- [Tf32ConvExact.v](../src/analyses/numerics/Tf32ConvExact.v) restates the TF32
  convolution relation against the exact real convolution.

[The KernelBench L2-001 / L2-031 package](../bench/problems/kernelbench_l2_conv_epilogue/README.md)
applies them end to end.
Hardware- and software-profile arithmetic stages are exact stages of the
profile semantics of the configured target model. Their native coupling stays
the separate theorem with `a100_fp32_approx_instructions_conformance`. The
dot-budget policies (`fp16-rounded-dot/v1`, `fp32-rounded-dot/v1`,
`a100-mma-fp16/v1`) are not yet composable.

A budget stage's native words need not equal the modeled exact words.
`runtime.launch.pipeline` therefore refuses a mixed pipeline unless the caller
gives an explicit comparator of the declared relations
(`runtime.launch.pipeline.check`). See
[the KernelBench L1-086 package](../bench/problems/kernelbench_depthwise_separable_conv2d/pipeline.py)
for an example.

[InitializedCallerTransport.v](../src/analyses/memory/InitializedCallerTransport.v)
proves that completed source execution preserves initialized-memory headers and
transports subsequent input contracts over changed values.
[SourcePipeline.v](../src/framework/SourcePipeline.v) proves that every accepted
pipeline completes and that every candidate outcome is an outcome of the
ordered original sources over the complete caller memory. These are universal
modeled guarantees. Parser, extraction, backend, ABI, CUDA driver and device
correspondence remain external premises.

Replay binds stage order, argument maps, sources, contracts, schedules, compiler
and pins. Build receipts additionally bind every ordinary component receipt and
its verified cubin. The native launcher snapshots caller data, allocates shared
buffers once, checks their actual device addresses through the sealed core,
loads verified cubins, and executes stages in order on one stream. Complete
initialized-byte and guard comparisons precede timing. `measure` accepts an
explicit independent comparator for allocations too large for modeled execution,
and compares again after event timing.

Run `make source-pipeline-regression` for extracted checker, refusal and replay
tests. On the pinned CUDA toolchain, run:

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 test/local/check_source_pipeline_native.py \
  --output outputs/source-pipeline/native
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 test/local/check_source_pipeline_native.py \
  --packet --pointer-residue 4 --output outputs/source-pipeline/fallback
```

The native test reuses the same checker for integer wraparound and GPTQ
[ordered partial/reduction bodies](../bench/problems/torque_gptq/chain.py), with
full observations, odd column counts, multiple tiles and a rounding-sensitive
finite oracle.

Raw INT4 stages also use [checked exact dequantization FMA lowering](EXACT_INT4_FMA.md)
when source precision permits it. This native optimization preserves the original
serial multiply/add and the pipeline's exact source contract.
