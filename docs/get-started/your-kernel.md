# Bring your own kernel

This guide explains how to give KCert your own kernel.
You will make a kernel package, write its caller contract, apply passes, save a replay record, and build and check the result on a GPU.
Do the [quickstart](quickstart.md) first.

## What KCert needs from you

KCert does not start from CUDA or PyTorch code.
It starts from three files:

| File | Content |
| --- | --- |
| `source.mlir` | A simple serial kernel in MLIR (`gpu`, `scf`, `arith` and `memref` dialects). This program is the specification. |
| `contract.json` | The conditions that every caller satisfies: scalar bounds, buffer permissions, initialization, alignment and separation. |
| `witness.json` | One concrete caller that satisfies the contract. It shows that the contract is not empty. |

KCert admits the source, and you apply registered passes to make it fast.
Each accepted candidate has a proof that it preserves the behavior of the source for every permitted caller.
You do not write proofs to use existing passes.

## 1. Make a package

Put the package under `bench/problems/<kernel>/`:

```text
bench/problems/<kernel>/
  README.md
  source.mlir
  contract.json
  witness.json
  callers/
  optimizations/
    <experiment>/
      PLAN.md
      DECISIONS.md
      REPORT.md
      experiment.py
```

| File or directory | Content |
| --- | --- |
| `README.md` | Workload origin, computation, shapes, numerical requirements and reproduction commands |
| `callers/` | Small edge cases, and native comparison data or generators |
| `PLAN.md` | Hypothesis, candidates, checks, timing scope and completion criteria |
| `DECISIONS.md` | Measurements, rejections and the reasons for each choice |
| `REPORT.md` | Selected result, exact revision, validation scope, timings and limitations |
| `experiment.py` | A client that uses the public compiler and the native workflow |

Copy the structure of a current package:

- [`compiler_m2/increment`](https://github.com/ut-infraai/kcert/tree/main/bench/micro/compiler_m2/increment): the integer quickstart kernel.
- [`pointwise_fp32_add`](https://github.com/ut-infraai/kcert/tree/main/bench/micro/pointwise_fp32_add): FP32 arithmetic.
- [`transpose_f32`](https://github.com/ut-infraai/kcert/tree/main/bench/micro/transpose_f32): nested loops and exact storage copies, with a complete [suite](https://github.com/ut-infraai/kcert/blob/main/bench/micro/transpose_f32/suite.py).
- The `kernelbench_*` and `kernelbench_l2_*` packages: ports of the KernelBench Level 1 and Level 2 problems.

The [bench index](https://github.com/ut-infraai/kcert/blob/main/bench/README.md) lists the packages and their status.

## 2. Write the source

Write the simplest serial program that states the computation precisely.
Do not optimize it. The passes do that.

- Use static rank-one views. For multidimensional data, use linearized indices such as `row * width + column`.
- Use a runtime count argument for the active size, and a static capacity for the view.
- Nested serial loops are supported.
- The source decides the integer and floating-point semantics.

Keep the source fixed while you compare candidates.

## 3. Write the contract and the witness

The contract describes callers, not results.
Put these conditions in it:

- the range of each scalar argument;
- for each buffer: readable, writable, alignment and the initialized byte ranges;
- which buffers must be in separate allocations.

This is the contract of the increment kernel:

```json
{
  "schema": "kcert.source-contract/v1",
  "scalars": [{"argument": 2, "lower": 0, "upper": 4}],
  "buffers": [
    {"argument": 0, "alignment": 4, "readable": true, "writable": false,
     "initialized": [{"start": ["view_offset", 0], "length": ["constant", 16]}]},
    {"argument": 1, "alignment": 4, "readable": false, "writable": true,
     "initialized": []}
  ],
  "separations": [[0, 1]]
}
```

The witness gives the argument values and the bytes of each allocation.
[Caller contracts](../concepts/contracts.md) describes every field.

!!! tip "A contract that is too weak"
    If the contract permits callers that the source cannot handle, admission rejects the source.
    For example, a missing initialization range makes a load undefined.
    Read the rejection diagnostic, then make the contract state what your real callers guarantee.

## 4. Explore with the compiler

Start a modeled session and inspect the registered passes and stages:

```python
import json
from pathlib import Path
from kcert import Session

package = Path("bench/problems/<kernel>")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
s0 = Session(source, contract, witness=witness, target="a100@v0", device="docs-a100-test")
print(s0.registry())
print(s0.stages())
```

Apply passes to produce new immutable sessions:

```python
s1 = s0.lower("increment", "loop.parallelize", at=[3], grid=2, block=8)
s2 = s1.lower("increment", "loop.vectorize", at=[10], width=4)
```

These stage names and paths are for the increment kernel.
Use the stage names and paths (or `{kcert.id = "..."}` labels) of your own program, and inspect `s.mlir()` or `s.emit_one(stage)` after each pass because a rewrite can move instructions.
Each pass checks its own premises when you apply it.
If a pass rejects a request, read the [pass catalogue](../reference/passes.md) for the fragment that it accepts.

## 5. Save a candidate

```python
run = Path("outputs/my-kernel")
run.mkdir(parents=True, exist_ok=True)
emission = s2.emit_one("increment")
recipe = s2.recipe()
(run / "candidate.mlir").write_bytes(emission)
(run / "recipe.json").write_text(json.dumps(recipe, indent=2) + "\n")
replayed = Session.replay(source, contract, recipe, witness=witness, device="docs-a100-test")
assert replayed.candidate_identity == s2.candidate_identity
assert replayed.emit_one("increment") == emission
```

Replay checks the admission and each pass again.
After you rebuild the compiler, make new sessions and new recipes.

## 6. Build and check on a GPU

Build the lowered session and launch it through `kcert.launch`:

```python
from kcert.launch import CompiledPipeline, prepare_launch_plan

receipt = s2.build(Path("outputs/my-kernel/native"))
launch_plan = prepare_launch_plan(receipt.manifest_path)

with CompiledPipeline.from_build(receipt.manifest_path) as pipeline:
    pipeline.load()
    pipeline.launch(
        buffers={0: input_dev_ptr, 1: output_dev_ptr},
        scalars={2: n},
    )
```

See [`docs/examples/quickstart.py`](https://github.com/ut-infraai/kcert/blob/main/docs/examples/quickstart.py) for a complete runnable native execution harness that allocates device buffers, launches the compiled pipeline, and compares GPU outputs against `s0.execute(caller, original=True)`.
Use `target="h100@v0"` for Hopper GPUs (`H100` / `GH200`) or `target="a100@v0"` for Ampere (`A100`).

`CompiledPipeline.prepare()` validates structural caller-contract obligations (alignment, sizes, contiguity, separations, scalar bounds) before launch; pass `check_values=True` to also scan value premises.
For FP32 results, use the NaN-class observation rules described in [Your first FP32 kernel](fp32.md#nans-on-a-real-gpu).

Check these cases before you measure performance:

- zero count, one element, full groups, scalar tails and the maximum count;
- unchanged inputs, inactive outputs and allocation tails;
- actual pointer alignment residues;
- numerical edge values.

For large buffers, use compact initialization and an explicit native comparator.
[Benchmarking methodology](../guides/benchmarking.md) explains how to measure and compare with PyTorch.

## 7. Report a result

State these items in your `REPORT.md`:

- the source and contract identities, and the compiler revision;
- the device, the passes, the launch configuration and the binary receipt;
- separate admission, build, validation and timing costs;
- the timing scope and its definition;
- the rejected candidates and the capabilities that are not supported.

## When a pass is missing

If admission or a pass rejects a feature that your kernel needs, keep the smallest source that shows the rejection and its diagnostic.
A new capability is a shared extension to the compiler, with its own proof.
[Contributing and citing](../project/contributing.md) explains how to request or develop one.

## Next steps

- [Caller contracts](../concepts/contracts.md): all contract fields.
- [Pass catalogue](../reference/passes.md): the passes and their accepted fragments.
- [Python API and CLI](../reference/api.md): the exact API fields and limits.
- [Benchmarking methodology](../guides/benchmarking.md): timing scopes and baselines.
