# KernelBench full-domain FP32 LayerNorm

This package tracks [#239](https://github.com/ut-infraai/kcert/issues/239) in [campaign #234](https://github.com/ut-infraai/kcert/issues/234).
The pinned model normalizes FP32 input `[16,64,256,256]` over **all `(64,256,256)` dimensions**, giving 16 independent samples of 4,194,304 elements.
The input and output are each 256 MiB; gamma and beta each contain 4,194,304 FP32 values (16 MiB).
[problem.json](problem.json) pins upstream source, evaluator and MIT-license identities; [reference-state.json](reference-state.json) records the actual constructor defaults and state.
Epsilon is `1e-5`, population variance uses correction zero, and initial gamma/beta are one/zero.
The actual FP32 evaluator uses `atol=rtol=1e-4`, `equal_nan=False`.

## Current result

The registered five-stage shifted-moments pipeline in [shifted/](shifted/README.md) meets the #239 target.
At the original shape it beats warmed `torch.compile` by about 1.48× in queued device events, on two seeds.
It uses only registered passes, and its first-order numerical bound is checked at every element of each measured input.
The records below are the earlier intake and baseline checkpoint, kept unchanged.

### Intake checkpoint (historical)

This was an **intake and reference-baseline checkpoint**, with no accepted KDSL LayerNorm candidate or optimization claim.
Both small and original-capacity ordinary sources reject the missing `math.sqrt` primitive.
[Strict sqrt #250](https://github.com/ut-infraai/kcert/issues/250) contains a separate pointwise reproducer and shared semantic/admission obligations.
The naive ordered FP32 mean/variance algorithm also fails the fixed numerical criterion on a full-width constant input; [#243](https://github.com/ut-infraai/kcert/issues/243) tracks the source/reference and reduction-policy design needed before optimizing a valid source.

The [ordinary source](source.mlir) is intentionally retained as a diagnostic anchor, not presented as a successful translation.
Its [contract](contract.json) allows arbitrary initialized FP32 input/gamma/beta values and separate writable output.
[workload.py](workload.py) creates the exact full capacity with compact zero-active witness data; such a witness cannot establish native correctness or performance.

## Reproduce intake and numerical diagnostics

Build this checkout's own public compiler using the [existing toolchain workflow](../../../../../docs/REPRODUCTION_GUIDE.md).
On this host select `<toolchain>/hosts/a100-host/activate`, or explicitly select the corresponding host pins after generic activation.

```sh
. <toolchain>/hosts/a100-host/activate
make Makefile.coq
make -f Makefile.coq -j4 extract/Extraction.vo
python3 extract/build_public.py --backend native
python3 bench/problems/kernelbench_layernorm/intake.py \
  --output outputs/layernorm-239/intake
<workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_layernorm/cpu_diagnostic.py \
  --output outputs/layernorm-239/cpu-algorithm-diagnostic.json
```

The intake runner preserves real source/contract/witness hashes and actual diagnostics for small LayerNorm, exact original capacity, and pointwise sqrt.
Its add-instead-of-sqrt controls isolate the unsupported primitive while preserving caller conditions; they are explicitly invalid numerical controls and must never be benchmarked as candidates.
The CPU diagnostic uses the full original shape and normalization width. It compares a straightforward ordered FP32 mean/variance calculation with the actual pinned CPU model; it is separate from GPU performance and from admitted source execution.

## Reproduce actual PyTorch baselines

```sh
CUDA_VISIBLE_DEVICES=1 TORCHINDUCTOR_COMPILE_THREADS=2 \
  <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_layernorm/baseline.py \
  --output outputs/layernorm-239/baseline
```

This preserves the complete original workload and actual `Model.forward` behavior.
It streams every seeded `torch.rand` input value and computes every output independently with FP64 population mean/variance, epsilon and affine state.
All original-shape GPU outputs are checked in bounded chunks under the fixed criterion.
Every input and affine-parameter byte is hashed before/after to detect mutation.
Matched device-event intervals cover the complete resident eager/compiled operator; host latency is separate, and compilation, warmup, transfers and correctness checks are excluded.
All GPU phases acquire `/tmp/kcert-gpu.lock` and assert physical GPU 1's UUID.
No KDSL source, candidate, receipt or memory-safety result is implied by PyTorch baseline evidence.

The report retains actual rejection boundaries, numerical counterexample, full-shape baselines, remaining work and artifact identities.
