# Benchmark Suites & Exporters

`bench/` is 100% Python and MLIR/JSON problem specifications organized by suite, backed by KCert's `kcert.Session` and `kcert.launch` pipeline.
Problem-specific Coq numerical and chain policy proofs live separately under `src/policies/`.

## Layout

| Path | Contents |
| --- | --- |
| [kernelbench/l1/](kernelbench/l1/) | KernelBench Level 1 problem specifications grouped by `conv/`, `gemm/`, `norm/`, `activation/`, and `pool_reduce/` |
| [kernelbench/l2/](kernelbench/l2/) | KernelBench Level 2 chain specifications (`common/`, `gemm/`, and problem modules `l2_*`) |
| [kernelbench/l3/](kernelbench/l3/) | KernelBench Level 3 model lowering library, stage recipes, and harnesses |
| [quant/](quant/) | Quantized kernel suites (`awq_dequantize`, `awq_gemv`, `bitnet_ternary`, `torque_awq`, `torque_gptq`, `torque_nf4`) |
| [micro/](micro/) | Microbenchmarks and foundational fixtures (`compiler_m2`, `pointwise_fp32_add`, `transpose_f32`, `elementwise_int32`, `fma_scalar`) |
| [export/](export/) | Unified exporters (`l1.py`, `l2.py`, `l3.py`, `quant.py`, `materialize.py`) lowering problem definitions to `kcert.program/v1` MLIR and materializing per-target/per-config pipelines |
| [common/](common/) | Unified benchmark runner ([runner.py](common/runner.py)), target/profile resolution ([target.py](common/target.py)), and correctness gating ([correctness.py](common/correctness.py)) |

## Materialized KCert Pipelines

Each benchmark problem folder contains materialized KCert artifacts organized per target (`a100` for `a100@v0`, `h100` for `h100@v0`) and per problem configuration under `kcert/<target>/<config>/`:

| File | Description |
| --- | --- |
| `source.mlir` | Input unoptimized `kcert.program/v1` MLIR module (`@main` orchestration + serial stage `gpu.func` bodies) |
| `contract.json` | Paired `kcert.program-contract/v1` caller contract (buffer roles, alignments, initialization, separations, scalar bounds, and v2 value premises) |
| `pipeline.py` | Standalone runnable Python `kcert.Session` pass schedule (`apply(session)` / `run()`) |

Replay records (`recipe.json`) and post-optimization MLIR (`optimized.mlir`) are regenerated deterministically on demand via `pipeline.py` or `Session.replay()` (pass `--write-recipe` / `--write-optimized` to `bench.export.materialize` if you want them written on disk; both are gitignored).

Regenerate any suite (or all suites) via:

```sh
python3 -m bench.export.materialize --suite <micro|quant|l1|l2|l3|all> --workers 24
```

Run any individual materialized pass schedule directly:

```sh
PYTHONPATH=. python3 bench/kernelbench/l2/gemm/kcert/a100/p9/pipeline.py
```

## Running Benchmarks via `kcert.Session`

Use `bench.common.runner.run_program` (or `python3 -m bench.common.runner`) to admit, lower, replay, build, and benchmark any exported `kcert.program/v1` workload:

```sh
python3 -m bench.common.runner --mlir path/to/program.mlir --contract path/to/contract.json --mode replay --json
```

## Target and Device Configuration

Runners resolve the target profile, physical GPU UUID, timing lock, and `-arch` flag from [bench/common/target.py](common/target.py).

| Variable | Selects | Default |
| --- | --- | --- |
| `KCERT_PROFILE` | Target profile in [runtime/target_profiles.json](../runtime/target_profiles.json) | `a100@v0` |
| `KCERT_BENCH_DEVICE` | `cuda-uuid:<hex>` of the benchmark GPU | Profile's bench device or sole `CUDA_VISIBLE_DEVICES` GPU |
| `KCERT_BENCH_LOCK` | Timing lock acquired around GPU phases | Profile's lock or per-device lock |
