# Executable documentation examples

These scripts demonstrate the public `kcert.Session` and `kcert.launch` workflow.
Run them from the repository root with the pinned `mlir-opt` parser and `outputs/public/source_core` (or `outputs/public-native/source_core`) available.

| Script | What it checks | Benchmark fixture |
| --- | --- | --- |
| [quickstart.py](quickstart.py) | Integer operand swap, rejection immutability, parallelization, vectorization, recipe replay, five modeled counts, incremental build, and launch plan | [`bench/micro/compiler_m2/increment`](../../bench/micro/compiler_m2/increment) |
| [fp32.py](fp32.py) | FP32 addition, parallelization, vectorization, recipe replay, six modeled counts, incremental build, and launch plan | [`bench/micro/pointwise_fp32_add`](../../bench/micro/pointwise_fp32_add) |

## Modeled execution and CPU launch planning

```sh
python3 docs/examples/quickstart.py
python3 docs/examples/fp32.py
```

Each script writes emitted MLIR, replay recipes, and incremental build manifests under `outputs/docs/`.
Use `--output DIRECTORY` to select another location.

## Native execution

```sh
python3 docs/examples/quickstart.py --native --output outputs/docs/increment-native
python3 docs/examples/fp32.py --native --output outputs/docs/fp32-native
```

Passing `--native` compiles the built `.mlir` stage artifacts via `kcert.launch.CompiledPipeline.from_build` and executes them on an available CUDA device using the pinned NVVM toolchain (`ptxas`).
