---
name: kcert-verify-and-bench
description: >-
  Build, replay, verify, and benchmark KCert pipelines (`pipeline.py`,
  `bench.export.materialize`, `CompiledPipeline`, `scripts/merge_gate.py`).
  Use when checking `emission_assurance(stage)`, running GPU accuracy/guard checks,
  comparing KCert against PyTorch eager/`torch.compile`, or validating repo CI.
---

# Verifying & Benchmarking KCert Pipelines

## 1. Running Any Benchmark `pipeline.py`

Every benchmark under `bench/**/kcert/<target>/<config>/` contains three checked-in files: `source.mlir`, `contract.json`, and `pipeline.py`.

```python
import importlib.util
from pathlib import Path
from kcert.launch import CompiledPipeline

spec = importlib.util.spec_from_file_location("pipe", Path("bench/micro/transpose_f32/kcert/a100/default/pipeline.py"))
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

session = mod.run()
for st in session.stages():
    print(st.id, "assurance:", session.emission_assurance(st.id))  # proved / general / async-sync-proved
receipt = session.build(out_dir="outputs/verify/transpose_f32")
pipeline = CompiledPipeline.from_build(receipt.manifest_path)
```

To regenerate `source.mlir`, `contract.json`, and `pipeline.py` from `bench/export/`:
```bash
python3 -m bench.export.materialize --suite micro   # or quant, l1, l2, l3, all
# Optional: --write-recipe to also emit recipe.json (gitignored)
```

## 2. Launching Safely with Caller Checks & Poison Guards

Use `CompiledPipeline.prepare(buffers, scalars=None, *, cuda_graph=False, check_values=False)` to enforce structural caller contracts (null pointers, alignment, buffer sizes, contiguity, scratch non-overlap, scalar bounds):

```python
prepared = pipeline.prepare(
    buffers,              # mapping {param_name_or_index: tensor_or_device_buffer}
    scalars=scalars,      # optional mapping {param_name_or_index: int}
    cuda_graph=False,     # set True to capture/replay the stage sequence as a CUDA Graph
    check_values=True,    # scans caller value premises (finite-magnitude, no-subnormal)
)
prepared.launch()
```

For correctness verification against PyTorch:
- Check for NaN/Inf, read-only input immutability, and 256-byte poison guards around output allocations.
- Compare outputs against exact serial `source.mlir` (bitwise or proved bound) and against PyTorch (`allclose(atol=1e-4, rtol=1e-4)` for KernelBench).

## 3. Fair Benchmarking Against PyTorch (`Graph` vs `Events`)

Always report **both** timing scopes when comparing KCert against eager PyTorch and `torch.compile`:
- **CUDA Graph replay (`Graph`):** captures both KCert and `torch.compile` into CUDA Graphs to isolate pure GPU kernel compute time.
- **CUDA Events (`Events`):** times normal stream execution with `cudaEventRecord(start)` / `cudaEventRecord(stop)`, reflecting real CPU → GPU launch/dispatch overhead.

Match TF32 flags strictly:
- Strict FP32: `matmul.allow_tf32 = False`, `cudnn.allow_tf32 = False`.
- PyTorch default: `matmul.allow_tf32 = False`, `cudnn.allow_tf32 = True`.
- TF32 on: both `True`.

Never compare a TF32 KCert kernel against a strict FP32 baseline.

## 4. Repository Verification & Merge Gate

Before committing compiler, spec, or benchmark changes:

```bash
# Public hygiene (zero hostnames, UUIDs, local paths)
python3 ci/check_public_hygiene.py

# Documentation & MkDocs nav/link integrity
python3 docs/check_manual.py --site

# Full 10-phase compiler merge gate (requires pinned Rocq toolchain)
python3 -B scripts/merge_gate.py --with-freeze --jobs 16

# CPU test suites
CUDA_VISIBLE_DEVICES="" python3 -m unittest discover -s test/differential -p 'test_session_*.py'
CUDA_VISIBLE_DEVICES="" python3 -m unittest discover -s test/local
CUDA_VISIBLE_DEVICES="" python3 -m unittest discover -s test/session
```
