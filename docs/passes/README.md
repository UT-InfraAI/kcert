# KCert Pass Reference (`docs/passes/`)

Standalone PyTorch/MLIR-style reference documentation for every public KCert pass, graph rewrite (`expand`, `fuse`), and certified subgraph lowering.

## Structure
Each file `<public_name>.md` starts with YAML frontmatter:
```yaml
---
name: contraction.ordered_fp32_tiles
kind: pass          # pass | expand | fuse | subgraph
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---
```
Followed by: **Signature**, **Summary**, **Parameters & Admissibility Constraints**, **Returns**, **Input -> Output IR**, **Notes**, and **Raises**.

## Building a Filtered Reference Manual
Use [`build_reference.py`](build_reference.py) to concatenate only the passes applicable to a given `(target, allowed_policies, dtypes)`:
```bash
python3 docs/passes/build_reference.py \
  --target a100@v0 \
  --policies exact,a100-tf32-mma/v1,tf32-rna/v1 \
  --dtypes fp32,tf32 \
  --stats
```

## Runtime Launch Options (`kcert/launch.py`)
After `session.build(build_dir)` emits the verified stage cubins and `manifest.json`, `CompiledPipeline.prepare(buffers, scalars, cuda_graph=...)` supports:
- **`cuda_graph: bool = False`** — When `True` (and no stage uses cooperative grid launch), lazily captures all stage launches into a CUDA Graph on the first `launch()` call and replays them via `cuGraphLaunch`. Because it replays the exact same verified cubin launches in the exact same order on static bound pointers, it has zero effect on formal verification while eliminating per-stage CPU launch overhead on multi-stage pipelines.
