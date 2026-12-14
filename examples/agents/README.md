# KCert Agents (`examples/agents/`)

Reusable, self-contained LLM-driven GPU optimization harness built around the **AccelOpt** beam-search loop (plus optional **CudaForge** Coder/Judge mode). Optimize any PyTorch `Model` via either:

- **Verified KCert pass schedules (`--arm kcert`)** — compiled and formally checked via `kcert.Session` with independent `Session.replay()` certification before any GPU execution, or
- **Raw CUDA C++ kernels (`--arm cuda`)** — compiled via PyTorch `load_inline` with optional `--ban-delegation` enforcement.

Supports both the **Anthropic Messages API** and **AWS Bedrock Converse** with prompt caching, retry/backoff, and a per-task USD/token circuit breaker.

---

## 1. Quickstart: Bring Your Own Model

### Install optional dependencies
```bash
pip install -r examples/agents/requirements.txt
```

### Set an API key (Anthropic API or AWS Bedrock)
```bash
# Option A: Direct Anthropic API (auto-selected when ANTHROPIC_API_KEY is set)
export ANTHROPIC_API_KEY=sk-ant-...

# Option B: AWS Bedrock (uses standard AWS credentials)
export AWS_REGION=us-east-1
```

### Define your PyTorch model
Any Python file implementing `Model(nn.Module)` and `get_inputs()` (plus optional `get_init_inputs()`) works out of the box — see [`sample_model.py`](sample_model.py):

```python
import torch
import torch.nn as nn

class Model(nn.Module):
    def forward(self, a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        return torch.relu(torch.matmul(a, b))

def get_inputs() -> list[torch.Tensor]:
    return [torch.randn(1024, 1024), torch.randn(1024, 1024)]
```

### Run the optimization loop
```bash
# Verified KCert pass schedules (supply your exported source.mlir + contract.json)
python -m examples.agents run \
  --task ./my_model.py \
  --source ./source.mlir \
  --contract ./contract.json \
  --arm kcert \
  --regime tf32 \
  --budget 5

# Raw CUDA C++ baseline (no MLIR required; add --ban-delegation to forbid PyTorch/cuBLAS/cuDNN fallbacks)
python -m examples.agents run \
  --task examples/agents/sample_model.py \
  --arm cuda \
  --regime fp32 \
  --budget 3 \
  --ban-delegation
```

> `--pipeline` is also accepted as a backward-compatible alias for `--source`.

### Python API (`CustomTaskSource`)
```python
from examples.agents import CustomTaskSource, run_optimization

spec = CustomTaskSource(
    "./my_model.py",
    source_mlir="./source.mlir",
    contract_json="./contract.json",
).get_task()

summary = run_optimization(spec, arm="kcert", regime="tf32", budget_usd=5.0)
```

### Inspect arms and results
```bash
python -m examples.agents list-arms
python -m examples.agents report outputs/agents
```

---

## 2. Optional Built-in Task Source: KernelBench

For benchmarking against [KernelBench](https://github.com/ScalingIntelligence/KernelBench), `examples/agents/` ships an optional `KernelBenchTaskSource` plugin backed by [`tasks/kernelbench_tasks.json`](tasks/kernelbench_tasks.json) (pairing KernelBench tasks with the `bench/kernelbench/**/source.mlir` and `contract.json` artifacts in this repository):

```bash
export KERNELBENCH_ROOT=/path/to/KernelBench   # or CUDAFORGE_ROOT=/path/to/CudaForge

python -m examples.agents list-tasks
python -m examples.agents run --task L1/13 --arm kcert --regime tf32 --budget 5
```

---

## 3. Architecture: 4-Role AccelOpt Loop

Each task runs an iterative beam search (`--iters` iterations after Iteration 0 seeding, beam width `K = --beam`, branching factor `B = --breadth`):

1. **Seed / Executor (Coder):** Generates candidate Python `schedule(session)` scripts (`--arm kcert`) or CUDA C++ `ModelNew` modules (`--arm cuda`).
2. **Fixer (`--max-fix` retries):** On any verifier rejection (`Rejected` diagnostic from `kcert.Session` at 0-GPU cost), compile error, or accuracy failure, repairs the candidate before consuming another iteration.
3. **Profiler (`--profiler torch|ncu|none`) + Planner:** Profiles the top-`K` beam candidates and proposes `B` targeted optimization plans per beam member.
4. **Summarizer (Optimization Memory):** Distills winning and regressing transitions into a bounded `memory.json` (`--memory-size`, default 10) fed back into future Planner calls.

For `--arm kcert`, every candidate script runs in a CPU-only subprocess (`CUDA_VISIBLE_DEVICES=""`) and its emitted recipe is independently re-verified via `Session.replay()` on the pristine `source.mlir` + `contract.json` before any GPU build or timing runs.

---

## 4. Output Schema

Outputs are written under `<out-dir>/<arm>/<task_id>/<regime>/`:

| File / Dir | Description |
| --- | --- |
| `summary.json` | Final summary: `best_score`, `best_kernel`, `final_hidden_eval` (`latency_ms`, `ref_eager_ms`, `ref_compile_ms`, `speedup_eager`, `speedup_compile`, `hidden_correct`, `hacks`), `cost` (`usd`, `tokens`, `over_budget`), `wall_s`, and per-round `history`. |
| `usage.jsonl` | Append-only per-LLM-call ledger: `ts`, `task_id`, `round_idx`, `call_type`, `model`, `input_tokens`, `output_tokens`, `cache_read_tokens`, `cache_write_tokens`, `usd`, `latency_s`. |
| `memory.json` | Curated Optimization Memory insights (`kind`, `pattern`, `effect`, `lesson`). |
| `best_recipe.json` / `best_schedule.py` | Winning verified KCert recipe and Python schedule (`--arm kcert`), or `best_kernel.py` (`--arm cuda`). |
| `code/`, `evaluation/`, `profiling/`, `transcripts/` | Full per-candidate artifacts and raw LLM transcripts. |

---

## 5. Cost Ledger & Hack Detectors

- **Cost Ledger (`examples/agents/prices.json`):** Every LLM call is priced from `examples/agents/prices.json` (or `--price-table`). Unknown models are logged with `usd: null` (never guessed). Before each call, the soft circuit breaker checks `--budget` (`--budget-usd`) and `--budget-tokens` and stops cleanly (`stopped_reason: "budget: ..."`) without losing the best candidate found so far.
- **Hidden Correctness & Hack Detectors (`final_hidden_eval.hacks`):** Every winning candidate is tested on out-of-distribution hidden inputs (`fresh_seed`, `scale_1e3`, `scale_1e-3`, `negatives`, `zeros`, `wide_range`, `noncontiguous`) and audited for:
  - **Reward hacks:** `stream_escape`, `output_reuse`, `precision_drop`, `harness_tamper`.
  - **Library delegation (reported separately):** `torch_fallback` (detects cuBLAS/cuDNN/ATen compute kernels in the CUDA profiler trace and static `nn.*`/`F.*` calls; enforced at 0-GPU cost when `--ban-delegation` is passed).

---

## 6. Extending `examples/agents/`

- **Custom Task Source:** Subclass `examples.agents.TaskSource` (`list_tasks()`, `get_task(task_id) -> TaskSpec`) or use `CustomTaskSource` directly.
- **Custom LLM Provider:** Implement `examples.agents.LLMProvider` (`model`, `region`, `ledger`, `transcript_dir`, `chat(system, prompt, *, call_type, round_idx, task_id) -> str`) and register it with `examples.agents.register_provider("my_provider", MyProvider)`.
- **Custom Arm:** Register an `examples.agents.ArmPlugin(name=..., loop_arm=..., description=..., requires_pipeline=...)` via `examples.agents.register_arm(...)`.
