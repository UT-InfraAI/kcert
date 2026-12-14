"""Pluggable hardware profiler (`ncu`, `torch`, or `none`) for agent optimization loops.

    profile(task, candidate, regime, backend) -> str     backend in {"ncu", "torch", "none"}

The returned text is what the Judge/Planner sees. Backends:

- ``none``: an empty-profile marker.
- ``torch``: a ``torch.profiler`` CUDA kernel summary (name, launches, total and mean time, stream). No sudo needed.
- ``ncu``: Nsight Compute with the metric set of CudaForge (MIT, OptimAI-Lab/CudaForge ``run_ncu.py``), output as
  JSON ``{kernel: {metric: value}}`` like CudaForge's ``metrics_to_prompt``. ``ncu`` is detected at runtime. When it is
  missing or refused (for example ``ERR_NVGPUCTRPERM`` without admin rights), the result starts with a
  ``[profiler fallback: ...]`` line and continues with the torch summary.

The candidate runs in a spawned worker (``harness.py --worker``) under the GPU lock; ``ncu`` wraps that worker.

CLI: ``python -m examples.agents.profiler --task ID --kind cuda_src --path F --regime fp32 --profiler torch``
"""
from __future__ import annotations

import csv
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

# CudaForge run_ncu.py METRICS (MIT License, Copyright (c) 2025 Zijian Zhang).
NCU_METRICS = [
    "sm__cycles_active.avg",
    "sm__warps_active.avg.pct_of_peak_sustained_active",
    "launch__occupancy_limit_blocks",
    "launch__occupancy_limit_registers",
    "launch__occupancy_limit_shared_mem",
    "launch__registers_per_thread",
    "sm__inst_executed.sum",
    "sm__inst_executed_pipe_fp32.avg.pct_of_peak_sustained_active",
    "sm__inst_executed_pipe_tensor.avg.pct_of_peak_sustained_active",
    "dram__bytes_read.sum",
    "dram__bytes_write.sum",
    "dram__throughput.avg.pct_of_peak_sustained_elapsed",
    "dram__bytes.sum.per_second",
    "gpu__dram_throughput.avg.pct_of_peak_sustained_elapsed",
    "l1tex__t_sector_hit_rate.pct",
    "l1tex__throughput.avg.pct_of_peak_sustained_active",
    "lts__t_sector_hit_rate.pct",
    "lts__throughput.avg.pct_of_peak_sustained_active",
    "smsp__warp_issue_stalled_memory_dependency_per_warp_active.pct",
    "smsp__warp_issue_stalled_short_scoreboard_per_warp_active.pct",
    "smsp__warp_issue_stalled_long_scoreboard_per_warp_active.pct",
    "smsp__warp_issue_stalled_barrier_per_warp_active.pct",
    "smsp__warp_issue_stalled_branch_resolving_per_warp_active.pct",
    "smsp__sass_average_branch_targets_threads_uniform.pct",
]
BACKENDS = ("ncu", "torch", "none")


def find_ncu() -> str | None:
    """Path of the `ncu` binary, or None. `KCERT_EVAL_NCU` overrides ('' or a missing path disables it)."""
    override = os.environ.get("KCERT_EVAL_NCU")
    if override is not None:
        return override if override and Path(override).exists() else None
    found = shutil.which("ncu")
    if found:
        return found
    for cand in sorted(Path("/usr/local").glob("cuda*/bin/ncu"), reverse=True):
        return str(cand)
    return None


# ---------------------------------------------------------------------------------------------- torch trace

def trace_kernels(call, *, repeats: int = 1) -> tuple[list[dict], int | None]:
    """Run `call()` under torch.profiler; return the CUDA kernels it launched and the default-stream id.

    Each kernel is `{"name", "stream", "dur_us"}`. The default stream's profiler id is learnt from a marker op that is
    launched on torch's current (default) stream first; a kernel on any other stream is a side-stream launch."""
    import torch
    from torch.profiler import ProfilerActivity, profile

    torch.cuda.synchronize()
    with tempfile.TemporaryDirectory() as tmp:
        trace = Path(tmp) / "trace.json"
        with profile(activities=[ProfilerActivity.CUDA, ProfilerActivity.CPU]) as prof:
            marker = torch.empty(8, device="cuda")
            marker.add_(1.0)
            torch.cuda.synchronize()
            for _ in range(repeats):
                call()
            torch.cuda.synchronize()
        prof.export_chrome_trace(str(trace))
        data = json.loads(trace.read_text())
    events = [e for e in data.get("traceEvents", []) if e.get("cat") == "kernel"]
    events.sort(key=lambda e: e.get("ts", 0))
    kernels = [{"name": e.get("name", "?"), "stream": (e.get("args") or {}).get("stream"),
                "dur_us": float(e.get("dur", 0.0))} for e in events]
    default_stream = kernels[0]["stream"] if kernels else None
    return kernels[1:], default_stream


def torch_summary(call, *, repeats: int = 3) -> str:
    kernels, default_stream = trace_kernels(call, repeats=repeats)
    if not kernels:
        return "torch profiler: no CUDA kernels were recorded"
    agg: dict[tuple[str, object], list[float]] = {}
    for k in kernels:
        agg.setdefault((k["name"], k["stream"]), []).append(k["dur_us"])
    total = sum(sum(v) for v in agg.values()) or 1.0
    lines = [f"torch profiler CUDA kernel summary ({repeats} launches of the candidate; default stream id {default_stream})",
             f"{'kernel':<72} {'stream':>6} {'calls':>5} {'total_us':>10} {'mean_us':>9} {'pct':>6}"]
    for (name, stream), durs in sorted(agg.items(), key=lambda kv: -sum(kv[1])):
        lines.append(f"{name[:72]:<72} {str(stream):>6} {len(durs):>5} {sum(durs):>10.1f} "
                     f"{sum(durs) / len(durs):>9.2f} {100 * sum(durs) / total:>5.1f}%")
    return "\n".join(lines)


# --------------------------------------------------------------------------------------------------- ncu

def parse_ncu_csv(text: str) -> dict:
    """Parse `ncu --csv --page=raw` output into {kernel_name: {metric: value}} (list when a kernel repeats)."""
    rows = [ln for ln in text.splitlines() if ln.strip() and not ln.startswith("==")]
    if len(rows) < 2:
        return {}
    reader = list(csv.reader(io.StringIO("\n".join(rows))))
    header = reader[0]
    if "Kernel Name" not in header:
        return {}
    kcol = header.index("Kernel Name")
    out: dict = {}
    for row in reader[1:]:
        if len(row) != len(header) or row[kcol] == "":
            continue  # the units row, or a malformed row
        rec = {}
        for name in NCU_METRICS:
            if name in header:
                raw = row[header.index(name)].replace(",", "").replace("%", "")
                try:
                    rec[name] = round(float(raw), 3)
                except ValueError:
                    rec[name] = raw or None
        key = row[kcol]
        if key in out:
            out[key] = out[key] if isinstance(out[key], list) else [out[key]]
            out[key].append(rec)
        else:
            out[key] = rec
    return out


def ncu_summary(worker_cmd: list[str], env: dict, timeout_s: float) -> tuple[str | None, str]:
    """Run the worker under ncu. Returns (summary or None, reason when None)."""
    ncu = find_ncu()
    if ncu is None:
        return None, "ncu not found on PATH or under /usr/local/cuda*/bin"
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "ncu.csv"
        cmd = [ncu, "--csv", "--page=raw", "--kernel-name-base=demangled", "--target-processes=all",
               "--replay-mode=kernel", "--profile-from-start=off", f"--log-file={log}",
               f"--metrics={','.join(NCU_METRICS)}", "--launch-count=20", *worker_cmd]
        try:
            proc = subprocess.run(cmd, env=env, text=True, capture_output=True, timeout=timeout_s)
        except subprocess.TimeoutExpired:
            return None, f"ncu timed out after {timeout_s:.0f} s"
        except OSError as exc:
            return None, f"ncu could not start: {exc}"
        text = log.read_text(errors="replace") if log.exists() else ""
        blob = text + proc.stdout + proc.stderr
        if proc.returncode != 0 or "ERR_NVGPUCTRPERM" in blob or "==ERROR==" in blob:
            first = next((ln for ln in blob.splitlines() if "ERR" in ln or "rror" in ln), f"exit code {proc.returncode}")
            return None, f"ncu refused or failed: {first.strip()[:200]}"
        parsed = parse_ncu_csv(text) or parse_ncu_csv(proc.stdout)
        if not parsed:
            tail = " | ".join(ln.strip() for ln in blob.splitlines() if ln.strip())[-200:]
            return None, f"ncu produced no kernel rows ({tail})" if tail else "ncu produced no kernel rows"
        return "ncu (CudaForge metric set):\n" + json.dumps(parsed, indent=1), ""


# ------------------------------------------------------------------------------------------------ entry

def profile(task, candidate, regime, backend="torch", *, timeout_s: int = 300) -> str:
    """Text profile of `candidate` on `task` for the Judge. See the module docstring."""
    if backend not in BACKENDS:
        raise ValueError(f"unknown profiler backend {backend!r}; expected one of {BACKENDS}")
    if backend == "none":
        return "profiler disabled (backend none)"
    from . import harness

    if backend == "torch":
        return harness.run_worker("profile_torch", task, candidate, regime, timeout_s=timeout_s)["text"]
    summary, why = harness.profile_under_ncu(task, candidate, regime, timeout_s=timeout_s)
    if summary is not None:
        return summary
    fallback = harness.run_worker("profile_torch", task, candidate, regime, timeout_s=timeout_s)["text"]
    return f"[profiler fallback: {why}; using the torch profiler]\n{fallback}"


def main(argv=None) -> int:
    import argparse
    from . import harness

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--task", required=True, help="task id (needs tasks.py) or path to a KernelBench .py file")
    ap.add_argument("--kind", choices=["cuda_src", "kcert_build"], required=True)
    ap.add_argument("--path", required=True)
    ap.add_argument("--regime", choices=["fp32", "tf32"], default="fp32")
    ap.add_argument("--profiler", choices=list(BACKENDS), default="torch")
    args = ap.parse_args(argv)
    task = harness.resolve_task(args.task)
    print(profile(task, harness.Candidate(args.kind, args.path), args.regime, args.profiler))
    return 0


if __name__ == "__main__":
    sys.exit(main())
