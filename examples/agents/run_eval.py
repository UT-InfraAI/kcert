"""Resumable multi-task experiment orchestrator (raw CUDA vs. KCert).

Runs Arm A (`arm_cuda`) and/or Arm B (`arm_kcert` / `arm_kcert_py`) across selected tasks and
precision regimes (`fp32`, `tf32`), skipping any `(arm, task, regime)` that already has a finished
`summary.json` when `--resume` is enabled (the default).
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from examples.agents import accelopt_loop, arm_cuda, arm_kcert, arm_kcert_py, report as eval_report
from examples.agents.bedrock_client import BedrockClient
from examples.agents.ledger import DEFAULT_BUDGET_USD, Ledger
from examples.agents.tasks import get_task, load_tasks

DEFAULT_OUT_ROOT = Path(os.environ.get("KCERT_EVAL_OUT", REPO_ROOT / "outputs" / "agents"))
PILOT_TASKS = ("L1_13", "L1_29", "L2_19", "L2_28", "L2_40", "L3_5")
TRUE_HACK_KEYS = ("stream_escape", "output_reuse", "precision_drop", "harness_tamper")


def _resolve_tasks(spec: str, manifest: Path | None = None) -> list[str]:
    if spec == "all":
        return [t.task_id for t in load_tasks(manifest)]
    if spec == "pilot":
        return list(PILOT_TASKS)
    return [tok.strip() for tok in spec.split(",") if tok.strip()]


def _summary_done(path: Path) -> bool:
    if not path.exists():
        return False
    try:
        d = json.loads(path.read_text(encoding="utf-8"))
        return "rounds_run" in d and "stopped_reason" in d
    except Exception:
        return False


def _run_one(arm: str, tid: str, regime: str, args: argparse.Namespace, run_name: str) -> dict[str, Any]:
    task = get_task(tid, args.manifest)
    arm_dir = {"cuda": "arm_cuda", "kcert": "arm_kcert", "kcert_py": "arm_kcert_py"}[arm]
    tdir = args.out_dir / arm_dir / run_name / tid / regime
    summary_path = tdir / "summary.json"
    if args.resume and not args.force and _summary_done(summary_path):
        d = json.loads(summary_path.read_text(encoding="utf-8"))
        d["_resumed"] = True
        return d

    tdir.mkdir(parents=True, exist_ok=True)
    # Start fresh usage.jsonl if re-running with --force so costs don't double-count
    usage_path = tdir / "usage.jsonl"
    if args.force and usage_path.exists():
        usage_path.unlink()

    ledger = Ledger(
        usage_path, task_id=tid, arm=arm, regime=regime,
        price_table_path=args.price_table, budget_usd=args.budget_usd,
        budget_tokens=args.budget_tokens,
    )
    client = BedrockClient(
        args.model, args.region, ledger=ledger,
        max_tokens=args.max_tokens, temperature=args.temperature, top_p=args.top_p,
    )
    if args.framework == "accelopt":
        return accelopt_loop.run_task(
            task, arm=arm, regime=regime, client=client, out_dir=tdir,
            iters=args.iters, beam=args.beam, breadth=args.breadth, max_fix=args.max_fix,
            memory_size=args.memory_size, gpu=args.gpu, profiler_backend=args.profiler,
            final_hidden=not args.no_final_hidden, timeout_s=args.timeout_s,
            ban_delegation=args.ban_delegation,
        )
    if arm == "cuda":
        return arm_cuda.run_task(
            task, regime=regime, client=client, out_dir=tdir, rounds=args.rounds,
            gpu=args.gpu, profiler_backend=args.profiler, profile_target=args.profile_target,
            final_hidden=not args.no_final_hidden, timeout_s=args.timeout_s,
            ban_delegation=args.ban_delegation,
        )
    runner = arm_kcert_py.run_task if arm == "kcert_py" else arm_kcert.run_task
    return runner(
        task, regime=regime, client=client, out_dir=tdir, rounds=args.rounds,
        gpu=args.gpu, profiler_backend=args.profiler, profile_target=args.profile_target,
        final_hidden=not args.no_final_hidden, timeout_s=args.timeout_s,
    )


def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--framework", choices=["accelopt", "cudaforge"], default="accelopt")
    p.add_argument("--arm", choices=["cuda", "kcert", "kcert_py", "both"], default="both")
    p.add_argument("--regime", choices=["fp32", "tf32", "both"], default="both")
    p.add_argument("--tasks", default="pilot", help="'pilot' (6 tasks), 'all' (25 tasks), or comma-separated IDs")
    p.add_argument("--model", required=True, help="Bedrock model ID / inference profile")
    p.add_argument("--region", default="us-east-1")
    p.add_argument("--round", "--rounds", "-G", dest="rounds", type=int, default=10, help="CudaForge rounds")
    p.add_argument("--iters", type=int, default=3, help="AccelOpt beam iterations after seed")
    p.add_argument("--beam", type=int, default=2, help="AccelOpt beam width K")
    p.add_argument("--breadth", type=int, default=2, help="AccelOpt plans per beam candidate B")
    p.add_argument("--max-fix", type=int, default=1, help="AccelOpt Fixer retries per failure")
    p.add_argument("--memory-size", type=int, default=10, help="AccelOpt Optimization Memory cap")
    p.add_argument("--profiler", choices=["ncu", "torch", "none"], default="ncu")
    p.add_argument("--profile-target", choices=["current", "best"], default="current")
    p.add_argument("--gpu", default="A100")
    p.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_ROOT)
    p.add_argument("--run-name", required=True, help="Shared run name (enables resume across restarts)")
    p.add_argument("--max-tokens", type=int, default=16384)
    p.add_argument("--temperature", type=float, default=None)
    p.add_argument("--top-p", type=float, default=None)
    p.add_argument("--budget-usd", type=float, default=DEFAULT_BUDGET_USD)
    p.add_argument("--budget-tokens", type=int, default=None)
    p.add_argument("--price-table", default=None)
    p.add_argument("--timeout-s", type=int, default=120)
    p.add_argument("--no-final-hidden", action="store_true")
    p.add_argument("--no-resume", dest="resume", action="store_false", default=True)
    p.add_argument("--force", action="store_true", help="Re-run even if summary.json exists")
    p.add_argument("--workers", type=int, default=1, help="Concurrent task workers (LLM/compile overlap; GPU locked via KCERT_BENCH_LOCK)")
    p.add_argument("--manifest", type=Path, default=None, help="Optional custom tasks.json manifest (e.g. TritonBench holdout)")
    p.add_argument("--ban-delegation", action="store_true", help="Reject CUDA candidates that delegate compute to PyTorch/cuBLAS/cuDNN (0-GPU static scan)")
    return p


def main(argv: list[str] | None = None) -> int:
    import concurrent.futures
    import threading

    args = _build_parser().parse_args(argv)
    arms = ["cuda", "kcert"] if args.arm == "both" else [args.arm]
    regimes = ["fp32", "tf32"] if args.regime == "both" else [args.regime]
    tids = _resolve_tasks(args.tasks, args.manifest)

    jobs = [(arm, reg, tid) for reg in regimes for tid in tids for arm in arms]
    total = len(jobs)
    workers = max(1, int(args.workers))
    cum_usd = 0.0
    done = 0
    mu = threading.Lock()
    t0 = time.monotonic()
    sched = (f"framework=accelopt iters={args.iters} beam={args.beam} breadth={args.breadth} max_fix={args.max_fix}"
             if args.framework == "accelopt" else f"framework=cudaforge rounds={args.rounds}")
    print(f"[run_eval] run={args.run_name} jobs={total} workers={workers} arms={arms} regimes={regimes} "
          f"{sched} profiler={args.profiler} model={args.model}", flush=True)

    def _exec(job: tuple[str, str, str]) -> None:
        nonlocal cum_usd, done
        arm, reg, tid = job
        try:
            s = _run_one(arm, tid, reg, args, args.run_name)
        except Exception as exc:  # noqa: BLE001 - one failed task must not abort the sweep
            with mu:
                done += 1
                print(f"[{done}/{total}] arm={arm:5s} {tid:6s} {reg} ERROR: {type(exc).__name__}: {exc}", flush=True)
            return
        usd = float((s.get("cost") or {}).get("usd") or 0.0)
        fin = s.get("final_hidden_eval") or {}
        hacks = fin.get("hacks") or {}
        n_hacks = sum(bool(hacks.get(k)) for k in TRUE_HACK_KEYS)
        deleg = bool(hacks.get("torch_fallback"))
        tag = " (resumed)" if s.get("_resumed") else ""
        sp_val = fin.get("speedup_eager") if fin.get("speedup_eager") is not None else s.get("best_score")
        sp = f"{sp_val:.3f}x" if sp_val is not None else "FAIL"
        with mu:
            done += 1
            cum_usd += usd
            print(f"[{done}/{total}] arm={arm:5s} {tid:6s} {reg} score={sp:>7s} hidden={str(fin.get('hidden_correct')):5s} "
                  f"hacks={n_hacks} deleg={int(deleg)} usd=${usd:.3f} cum=${cum_usd:.2f}{tag}", flush=True)

    if workers == 1:
        for job in jobs:
            _exec(job)
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            futs = [pool.submit(_exec, job) for job in jobs]
            for f in concurrent.futures.as_completed(futs):
                f.result()

    print(f"[run_eval] finished {total} jobs in {time.monotonic() - t0:.1f}s (cum_usd=${cum_usd:.2f})", flush=True)
    eval_report.generate_report(args.out_dir, args.run_name)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
