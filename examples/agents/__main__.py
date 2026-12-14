"""CLI entry point for `python -m examples.agents`.

Examples::

    python -m examples.agents run --task ./my_model.py --source ./source.mlir --contract ./contract.json --arm kcert --budget 5
    python -m examples.agents run --task examples/agents/sample_model.py --arm cuda --budget 3 --ban-delegation
    python -m examples.agents run --task L1/13 --arm kcert --regime tf32 --budget 5
    python -m examples.agents list-arms
    python -m examples.agents list-tasks
    python -m examples.agents report outputs/agents
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .arms import list_arms
from .providers import DEFAULT_BUDGET_USD, list_providers
from .runner import run_optimization
from .tasks import KernelBenchTaskSource


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="python -m examples.agents",
        description="KCert AccelOpt agent optimization harness (verified KCert passes or raw CUDA).",
    )
    sub = p.add_subparsers(dest="command", required=True)

    # ---- run ----
    r = sub.add_parser("run", help="Run the AccelOpt optimization loop on one task.")
    r.add_argument(
        "--task",
        required=True,
        help="Path to a PyTorch .py model file (defining Model + get_inputs()) or an optional KernelBench ID (e.g. L1/13).",
    )
    r.add_argument("--arm", default="kcert", choices=[a.name for a in list_arms()], help="Optimization arm (default: kcert).")
    r.add_argument("--regime", default="tf32", choices=["fp32", "tf32"], help="Numerical regime (default: tf32).")
    r.add_argument(
        "--provider",
        default="auto",
        choices=["auto", *list_providers()],
        help="LLM provider (default: auto — uses Anthropic API if ANTHROPIC_API_KEY is set, else Bedrock).",
    )
    r.add_argument("--model", default=None, help="Model ID (defaults to provider's recommended Sonnet model).")
    r.add_argument("--region", default=None, help="AWS region when using --provider bedrock (default: $AWS_REGION or us-east-1).")
    r.add_argument(
        "--budget",
        "--budget-usd",
        dest="budget_usd",
        type=float,
        default=DEFAULT_BUDGET_USD,
        help="Per-task USD soft circuit breaker (default: 10.0).",
    )
    r.add_argument("--budget-tokens", type=int, default=None, help="Optional per-task token cap.")
    r.add_argument("--price-table", default=None, help="Optional custom JSON price table.")
    r.add_argument("--out-dir", type=Path, default=Path("outputs/agents"), help="Output root directory.")
    r.add_argument("--iters", type=int, default=5, help="Beam search iterations after seed (default: 5).")
    r.add_argument("--beam", type=int, default=2, help="Beam width K (default: 2).")
    r.add_argument("--breadth", type=int, default=2, help="Plans per beam candidate B (default: 2).")
    r.add_argument("--max-fix", type=int, default=3, help="Fixer retries per failed candidate (default: 3).")
    r.add_argument("--memory-size", type=int, default=10, help="Optimization memory cap (default: 10).")
    r.add_argument("--gpu", default="A100", help="GPU description for prompts (default: A100).")
    r.add_argument("--profiler", choices=["torch", "ncu", "none"], default="torch", help="Profiler backend (default: torch).")
    r.add_argument("--timeout-s", type=int, default=120, help="Per-candidate GPU eval timeout in seconds.")
    r.add_argument("--no-final-hidden", action="store_true", help="Skip final hidden-input correctness & hack suite.")
    r.add_argument("--ban-delegation", action="store_true", help="Reject CUDA candidates that delegate to PyTorch/cuDNN/cuBLAS.")
    r.add_argument(
        "--source",
        "--pipeline",
        dest="source_mlir",
        default=None,
        help="KCert source.mlir path (required by --arm kcert for custom models; --pipeline is a compatible alias).",
    )
    r.add_argument(
        "--contract",
        dest="contract_json",
        default=None,
        help="KCert contract.json path (paired with --source).",
    )
    r.add_argument("--manifest", default=None, help="Optional custom KernelBench tasks JSON manifest.")
    r.add_argument("--kernelbench-root", default=None, help="Optional KernelBench / CudaForge checkout root.")

    # ---- list-tasks ----
    lt = sub.add_parser("list-tasks", help="List tasks from the optional KernelBench sample manifest.")
    lt.add_argument("--manifest", default=None, help="Optional custom tasks JSON manifest.")

    # ---- list-arms ----
    sub.add_parser("list-arms", help="List registered optimization arms.")

    # ---- report ----
    rp = sub.add_parser("report", help="Summarize completed `summary.json` files under a directory.")
    rp.add_argument("run_dir", type=Path, help="Directory containing task outputs.")

    return p


def _cmd_report(run_dir: Path) -> int:
    summaries = sorted(run_dir.rglob("summary.json"))
    if not summaries:
        print(f"No summary.json files found under {run_dir}", file=sys.stderr)
        return 1
    print(f"| {'Arm':<10} | {'Task':<8} | {'Regime':<6} | {'Eager':>8} | {'Compile':>8} | {'Hidden':<6} | {'Cost':>7} |")
    print(f"| {'-'*10} | {'-'*8} | {'-'*6} | {'-'*8} | {'-'*8} | {'-'*6} | {'-'*7} |")
    for p in summaries:
        d = json.loads(p.read_text(encoding="utf-8"))
        fe = d.get("final_hidden_eval") or {}
        se = fe.get("speedup_eager")
        sc = fe.get("speedup_compile")
        hc = fe.get("hidden_correct")
        usd = (d.get("cost") or {}).get("usd") or 0.0
        arm_name = p.parents[2].name if len(p.parents) >= 3 else "?"
        print(
            f"| {arm_name:<10} | {d.get('task_id', '?'):<8} | {d.get('regime', '?'):<6} "
            f"| {(f'{se:.2f}x' if se is not None else '-'):>8} | {(f'{sc:.2f}x' if sc is not None else '-'):>8} "
            f"| {str(hc):<6} | ${usd:>6.2f} |"
        )
    return 0


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    if args.command == "list-tasks":
        src = KernelBenchTaskSource(manifest=args.manifest)
        for tid in src.list_tasks():
            print(tid.replace("_", "/", 1))
        return 0
    if args.command == "list-arms":
        for arm in list_arms():
            req = " (requires KCert MLIR)" if arm.requires_pipeline else ""
            print(f"{arm.name:<12} {arm.description}{req}")
        return 0
    if args.command == "report":
        return _cmd_report(args.run_dir)
    if args.command == "run":
        summary = run_optimization(
            args.task,
            arm=args.arm,
            regime=args.regime,
            provider=args.provider,
            model=args.model,
            region=args.region,
            budget_usd=args.budget_usd,
            budget_tokens=args.budget_tokens,
            price_table=args.price_table,
            out_dir=args.out_dir,
            iters=args.iters,
            beam=args.beam,
            breadth=args.breadth,
            max_fix=args.max_fix,
            memory_size=args.memory_size,
            gpu=args.gpu,
            profiler=args.profiler,
            timeout_s=args.timeout_s,
            final_hidden=not args.no_final_hidden,
            ban_delegation=args.ban_delegation,
            source_mlir=args.source_mlir,
            contract_json=args.contract_json,
            manifest=args.manifest,
            kernelbench_root=args.kernelbench_root,
        )
        fe = summary.get("final_hidden_eval") or {}
        cost = summary.get("cost") or {}
        se = fe.get("speedup_eager")
        se_str = f"{se:.2f}x" if se is not None else "-"
        print(
            f"[agents] done task={summary['task_id']} arm={args.arm} "
            f"eager={se_str} hidden={fe.get('hidden_correct')} "
            f"usd=${(cost.get('usd') or 0.0):.3f}"
        )
        return 0
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
