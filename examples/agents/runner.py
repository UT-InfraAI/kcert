"""High-level single-task runner tying `examples.agents.{providers,tasks,arms}` to AccelOpt."""
from __future__ import annotations

import os
from pathlib import Path
from typing import Any, Callable

from . import accelopt_loop
from .arms import get_arm
from .providers import (
    DEFAULT_BUDGET_USD,
    DEFAULT_PRICE_TABLE,
    LLMProvider,
    Ledger,
    create_provider,
    load_price_table,
)
from .tasks import TaskSpec, resolve_task


def run_optimization(
    task: str | TaskSpec,
    *,
    arm: str = "kcert",
    regime: str = "tf32",
    provider: str = "auto",
    model: str | None = None,
    region: str | None = None,
    api_key: str | None = None,
    budget_usd: float = DEFAULT_BUDGET_USD,
    budget_tokens: int | None = None,
    price_table: str | Path | dict[str, Any] | None = None,
    out_dir: str | Path = "outputs/agents",
    iters: int = 5,
    beam: int = 2,
    breadth: int = 2,
    max_fix: int = 3,
    memory_size: int = 10,
    gpu: str = "A100",
    profiler: str = "torch",
    timeout_s: int = 120,
    final_hidden: bool = True,
    ban_delegation: bool = False,
    source_mlir: str | Path | None = None,
    contract_json: str | Path | None = None,
    pipeline_mlir: str | Path | None = None,
    pipeline_contract: str | Path | None = None,
    manifest: str | Path | None = None,
    kernelbench_root: str | Path | None = None,
    llm_client: LLMProvider | None = None,
    evaluate_fn: Callable[..., Any] | None = None,
    candidate_cls: type | None = None,
    profile_fn: Callable[..., str] | None = None,
) -> dict[str, Any]:
    """Run the AccelOpt optimization loop on one task and return `summary.json` data."""
    spec = (
        task
        if isinstance(task, TaskSpec)
        else resolve_task(
            task,
            source_mlir=source_mlir,
            contract_json=contract_json,
            pipeline_mlir=pipeline_mlir,
            pipeline_contract=pipeline_contract,
            manifest=manifest,
            kernelbench_root=kernelbench_root,
        )
    )
    plugin = get_arm(arm)
    if plugin.requires_pipeline:
        mlir, contract = spec.source_for(regime)
        if not mlir or not contract:
            raise ValueError(
                f"Arm {arm!r} requires a KCert MLIR source and contract for task {spec.task_id!r} ({regime}); "
                "pass --source and --contract (or use --arm cuda)."
            )

    task_out = Path(out_dir) / plugin.name / spec.task_id / regime
    task_out.mkdir(parents=True, exist_ok=True)

    resolved_region = region or os.environ.get("AWS_REGION") or os.environ.get("AWS_DEFAULT_REGION") or "us-east-1"

    if llm_client is None:
        prices = price_table if isinstance(price_table, dict) else load_price_table(price_table or DEFAULT_PRICE_TABLE)
        ledger = Ledger(
            task_out / "usage.jsonl",
            price_table=prices,
            budget_usd=budget_usd,
            budget_tokens=budget_tokens,
            task_id=spec.task_id,
            arm=plugin.name,
            regime=regime,
        )
        llm_client = create_provider(
            provider,
            model=model,
            region=resolved_region,
            api_key=api_key,
            ledger=ledger,
            transcript_dir=task_out / "transcripts",
        )

    return accelopt_loop.run_task(
        spec,
        arm=plugin.loop_arm,
        regime=regime,
        client=llm_client,  # type: ignore[arg-type]
        out_dir=task_out,
        iters=iters,
        beam=beam,
        breadth=breadth,
        max_fix=max_fix,
        memory_size=memory_size,
        gpu=gpu,
        profiler_backend=profiler,
        evaluate_fn=evaluate_fn,
        candidate_cls=candidate_cls,
        profile_fn=profile_fn,
        final_hidden=final_hidden,
        timeout_s=timeout_s,
        ban_delegation=ban_delegation,
    )


__all__ = ["run_optimization"]
