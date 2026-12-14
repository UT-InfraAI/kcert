"""Task resolution across custom Python model files and optional KernelBench manifests."""
from __future__ import annotations

from dataclasses import replace
from pathlib import Path

from .base import DEFAULT_POLICIES, Task, TaskSource, TaskSpec
from .custom import CustomTaskSource
from .kernelbench import (
    DEFAULT_MANIFEST,
    KernelBenchTaskSource,
    get_task,
    load_manifest,
    load_tasks,
    normalize_kernelbench_id,
)


def resolve_task(
    task_arg: str,
    *,
    source_mlir: str | Path | None = None,
    contract_json: str | Path | None = None,
    pipeline_mlir: str | Path | None = None,
    pipeline_contract: str | Path | None = None,
    manifest: str | Path | None = None,
    kernelbench_root: str | Path | None = None,
) -> TaskSpec:
    """Resolve either a local `.py` model file or an optional KernelBench task ID (`L1/13`, `L1_13`)."""
    resolved_mlir = source_mlir if source_mlir is not None else pipeline_mlir
    resolved_contract = contract_json if contract_json is not None else pipeline_contract

    p = Path(task_arg).expanduser()
    if task_arg.endswith(".py") or p.is_file():
        return CustomTaskSource(
            p,
            source_mlir=resolved_mlir,
            contract_json=resolved_contract,
        ).get_task()

    src = KernelBenchTaskSource(manifest=manifest, kernelbench_root=kernelbench_root)
    spec = src.get_task(task_arg)
    if resolved_mlir or resolved_contract:
        mlir_abs = str(Path(resolved_mlir).expanduser().resolve()) if resolved_mlir else spec.source_mlir
        contract_abs = str(Path(resolved_contract).expanduser().resolve()) if resolved_contract else spec.contract_json
        spec = replace(
            spec,
            source_mlir=mlir_abs,
            contract_json=contract_abs,
            tf32_source_mlir=mlir_abs if resolved_mlir else spec.tf32_source_mlir,
            tf32_contract_json=contract_abs if resolved_contract else spec.tf32_contract_json,
        )
    return spec


__all__ = [
    "CustomTaskSource",
    "DEFAULT_MANIFEST",
    "DEFAULT_POLICIES",
    "KernelBenchTaskSource",
    "Task",
    "TaskSource",
    "TaskSpec",
    "get_task",
    "load_manifest",
    "load_tasks",
    "normalize_kernelbench_id",
    "resolve_task",
]
