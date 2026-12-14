"""Optional KernelBench task source (resolves models via `KERNELBENCH_ROOT` or `CUDAFORGE_ROOT`)."""
from __future__ import annotations

import json
import os
import re
from pathlib import Path
from typing import Any

from .base import DEFAULT_POLICIES, TaskSource, TaskSpec

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
DEFAULT_MANIFEST = HERE / "kernelbench_tasks.json"

_SLASH_ID_RE = re.compile(r"^[lL](\d+)[/_](\d+)$")


def normalize_kernelbench_id(raw: str) -> str:
    """Normalize ``L1/13``, ``l1/13``, or ``L1_13`` -> ``L1_13``."""
    m = _SLASH_ID_RE.match(raw.strip())
    if m:
        return f"L{m.group(1)}_{m.group(2)}"
    return raw.strip()


def _repo_path(rel: str | None) -> str | None:
    if rel is None:
        return None
    p = Path(rel)
    return str(p if p.is_absolute() else REPO_ROOT / p)


def load_manifest(path: str | os.PathLike[str] | None = None) -> dict[str, Any]:
    return json.loads(Path(path or DEFAULT_MANIFEST).read_text(encoding="utf-8"))


def _resolve_model_path(rel: str, root: Path | None) -> str:
    p = Path(rel)
    if p.is_absolute():
        return str(p)
    if root is not None:
        cand = root / rel
        if not cand.exists() and rel.startswith("KernelBench/"):
            alt = root / rel[len("KernelBench/"):]
            if alt.exists():
                cand = alt
        return str(cand)
    if (REPO_ROOT / rel).exists():
        return str(REPO_ROOT / rel)
    return rel


def load_tasks(
    path: str | os.PathLike[str] | None = None,
    *,
    kernelbench_root: str | os.PathLike[str] | None = None,
) -> list[TaskSpec]:
    """Load `TaskSpec` entries from a KernelBench JSON manifest."""
    data = load_manifest(path)
    if kernelbench_root is not None:
        root: Path | None = Path(kernelbench_root).expanduser().resolve()
    elif os.environ.get("KERNELBENCH_ROOT"):
        root = Path(os.environ["KERNELBENCH_ROOT"]).expanduser().resolve()
    elif os.environ.get("CUDAFORGE_ROOT"):
        root = Path(os.environ["CUDAFORGE_ROOT"]).expanduser().resolve()
    else:
        root = None

    out: list[TaskSpec] = []
    for t in data["tasks"]:
        raw_model = t.get("model_py") or t.get("kernelbench_py") or ""
        source_mlir = t.get("source_mlir") or t.get("pipeline_mlir")
        contract_json = t.get("contract_json") or t.get("pipeline_contract")
        tf32_source = t.get("tf32_source_mlir") or t.get("tf32_pipeline_mlir")
        tf32_contract = t.get("tf32_contract_json") or t.get("tf32_pipeline_contract")
        policies = t.get("policies") or DEFAULT_POLICIES
        out.append(
            TaskSpec(
                task_id=t["task_id"],
                model_py=_resolve_model_path(raw_model, root),
                source_mlir=_repo_path(source_mlir),
                contract_json=_repo_path(contract_json),
                tf32_source_mlir=_repo_path(tf32_source),
                tf32_contract_json=_repo_path(tf32_contract),
                policies={k: list(v) for k, v in policies.items()},
                level=int(t.get("level", 0)),
                problem_id=int(t.get("problem_id", 0)),
                ignored_reference_tensors=[dict(x) for x in t.get("ignored_reference_tensors", [])],
                binding_overrides=dict(t.get("binding_overrides", {})),
                scratch_memrefs=list(t.get("scratch_memrefs", [])),
                output_memref=t.get("output_memref"),
                notes=t.get("notes", ""),
            )
        )
    return out


def get_task(
    task_id: str,
    path: str | os.PathLike[str] | None = None,
    *,
    kernelbench_root: str | os.PathLike[str] | None = None,
) -> TaskSpec:
    norm = normalize_kernelbench_id(task_id)
    for t in load_tasks(path, kernelbench_root=kernelbench_root):
        if t.task_id == norm:
            return t
    raise KeyError(task_id)


class KernelBenchTaskSource(TaskSource):
    """Optional `TaskSource` loading curated KernelBench tasks paired with KCert `source.mlir` artifacts."""

    def __init__(
        self,
        manifest: str | Path | None = None,
        *,
        kernelbench_root: str | Path | None = None,
    ) -> None:
        self.manifest = Path(manifest) if manifest else DEFAULT_MANIFEST
        self.kernelbench_root = (
            Path(kernelbench_root).expanduser().resolve()
            if kernelbench_root
            else (
                Path(os.environ["KERNELBENCH_ROOT"]).expanduser().resolve()
                if os.environ.get("KERNELBENCH_ROOT")
                else (
                    Path(os.environ["CUDAFORGE_ROOT"]).expanduser().resolve()
                    if os.environ.get("CUDAFORGE_ROOT")
                    else None
                )
            )
        )
        self._tasks: dict[str, TaskSpec] | None = None

    def _load(self) -> dict[str, TaskSpec]:
        if self._tasks is None:
            self._tasks = {
                spec.task_id: spec
                for spec in load_tasks(self.manifest, kernelbench_root=self.kernelbench_root)
            }
        return self._tasks

    def list_tasks(self) -> list[str]:
        return list(self._load().keys())

    def get_task(self, task_id: str) -> TaskSpec:
        norm = normalize_kernelbench_id(task_id)
        tasks = self._load()
        if norm not in tasks:
            raise KeyError(
                f"Unknown KernelBench task {task_id!r} (normalized {norm!r}); available: {list(tasks)}"
            )
        return tasks[norm]


__all__ = [
    "DEFAULT_MANIFEST",
    "KernelBenchTaskSource",
    "get_task",
    "load_manifest",
    "load_tasks",
    "normalize_kernelbench_id",
]
