"""Canonical task descriptor (`TaskSpec`) and abstract `TaskSource` interface."""
from __future__ import annotations

from abc import ABC, abstractmethod
from dataclasses import dataclass, field
from pathlib import Path

DEFAULT_POLICIES: dict[str, list[str]] = {
    "fp32": ["exact"],
    "tf32": [
        "exact",
        "a100-tf32-mma/v1",
        "tf32-rna/v1",
        "tf32-rne/v1",
        "fp32-split-k/v1",
        "fp32-reassociated-conv/v1",
        "fp32-collapse-tf32-conv/v1",
        "fp32-reassociated-stats/v1",
        "fp32-winograd-f2x2/v1",
        "fp32-online-softmax/v1",
    ],
}


@dataclass(frozen=True)
class TaskSpec:
    """Backend-agnostic optimization task: a reference PyTorch `Model` plus optional KCert MLIR."""

    task_id: str
    model_py: str
    source_mlir: str | None = None
    contract_json: str | None = None
    tf32_source_mlir: str | None = None
    tf32_contract_json: str | None = None
    policies: dict[str, list[str]] = field(
        default_factory=lambda: {k: list(v) for k, v in DEFAULT_POLICIES.items()}
    )
    level: int = 0
    problem_id: int = 0
    ignored_reference_tensors: list[dict] = field(default_factory=list)
    binding_overrides: dict[str, str] = field(default_factory=dict)
    scratch_memrefs: list[str] = field(default_factory=list)
    output_memref: str | None = None
    notes: str = ""

    # Backward-compatible property aliases for older callers/engines.
    @property
    def kernelbench_py(self) -> str:
        return self.model_py

    @property
    def pipeline_mlir(self) -> str | None:
        return self.source_mlir

    @property
    def pipeline_contract(self) -> str | None:
        return self.contract_json

    @property
    def tf32_pipeline_mlir(self) -> str | None:
        return self.tf32_source_mlir

    @property
    def tf32_pipeline_contract(self) -> str | None:
        return self.tf32_contract_json

    def source_for(self, regime: str) -> tuple[str | None, str | None]:
        """Return ``(source_mlir, contract_json)`` for ``regime`` (``'fp32'`` or ``'tf32'``)."""
        if regime == "tf32" and self.tf32_source_mlir and self.tf32_contract_json:
            return self.tf32_source_mlir, self.tf32_contract_json
        return self.source_mlir, self.contract_json

    # Backward-compatible alias for `source_for`.
    def pipeline_for(self, regime: str) -> tuple[str | None, str | None]:
        return self.source_for(regime)

    def model_path(self) -> Path:
        p = Path(self.model_py)
        if not p.is_absolute():
            raise RuntimeError(
                f"Model path {self.model_py!r} is relative; pass a local Python model file path, "
                "or set KERNELBENCH_ROOT / CUDAFORGE_ROOT when using KernelBenchTaskSource."
            )
        return p

    # Backward-compatible alias for `model_path`.
    def kernelbench_path(self) -> Path:
        return self.model_path()


# Canonical alias so internal engine modules can refer to `Task` or `TaskSpec` interchangeably.
Task = TaskSpec


class TaskSource(ABC):
    """Pluggable source of optimization tasks."""

    @abstractmethod
    def list_tasks(self) -> list[str]:
        ...

    @abstractmethod
    def get_task(self, task_id: str) -> TaskSpec:
        ...


__all__ = ["DEFAULT_POLICIES", "Task", "TaskSource", "TaskSpec"]
