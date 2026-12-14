"""Bring-your-own-model task source (any Python file with `Model` + `get_inputs()`)."""
from __future__ import annotations

from pathlib import Path

from .base import DEFAULT_POLICIES, TaskSource, TaskSpec


class CustomTaskSource(TaskSource):
    """Wraps a user-supplied PyTorch model file (and optional KCert `source.mlir` + `contract.json`).

    The Python file must define:
      - ``class Model(nn.Module): ...``
      - ``def get_inputs() -> list[torch.Tensor]: ...``
      - optionally ``def get_init_inputs() -> list: ...`` (defaults to ``[]`` if omitted)
    """

    def __init__(
        self,
        model_py: str | Path,
        *,
        task_id: str | None = None,
        source_mlir: str | Path | None = None,
        contract_json: str | Path | None = None,
        pipeline_mlir: str | Path | None = None,
        pipeline_contract: str | Path | None = None,
        policies: dict[str, list[str]] | None = None,
    ) -> None:
        self.model_py = Path(model_py).expanduser().resolve()
        if not self.model_py.exists():
            raise FileNotFoundError(f"Custom model file not found: {self.model_py}")
        self.task_id = task_id or self.model_py.stem
        resolved_mlir = source_mlir if source_mlir is not None else pipeline_mlir
        resolved_contract = contract_json if contract_json is not None else pipeline_contract
        self.source_mlir = str(Path(resolved_mlir).expanduser().resolve()) if resolved_mlir else None
        self.contract_json = str(Path(resolved_contract).expanduser().resolve()) if resolved_contract else None
        # Backward-compatible attribute aliases
        self.pipeline_mlir = self.source_mlir
        self.pipeline_contract = self.contract_json
        self.policies = policies or {k: list(v) for k, v in DEFAULT_POLICIES.items()}

    def list_tasks(self) -> list[str]:
        return [self.task_id]

    def get_task(self, task_id: str | None = None) -> TaskSpec:
        if task_id is not None and task_id != self.task_id:
            raise KeyError(f"CustomTaskSource only holds {self.task_id!r}, got {task_id!r}")
        return TaskSpec(
            task_id=self.task_id,
            model_py=str(self.model_py),
            source_mlir=self.source_mlir,
            contract_json=self.contract_json,
            policies=self.policies,
        )


__all__ = ["CustomTaskSource"]
