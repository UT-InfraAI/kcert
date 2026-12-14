"""Minimal bring-your-own-model example for `python -m examples.agents run`.

Any Python file defining `Model(nn.Module)` and `get_inputs()` (plus optional `get_init_inputs()`)
can be passed directly to `--task`:

    python -m examples.agents run --task examples/agents/sample_model.py --arm cuda --budget 3
    python -m examples.agents run --task examples/agents/sample_model.py --arm kcert \
        --source ./source.mlir --contract ./contract.json --budget 3
"""
from __future__ import annotations

import torch
import torch.nn as nn


class Model(nn.Module):
    """Simple matrix multiplication followed by ReLU."""

    def __init__(self) -> None:
        super().__init__()

    def forward(self, a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        return torch.relu(torch.matmul(a, b))


def get_init_inputs() -> list:
    return []


def get_inputs() -> list[torch.Tensor]:
    return [
        torch.randn(1024, 1024, dtype=torch.float32),
        torch.randn(1024, 1024, dtype=torch.float32),
    ]
