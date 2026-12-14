"""Self-contained KCert AccelOpt + CudaForge LLM optimization harness.

Quickstart::

    python -m examples.agents run --task ./my_model.py --source ./source.mlir --contract ./contract.json --arm kcert --budget 5
"""
from .arms import ArmPlugin, get_arm, list_arms, register_arm
from .providers import (
    AnthropicProvider,
    BedrockProvider,
    BudgetExceeded,
    DEFAULT_BUDGET_USD,
    DEFAULT_PRICE_TABLE,
    LLMProvider,
    Ledger,
    create_provider,
    list_providers,
    register_provider,
)
from .runner import run_optimization
from .tasks import (
    CustomTaskSource,
    DEFAULT_MANIFEST,
    DEFAULT_POLICIES,
    KernelBenchTaskSource,
    Task,
    TaskSource,
    TaskSpec,
    get_task,
    load_manifest,
    load_tasks,
    normalize_kernelbench_id,
    resolve_task,
)

__all__ = [
    "AnthropicProvider",
    "ArmPlugin",
    "BedrockProvider",
    "BudgetExceeded",
    "CustomTaskSource",
    "DEFAULT_BUDGET_USD",
    "DEFAULT_MANIFEST",
    "DEFAULT_POLICIES",
    "DEFAULT_PRICE_TABLE",
    "KernelBenchTaskSource",
    "LLMProvider",
    "Ledger",
    "Task",
    "TaskSource",
    "TaskSpec",
    "create_provider",
    "get_arm",
    "get_task",
    "list_arms",
    "list_providers",
    "load_manifest",
    "load_tasks",
    "normalize_kernelbench_id",
    "register_arm",
    "register_provider",
    "resolve_task",
    "run_optimization",
]
