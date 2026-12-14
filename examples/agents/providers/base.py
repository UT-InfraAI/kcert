"""Model-provider protocol, cost ledger, and budget breaker for `examples.agents`."""
from __future__ import annotations

from pathlib import Path
from typing import Protocol, runtime_checkable

from ..bedrock_client import BudgetExceeded
from ..ledger import DEFAULT_BUDGET_USD, Ledger, compute_usd, load_price_table, lookup_prices

DEFAULT_PRICE_TABLE = Path(__file__).resolve().parents[1] / "prices.json"


@runtime_checkable
class LLMProvider(Protocol):
    """Minimal chat interface required by the AccelOpt optimization loop."""

    model: str
    region: str
    ledger: Ledger | None
    transcript_dir: Path | None

    def chat(
        self,
        system: str,
        prompt: str,
        *,
        call_type: str = "coder",
        round_idx: int = 0,
        task_id: str | None = None,
    ) -> str:
        """Send one (system, user) message pair, log usage to `self.ledger`, and return reply text."""
        ...


__all__ = [
    "BudgetExceeded",
    "DEFAULT_BUDGET_USD",
    "DEFAULT_PRICE_TABLE",
    "LLMProvider",
    "Ledger",
    "compute_usd",
    "load_price_table",
    "lookup_prices",
]
