"""Per-call usage ledger, price table and soft per-task dollar circuit breaker.

One JSON object per LLM call is appended to ``usage.jsonl``. USD is computed from an editable
price table (``prices.json``); models absent from the table, or with null prices, are
left unpriced (``usd`` is null) with a one-time warning. Prices are never guessed.
"""
from __future__ import annotations

import json
import threading
import time
import warnings
from dataclasses import dataclass
from pathlib import Path
from typing import Any

DEFAULT_PRICE_TABLE = Path(__file__).with_name("prices.json")
DEFAULT_BUDGET_USD = 10.0

# Bedrock cross-region inference profile prefixes; stripped when looking a model up.
_PROFILE_PREFIXES = ("us.", "eu.", "apac.", "jp.", "au.", "global.", "us-gov.")

_PRICE_KEYS = ("input_per_mtok", "output_per_mtok", "cache_read_per_mtok", "cache_write_per_mtok")


def load_price_table(path: str | Path | None = None) -> dict[str, dict[str, float | None]]:
    """Return {model_id: {input_per_mtok, output_per_mtok, cache_read_per_mtok, cache_write_per_mtok}}."""
    p = Path(path) if path else DEFAULT_PRICE_TABLE
    data = json.loads(p.read_text(encoding="utf-8"))
    return dict(data.get("models", {}))


def lookup_prices(table: dict[str, dict[str, Any]], model: str) -> dict[str, Any] | None:
    """Exact model id first, then the id without a cross-region profile prefix."""
    if model in table:
        return table[model]
    for pref in _PROFILE_PREFIXES:
        if model.startswith(pref) and model[len(pref):] in table:
            return table[model[len(pref):]]
    return None


def compute_usd(
    prices: dict[str, Any] | None,
    input_tokens: int,
    output_tokens: int,
    cache_read_tokens: int = 0,
    cache_write_tokens: int = 0,
) -> float | None:
    """USD for one call, or None if any needed price is unknown.

    Bedrock Converse reports ``inputTokens`` excluding cache reads/writes, so the four counts are
    billed separately. Cache prices are only required when the corresponding count is nonzero.
    """
    if not prices:
        return None
    parts = (
        (input_tokens, prices.get("input_per_mtok")),
        (output_tokens, prices.get("output_per_mtok")),
        (cache_read_tokens, prices.get("cache_read_per_mtok")),
        (cache_write_tokens, prices.get("cache_write_per_mtok")),
    )
    total = 0.0
    for n, price in parts:
        if not n:
            continue
        if price is None:
            return None
        total += n * float(price) / 1e6
    return total


def coarse_call_type(call_type: str) -> str:
    """CudaForge's fine-grained call types -> the issue's coder / judge."""
    return "judge" if call_type in ("judge", "judge_optimization", "problem_identify") else "coder"


@dataclass
class BudgetState:
    usd: float
    tokens: int
    unpriced_calls: int


class Ledger:
    """Append-only JSONL ledger with per-task totals and a soft circuit breaker."""

    def __init__(
        self,
        path: str | Path,
        *,
        task_id: str | None = None,
        arm: str | None = None,
        regime: str | None = None,
        price_table: dict[str, dict[str, Any]] | None = None,
        price_table_path: str | Path | None = None,
        budget_usd: float | None = DEFAULT_BUDGET_USD,
        budget_tokens: int | None = None,
    ) -> None:
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.task_id, self.arm, self.regime = task_id, arm, regime
        self.prices = price_table if price_table is not None else load_price_table(price_table_path)
        self.budget_usd, self.budget_tokens = budget_usd, budget_tokens
        self._lock = threading.Lock()
        self._warned: set[str] = set()
        self._totals: dict[str, BudgetState] = {}
        if self.path.exists():  # resume: rebuild per-task totals
            for row in self.rows():
                self._accumulate(row)

    # -- rows -------------------------------------------------------------------------------
    def rows(self) -> list[dict[str, Any]]:
        if not self.path.exists():
            return []
        out = []
        for line in self.path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                out.append(json.loads(line))
        return out

    def _accumulate(self, row: dict[str, Any]) -> None:
        st = self._totals.setdefault(row.get("task_id") or "", BudgetState(0.0, 0, 0))
        if row.get("usd") is None:
            st.unpriced_calls += 1
        else:
            st.usd += float(row["usd"])
        st.tokens += sum(int(row.get(k) or 0) for k in (
            "input_tokens", "output_tokens", "cache_read_tokens", "cache_write_tokens"))

    def record(
        self,
        *,
        model: str,
        call_type: str,
        round_idx: int,
        input_tokens: int,
        output_tokens: int,
        cache_read_tokens: int = 0,
        cache_write_tokens: int = 0,
        latency_s: float,
        task_id: str | None = None,
        **extra: Any,
    ) -> dict[str, Any]:
        prices = lookup_prices(self.prices, model)
        usd = compute_usd(prices, input_tokens, output_tokens, cache_read_tokens, cache_write_tokens)
        if usd is None and model not in self._warned:
            self._warned.add(model)
            warnings.warn(
                f"no complete price for model {model!r} in the price table; usd left null and the "
                f"dollar circuit breaker cannot count its calls (edit prices.json)",
                stacklevel=2,
            )
        row = {
            "ts": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
            "task_id": task_id or self.task_id,
            "arm": self.arm,
            "regime": self.regime,
            "model": model,
            "call_type": coarse_call_type(call_type),
            "call_subtype": call_type,
            "round_idx": round_idx,
            "input_tokens": int(input_tokens),
            "output_tokens": int(output_tokens),
            "cache_read_tokens": int(cache_read_tokens),
            "cache_write_tokens": int(cache_write_tokens),
            "latency_s": round(float(latency_s), 4),
            "usd": usd,
            **extra,
        }
        with self._lock:
            with self.path.open("a", encoding="utf-8") as f:
                f.write(json.dumps(row) + "\n")
            self._accumulate(row)
        return row

    # -- circuit breaker --------------------------------------------------------------------
    def state(self, task_id: str | None = None) -> BudgetState:
        return self._totals.get(task_id or self.task_id or "", BudgetState(0.0, 0, 0))

    def task_usd(self, task_id: str | None = None) -> float:
        return self.state(task_id).usd

    def over_budget(self, task_id: str | None = None) -> bool:
        """True once summed priced USD (or tokens, if a token cap is set) crosses the threshold."""
        st = self.state(task_id)
        if self.budget_usd is not None and st.usd >= self.budget_usd:
            return True
        return self.budget_tokens is not None and st.tokens >= self.budget_tokens

    def summary(self, task_id: str | None = None) -> dict[str, Any]:
        st = self.state(task_id)
        return {"usd": st.usd, "tokens": st.tokens, "unpriced_calls": st.unpriced_calls,
                "budget_usd": self.budget_usd, "budget_tokens": self.budget_tokens,
                "over_budget": self.over_budget(task_id)}
