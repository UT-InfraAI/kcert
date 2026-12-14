"""Direct Anthropic Messages API provider with prompt caching, retries, and cost ledger."""
from __future__ import annotations

import json
import os
import random
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any, Callable

from .base import BudgetExceeded, Ledger

ANTHROPIC_API_URL = "https://api.anthropic.com/v1/messages"
ANTHROPIC_VERSION = "2023-06-01"

_RETRY_STATUS = frozenset({408, 429, 500, 502, 503, 504, 529})
_RETRY_EXC_NAMES = frozenset({
    "RateLimitError", "APIConnectionError", "APITimeoutError", "InternalServerError",
    "OverloadedError", "TimeoutError", "ConnectionError",
})


def _is_retryable_anthropic(exc: BaseException) -> bool:
    if isinstance(exc, urllib.error.HTTPError):
        return exc.code in _RETRY_STATUS
    if isinstance(exc, urllib.error.URLError):
        return True
    status = getattr(exc, "status_code", None)
    if isinstance(status, int) and status in _RETRY_STATUS:
        return True
    return type(exc).__name__ in _RETRY_EXC_NAMES


class AnthropicProvider:
    """Direct Anthropic Messages API client conforming to `LLMProvider`.

    Uses the `anthropic` Python SDK if installed (lazy import), or falls back to stdlib `urllib`
    so the provider works with zero extra dependencies once `ANTHROPIC_API_KEY` is set.
    """

    provider_name = "anthropic"

    def __init__(
        self,
        model: str = "claude-sonnet-4-5-20250929",
        *,
        api_key: str | None = None,
        base_url: str = ANTHROPIC_API_URL,
        ledger: Ledger | None = None,
        max_tokens: int = 16384,
        temperature: float | None = 0.2,
        top_p: float | None = None,
        max_retries: int = 6,
        base_delay_s: float = 2.0,
        max_delay_s: float = 60.0,
        transcript_dir: str | Path | None = None,
        client: Any = None,
        sleep: Callable[[float], None] = time.sleep,
        timeout_s: float = 600.0,
        cache_system: bool = True,
    ) -> None:
        self.model = model
        self.region = "anthropic-api"
        self.api_key = api_key if api_key is not None else os.environ.get("ANTHROPIC_API_KEY")
        self.base_url = base_url
        self.ledger = ledger
        self.max_tokens = max_tokens
        self.temperature = temperature
        self.top_p = top_p
        self.max_retries = max_retries
        self.base_delay_s = base_delay_s
        self.max_delay_s = max_delay_s
        self.transcript_dir = Path(transcript_dir) if transcript_dir else None
        self._client = client
        self._sleep = sleep
        self._timeout_s = timeout_s
        self._cache_system = cache_system
        self._seq = 0

    def _get_sdk_client(self) -> Any:
        if self._client is not None:
            return self._client
        try:
            import anthropic  # type: ignore
        except ImportError:
            return None
        if not self.api_key:
            raise RuntimeError(
                "ANTHROPIC_API_KEY is not set; export ANTHROPIC_API_KEY or pass api_key= / --provider bedrock"
            )
        kw: dict[str, Any] = {"api_key": self.api_key, "timeout": self._timeout_s, "max_retries": 0}
        if self.base_url != ANTHROPIC_API_URL:
            base = self.base_url
            if base.endswith("/v1/messages"):
                base = base[: -len("/v1/messages")]
            kw["base_url"] = base
        self._client = anthropic.Anthropic(**kw)
        return self._client

    def _call_once(self, payload: dict[str, Any]) -> dict[str, Any]:
        sdk = self._get_sdk_client()
        if sdk is not None:
            resp = sdk.messages.create(**payload)
            return resp.model_dump() if hasattr(resp, "model_dump") else dict(resp)

        if not self.api_key:
            raise RuntimeError(
                "ANTHROPIC_API_KEY is not set; export ANTHROPIC_API_KEY or pass api_key= / --provider bedrock"
            )

        req = urllib.request.Request(
            self.base_url,
            data=json.dumps(payload).encode("utf-8"),
            headers={
                "content-type": "application/json",
                "x-api-key": self.api_key,
                "anthropic-version": ANTHROPIC_VERSION,
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=self._timeout_s) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as exc:
            if not _is_retryable_anthropic(exc):
                body = ""
                try:
                    body = exc.read().decode("utf-8", "replace")[:500]
                except Exception:
                    pass
                raise RuntimeError(f"Anthropic API HTTP {exc.code}: {body or exc.reason}") from exc
            raise

    def chat(
        self,
        system: str,
        prompt: str,
        *,
        call_type: str = "coder",
        round_idx: int = 0,
        task_id: str | None = None,
    ) -> str:
        if self.ledger is not None and self.ledger.over_budget(task_id):
            s = self.ledger.summary(task_id)
            raise BudgetExceeded(
                f"budget reached for task={task_id!r} (usd={s['usd']:.4f}, tokens={s['tokens']})"
            )

        sys_block: Any = (
            [{"type": "text", "text": system, "cache_control": {"type": "ephemeral"}}]
            if (system and self._cache_system)
            else system
        )
        payload: dict[str, Any] = {
            "model": self.model,
            "max_tokens": self.max_tokens,
            "messages": [{"role": "user", "content": prompt}],
        }
        if system:
            payload["system"] = sys_block
        if self.temperature is not None:
            payload["temperature"] = self.temperature
        elif self.top_p is not None:
            payload["top_p"] = self.top_p

        t0 = time.monotonic()
        resp: dict[str, Any] | None = None
        for attempt in range(self.max_retries + 1):
            try:
                resp = self._call_once(payload)
                break
            except Exception as exc:
                if attempt >= self.max_retries or not _is_retryable_anthropic(exc):
                    raise
                delay = min(self.max_delay_s, self.base_delay_s * (2 ** attempt)) * (0.5 + random.random() * 0.5)
                self._sleep(delay)

        assert resp is not None
        latency_ms = (time.monotonic() - t0) * 1000.0
        blocks = resp.get("content") or []
        text = "".join(
            b.get("text", "") for b in blocks if isinstance(b, dict) and b.get("type", "text") == "text"
        )
        usage = resp.get("usage") or {}
        if self.ledger is not None:
            self.ledger.record(
                model=self.model,
                call_type=call_type,
                round_idx=round_idx,
                input_tokens=int(usage.get("input_tokens") or 0),
                output_tokens=int(usage.get("output_tokens") or 0),
                cache_read_tokens=int(usage.get("cache_read_input_tokens") or 0),
                cache_write_tokens=int(usage.get("cache_creation_input_tokens") or 0),
                latency_s=latency_ms / 1000.0,
                task_id=task_id,
            )

        if self.transcript_dir is not None:
            self._seq += 1
            self.transcript_dir.mkdir(parents=True, exist_ok=True)
            tpath = self.transcript_dir / f"{self._seq:03d}_r{round_idx:03d}_{call_type}.json"
            tpath.write_text(
                json.dumps(
                    {
                        "seq": self._seq,
                        "provider": self.provider_name,
                        "model": self.model,
                        "round": round_idx,
                        "call_type": call_type,
                        "system": system,
                        "prompt": prompt,
                        "reply": text,
                        "usage": usage,
                        "latency_ms": round(latency_ms, 1),
                    },
                    indent=2,
                ),
                encoding="utf-8",
            )
        return text


__all__ = ["AnthropicProvider"]
