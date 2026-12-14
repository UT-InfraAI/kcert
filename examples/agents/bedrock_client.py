"""AWS Bedrock Converse client with retry/backoff, usage ledger and a per-task dollar breaker.

``BedrockClient.chat(system, prompt, call_type=..., round_idx=...)`` returns the reply text and
appends one row to the ledger. boto3 is imported lazily, so the module (and tests that inject a
fake ``client``) work without it.
"""
from __future__ import annotations

import argparse
import json
import random
import sys
import time
from pathlib import Path
from typing import Any, Callable

try:  # package import (python -m examples.agents...) or flat import (tests, scripts)
    from .ledger import Ledger
except ImportError:  # pragma: no cover
    from ledger import Ledger  # type: ignore

RETRY_ERROR_CODES = frozenset({
    "ThrottlingException", "TooManyRequestsException", "ServiceUnavailableException",
    "InternalServerException", "ModelTimeoutException", "ModelNotReadyException",
    "RequestTimeout", "RequestTimeoutException",
})
_RETRY_EXC_NAMES = frozenset({
    "EndpointConnectionError", "ConnectionClosedError", "ReadTimeoutError", "ConnectTimeoutError",
    "ConnectionError", "ProxyConnectionError",
})


class BudgetExceeded(RuntimeError):
    """Raised before a call when the task's ledger USD/token total has crossed the threshold."""


def is_retryable(exc: BaseException) -> bool:
    """ThrottlingException, 5xx and transient connection errors (duck-typed on botocore errors)."""
    resp = getattr(exc, "response", None)
    if isinstance(resp, dict):
        code = (resp.get("Error") or {}).get("Code")
        status = (resp.get("ResponseMetadata") or {}).get("HTTPStatusCode")
        if code in RETRY_ERROR_CODES:
            return True
        if isinstance(status, int) and status >= 500:
            return True
        return False
    return type(exc).__name__ in _RETRY_EXC_NAMES


def extract_text(response: dict[str, Any]) -> str:
    blocks = (((response.get("output") or {}).get("message") or {}).get("content")) or []
    return "".join(b["text"] for b in blocks if isinstance(b, dict) and "text" in b)


class BedrockClient:
    def __init__(
        self,
        model: str,
        region: str = "us-east-1",
        *,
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
    ) -> None:
        self.model, self.region = model, region
        self.ledger = ledger
        self.max_tokens, self.temperature, self.top_p = max_tokens, temperature, top_p
        self.max_retries, self.base_delay_s, self.max_delay_s = max_retries, base_delay_s, max_delay_s
        self.transcript_dir = Path(transcript_dir) if transcript_dir else None
        self._sleep = sleep
        self._seq = 0
        self._client = client
        self._timeout_s = timeout_s
        self._cache_system = True

    @property
    def client(self) -> Any:
        if self._client is None:
            import boto3
            from botocore.config import Config
            # our own retry loop does the backoff; disable botocore's so retries are not multiplied
            cfg = Config(retries={"max_attempts": 1, "mode": "standard"},
                         read_timeout=self._timeout_s, connect_timeout=30)
            self._client = boto3.client("bedrock-runtime", region_name=self.region, config=cfg)
        return self._client

    def _backoff(self, attempt: int) -> float:
        return min(self.max_delay_s, self.base_delay_s * (2 ** attempt)) * (0.5 + random.random() / 2)

    def _converse(self, system: str, prompt: str) -> tuple[dict[str, Any], int]:
        def _build_kwargs() -> dict[str, Any]:
            inference: dict[str, Any] = {"maxTokens": self.max_tokens}
            if self.temperature is not None:
                inference["temperature"] = self.temperature
            if self.top_p is not None:
                inference["topP"] = self.top_p
            kw: dict[str, Any] = {
                "modelId": self.model,
                "messages": [{"role": "user", "content": [{"text": prompt}]}],
                "inferenceConfig": inference,
            }
            if system:
                sys_blocks: list[dict[str, Any]] = [{"text": system}]
                if self._cache_system and len(system) >= 4000:
                    sys_blocks.append({"cachePoint": {"type": "default"}})
                kw["system"] = sys_blocks
            return kw

        kwargs = _build_kwargs()
        retries = 0
        while True:
            try:
                return self.client.converse(**kwargs), retries
            except Exception as exc:  # noqa: BLE001
                resp = getattr(exc, "response", None)
                code = (resp.get("Error") or {}).get("Code") if isinstance(resp, dict) else None
                msg = str(exc).lower()
                if code in ("ValidationException", "AccessDeniedException"):
                    dropped = []
                    if self._cache_system and ("cachepoint" in msg or "prompt caching" in msg or "cache" in msg):
                        self._cache_system = False
                        dropped.append("cachePoint")
                    if code == "ValidationException" and ("deprecated" in msg or "not supported" in msg):
                        if self.temperature is not None and "temperature" in msg:
                            self.temperature = None
                            dropped.append("temperature")
                        if self.top_p is not None and ("top_p" in msg or "topp" in msg):
                            self.top_p = None
                            dropped.append("topP")
                    if dropped:
                        print(f"[bedrock] omitting unsupported parameter(s) {', '.join(dropped)} for {self.model}",
                              file=sys.stderr)
                        kwargs = _build_kwargs()
                        continue
                if not is_retryable(exc) or retries >= self.max_retries:
                    raise
                delay = self._backoff(retries)
                print(f"[bedrock] retryable error ({type(exc).__name__}); retry {retries + 1}/"
                      f"{self.max_retries} in {delay:.1f}s", file=sys.stderr)
                self._sleep(delay)
                retries += 1

    def chat(
        self,
        system: str,
        prompt: str,
        *,
        call_type: str = "coder",
        round_idx: int = -1,
        task_id: str | None = None,
    ) -> str:
        if self.ledger is not None and self.ledger.over_budget(task_id):
            raise BudgetExceeded(
                f"task {task_id or self.ledger.task_id}: budget reached {self.ledger.summary(task_id)}")
        t0 = time.monotonic()
        resp, retries = self._converse(system, prompt)
        wall = time.monotonic() - t0
        usage = resp.get("usage") or {}
        latency_ms = (resp.get("metrics") or {}).get("latencyMs")
        text = extract_text(resp)
        row = None
        if self.ledger is not None:
            row = self.ledger.record(
                model=self.model, call_type=call_type, round_idx=round_idx, task_id=task_id,
                input_tokens=usage.get("inputTokens", 0),
                output_tokens=usage.get("outputTokens", 0),
                cache_read_tokens=usage.get("cacheReadInputTokens", 0),
                cache_write_tokens=usage.get("cacheWriteInputTokens", 0),
                latency_s=wall,
                api_latency_ms=latency_ms,
                retries=retries,
                stop_reason=resp.get("stopReason"),
            )
        if resp.get("stopReason") == "max_tokens":
            print(f"[bedrock] WARNING: output truncated at max_tokens={self.max_tokens}", file=sys.stderr)
        self._archive(system, prompt, text, call_type, round_idx, row, resp)
        return text

    def _archive(self, system: str, prompt: str, text: str, call_type: str, round_idx: int,
                 row: dict[str, Any] | None, resp: dict[str, Any]) -> None:
        if self.transcript_dir is None:
            return
        self.transcript_dir.mkdir(parents=True, exist_ok=True)
        self._seq += 1
        out = self.transcript_dir / f"{self._seq:03d}_r{round_idx:03d}_{call_type}.json"
        out.write_text(json.dumps({
            "model": self.model, "region": self.region, "call_type": call_type,
            "round_idx": round_idx, "system": system, "prompt": prompt, "reply": text,
            "stop_reason": resp.get("stopReason"), "usage": resp.get("usage"), "ledger_row": row,
        }, indent=2), encoding="utf-8")


def _main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="One-shot Bedrock Converse call (connectivity check)")
    ap.add_argument("--model", required=True)
    ap.add_argument("--region", default="us-east-1")
    ap.add_argument("--prompt", default="Reply with the single word: ok")
    ap.add_argument("--max-tokens", type=int, default=16)
    ap.add_argument("--temperature", type=float, default=None)
    ap.add_argument("--ledger", default="usage.jsonl")
    ap.add_argument("--price-table", default=None)
    a = ap.parse_args(argv)
    led = Ledger(a.ledger, task_id="ping", price_table_path=a.price_table)
    c = BedrockClient(a.model, a.region, ledger=led, max_tokens=a.max_tokens, temperature=a.temperature)
    print(c.chat("", a.prompt, call_type="coder", round_idx=0))
    print(json.dumps(led.rows()[-1]))
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
