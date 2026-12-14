"""AWS Bedrock Converse provider (lazy boto3 import)."""
from __future__ import annotations

from pathlib import Path
from typing import Any, Callable

from ..bedrock_client import BedrockClient
from .base import DEFAULT_PRICE_TABLE, Ledger


class BedrockProvider(BedrockClient):
    """Thin subclass of `BedrockClient` using `examples/agents/prices.json` by default."""

    provider_name = "bedrock"

    def __init__(
        self,
        model: str = "global.anthropic.claude-sonnet-5-5",
        *,
        region: str = "us-east-1",
        ledger: Ledger | None = None,
        max_tokens: int = 16384,
        temperature: float | None = 0.2,
        top_p: float | None = None,
        max_retries: int = 6,
        transcript_dir: str | Path | None = None,
        client: Any = None,
        sleep: Callable[[float], None] | None = None,
        timeout_s: float = 600.0,
    ) -> None:
        kw: dict[str, Any] = dict(
            model=model,
            region=region,
            ledger=ledger,
            max_tokens=max_tokens,
            temperature=temperature,
            top_p=top_p,
            max_retries=max_retries,
            transcript_dir=transcript_dir,
            client=client,
            timeout_s=timeout_s,
        )
        if sleep is not None:
            kw["sleep"] = sleep
        super().__init__(**kw)


__all__ = ["BedrockProvider", "DEFAULT_PRICE_TABLE"]
