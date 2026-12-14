"""Provider registry and factory (`anthropic`, `bedrock`, or `auto`)."""
from __future__ import annotations

import os
from pathlib import Path
from typing import Any, Callable

from .anthropic import AnthropicProvider
from .base import BudgetExceeded, DEFAULT_BUDGET_USD, DEFAULT_PRICE_TABLE, LLMProvider, Ledger, load_price_table
from .bedrock import BedrockProvider

ProviderFactory = Callable[..., LLMProvider]

_PROVIDERS: dict[str, ProviderFactory] = {
    "anthropic": AnthropicProvider,
    "bedrock": BedrockProvider,
}

DEFAULT_MODELS: dict[str, str] = {
    "anthropic": "claude-sonnet-4-5-20250929",
    "bedrock": "global.anthropic.claude-sonnet-5-5",
}


def register_provider(name: str, factory: ProviderFactory) -> None:
    _PROVIDERS[name] = factory


def list_providers() -> list[str]:
    return sorted(_PROVIDERS)


def resolve_provider_name(provider: str = "auto", model: str | None = None) -> str:
    if provider != "auto":
        if provider not in _PROVIDERS:
            raise ValueError(f"Unknown provider {provider!r}; available: {list_providers()}")
        return provider
    if model and model.startswith(("global.", "us.", "eu.", "apac.", "jp.", "au.", "us-gov.", "anthropic.", "openai.")):
        return "bedrock"
    if os.environ.get("ANTHROPIC_API_KEY"):
        return "anthropic"
    return "bedrock"


def create_provider(
    provider: str = "auto",
    *,
    model: str | None = None,
    region: str = "us-east-1",
    api_key: str | None = None,
    ledger: Ledger | None = None,
    max_tokens: int = 16384,
    temperature: float | None = 0.2,
    top_p: float | None = None,
    transcript_dir: str | Path | None = None,
    client: Any = None,
) -> LLMProvider:
    name = resolve_provider_name(provider, model)
    resolved_model = model or DEFAULT_MODELS.get(name, DEFAULT_MODELS["anthropic"])
    factory = _PROVIDERS[name]
    kw: dict[str, Any] = dict(
        model=resolved_model,
        ledger=ledger,
        max_tokens=max_tokens,
        temperature=temperature,
        top_p=top_p,
        transcript_dir=transcript_dir,
        client=client,
    )
    if name == "bedrock":
        kw["region"] = region
    elif name == "anthropic" and api_key is not None:
        kw["api_key"] = api_key
    return factory(**kw)


__all__ = [
    "AnthropicProvider",
    "BedrockProvider",
    "BudgetExceeded",
    "DEFAULT_BUDGET_USD",
    "DEFAULT_MODELS",
    "DEFAULT_PRICE_TABLE",
    "LLMProvider",
    "Ledger",
    "create_provider",
    "list_providers",
    "load_price_table",
    "register_provider",
    "resolve_provider_name",
]
