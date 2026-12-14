"""Typed refusal and internal-error exceptions for KCert Session API."""
from __future__ import annotations

import copy
from typing import Any


class Rejected(ValueError):
    """Raised when the verified core refuses a program, rewrite, lowering, or build.

    Always leaves the parent Session untouched. Carries a structured ``diagnostic``
    dictionary and top-level ``code`` when available.
    """

    def __init__(
        self,
        reason: str,
        *,
        code: str | None = None,
        diagnostic: dict[str, Any] | None = None,
    ) -> None:
        super().__init__(reason)
        self.reason = reason
        self.diagnostic: dict[str, Any] | None = copy.deepcopy(diagnostic)
        if code is not None:
            self.code: str | None = code
        elif isinstance(self.diagnostic, dict) and isinstance(self.diagnostic.get("code"), str):
            self.code = self.diagnostic["code"]
        else:
            self.code = None


class InternalError(RuntimeError):
    """Raised when the extracted compiler fails internally (never a refusal)."""

    def __init__(self, message: str, *, exception: str | None = None) -> None:
        super().__init__(message)
        self.exception = exception
