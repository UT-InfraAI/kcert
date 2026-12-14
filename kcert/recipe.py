"""kcert.recipe/v1 serialization, deserialization, and content-addressed blob store."""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import threading
from typing import Any

from runtime.file_digest import file_sha256

from kcert.diagnostics import Rejected

RECIPE_SCHEMA = "kcert.recipe/v1"
# Integer major version of the recipe schema, written as top-level ``schema_version``.
# Additive fields keep the version; a breaking change bumps it together with ``schema``.
# Recipes written before the field existed load as version 1 (#1634).
RECIPE_SCHEMA_VERSION = 1
# Build receipts (``manifest.json`` written by ``Session.build()``) follow the same rule.
BUILD_RECEIPT_SCHEMA = "kcert.build-receipt/v1"
BUILD_RECEIPT_SCHEMA_VERSION = 1

_DIGEST_CACHE: dict[tuple[str, int, int], str] = {}
_DIGEST_LOCK = threading.Lock()


def cached_file_sha256(path: Path | str) -> str:
    """Process-memoized SHA-256 keyed by (resolved_path, mtime_ns, size)."""
    resolved = Path(path).resolve()
    st = resolved.stat()
    key = (str(resolved), st.st_mtime_ns, st.st_size)
    with _DIGEST_LOCK:
        hit = _DIGEST_CACHE.get(key)
        if hit is not None:
            return hit
    digest = file_sha256(resolved)
    with _DIGEST_LOCK:
        _DIGEST_CACHE[key] = digest
    return digest


def canonical_json_bytes(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode("ascii")


def sha256_json(value: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(value)).hexdigest()


def check_schema_version(
    data: dict[str, Any], *, supported: int, code: str, kind: str
) -> int:
    """Return ``data``'s integer ``schema_version`` (absent means 1) or refuse an unsupported one."""
    version = data.get("schema_version", 1)
    if isinstance(version, bool) or not isinstance(version, int) or version != supported:
        raise Rejected(
            f"Unsupported {kind} schema_version: {version!r} (this kcert reads {supported})",
            code=code,
            diagnostic={
                "code": code,
                "detail": f"Expected {kind} schema_version {supported} (or none), got {version!r}",
                "schema_version": version,
                "supported_schema_version": supported,
            },
        )
    return version


def build_recipe(
    *,
    problem_identity: str,
    compiler_sha256: str,
    pins_sha256: str,
    target: str,
    allowed_policies: tuple[str, ...],
    blobs: dict[str, Any],
    steps: list[dict[str, Any]],
) -> dict[str, Any]:
    return {
        "schema": RECIPE_SCHEMA,
        "schema_version": RECIPE_SCHEMA_VERSION,
        "problem_identity": problem_identity,
        "compiler_sha256": compiler_sha256,
        "pins_sha256": pins_sha256,
        "target": target,
        "allowed_policies": list(allowed_policies),
        "blobs": copy.deepcopy(blobs),
        "steps": copy.deepcopy(steps),
    }


def load_recipe(recipe: dict[str, Any] | Path | str) -> dict[str, Any]:
    data = copy.deepcopy(recipe) if isinstance(recipe, dict) else json.loads(Path(recipe).read_text(encoding="utf-8"))
    if not isinstance(data, dict) or data.get("schema") != RECIPE_SCHEMA:
        raise Rejected(
            f"Unsupported recipe schema: {data.get('schema') if isinstance(data, dict) else type(data).__name__}",
            code="invalid_recipe",
            diagnostic={"code": "invalid_recipe", "detail": "Expected kcert.recipe/v1"},
        )
    if not isinstance(data.get("steps"), list) or not isinstance(data.get("blobs", {}), dict):
        raise Rejected(
            "Malformed recipe: missing steps list or blobs dict",
            code="invalid_recipe",
            diagnostic={"code": "invalid_recipe", "detail": "Recipe requires 'steps' list and 'blobs' object"},
        )
    data["schema_version"] = check_schema_version(
        data, supported=RECIPE_SCHEMA_VERSION, code="invalid_recipe", kind="recipe"
    )
    return data


def verify_blob(blobs: dict[str, Any], digest: str) -> Any:
    if digest not in blobs:
        raise Rejected(
            f"Recipe references missing blob {digest}",
            code="missing_blob",
            diagnostic={"code": "missing_blob", "detail": f"Blob {digest} absent from recipe.blobs"},
        )
    blob = blobs[digest]
    actual = sha256_json(blob)
    if actual != digest:
        raise Rejected(
            f"Recipe blob digest mismatch for {digest} (got {actual})",
            code="blob_digest_mismatch",
            diagnostic={"code": "blob_digest_mismatch", "detail": f"Expected {digest}, got {actual}"},
        )
    return copy.deepcopy(blob)
