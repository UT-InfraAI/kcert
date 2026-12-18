"""Proved Hopper (sm_90a) compute, epilogue, and cluster-multicast kernel emission.

Exposes the target-checked ``emit-hopper-wgmma`` wire operation backed by
``Kcert.Emit.HopperWgmmaPassesPrinter`` and ``Kcert.Core.HopperWgmmaPassesEmission``:
- ``pingpong-stmatrix``: 3-warpgroup ping-pong wgmma + setmaxnreg (40/232) + stmatrix + 2D FP16 TMA store
- ``fp16-ss``, ``fp16-rs``, ``fp16-rs-f16acc``: Hopper FP16 wgmma (SS / RS f32-acc / RS f16-acc)
- ``multicast-2x2``, ``multicast-4x2``, ``multicast-4x4``: 2D multi-CTA TMA cluster multicast + wgmma
"""
from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path
from typing import Any

from kcert.diagnostics import Rejected
from kcert.session import DEFAULT_CORE

ROOT = Path(__file__).resolve().parents[1]

HOPPER_WGMMA_VARIANTS = (
    "pingpong-stmatrix",
    "fp16-ss",
    "fp16-rs",
    "fp16-rs-f16acc",
    "multicast-2x2",
    "multicast-4x2",
    "multicast-4x4",
)


def _resolve_executable(executable: Path | str | None) -> Path:
    if executable is not None:
        return Path(executable)
    env = os.environ.get("KCERT_SOURCE_CORE")
    if env:
        return Path(env)
    native = ROOT / "outputs/public-native/source_core"
    return native if native.is_file() else DEFAULT_CORE


def emit_hopper_wgmma(
    variant: str,
    m: int,
    n: int,
    k: int,
    *,
    target: str = "h100@v0",
    symbol: str = "hopper_gemm",
    device: str = "cuda:0",
    executable: Path | str | None = None,
) -> dict[str, Any]:
    """Emit a proved Hopper (sm_90a) MLIR kernel and launch metadata via ``source_core``.

    Refuses non-Hopper targets (e.g. ``a100@v0``) and invalid tile/cluster geometries
    by raising :class:`kcert.diagnostics.Rejected`.
    """
    exe = _resolve_executable(executable)
    payload = {
        "operation": "emit-hopper-wgmma",
        "profile": target,
        "device": device,
        "variant": variant,
        "m": int(m),
        "n": int(n),
        "k": int(k),
        "symbol": symbol,
    }
    proc = subprocess.run(
        [str(exe)],
        input=json.dumps(payload),
        text=True,
        capture_output=True,
        check=True,
    )
    ans = json.loads(proc.stdout)
    if ans.get("ok") is not True:
        reason = str(ans.get("reason", "hopper-wgmma-rejected"))
        raise Rejected(
            f"Hopper WGMMA emission rejected ({reason}): target={target} variant={variant} shape=({m},{n},{k})",
            code=reason.replace("-", "_"),
            diagnostic={"reason": reason, "target": target, "variant": variant, "m": m, "n": n, "k": k},
        )
    return ans
