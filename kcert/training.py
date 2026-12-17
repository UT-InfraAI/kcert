"""Verified LLM training backward & fused AdamW kernel emitters.

Dispatches through the extracted Rocq core's ``emit-training-bwd`` wire
operation backed by ``Kcert.Analyses.training.TrainingBackwardTheory``,
``Kcert.Emit.TrainingBackwardPrinter``, and
``Kcert.Core.TrainingBackwardEmission``.
"""
from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
from typing import Any

from kcert.diagnostics import Rejected
from kcert.worker import shared_worker

ROOT = Path(__file__).resolve().parents[1]

TRAINING_KERNEL_KINDS = (
    "rmsnorm_bwd",
    "layernorm_bwd",
    "cross_entropy_bwd",
    "flash_attn_bwd",
    "fused_adamw",
)


@dataclass(frozen=True)
class TrainingKernelEmission:
    """Verified training kernel MLIR emission and launch metadata."""

    kind: str
    entry_point: str
    mlir: bytes
    grid_dim: tuple[int, int, int]
    block_dim: tuple[int, int, int]
    argument_abi: tuple[str, ...]
    theorem: str
    target_profile: str
    architecture: str


def _resolve_executable(executable: str | Path | None) -> Path:
    if executable is not None:
        return Path(executable).resolve()
    env = os.environ.get("KCERT_SOURCE_CORE")
    if env:
        return Path(env).resolve()
    native = ROOT / "outputs/public-native/source_core"
    if native.is_file():
        return native
    from kcert.session import DEFAULT_CORE

    return DEFAULT_CORE


def emit_training_backward(
    kind: str,
    *,
    m: int,
    n: int = 1,
    d: int = 1,
    block_threads: int = 128,
    symbol: str | None = None,
    target: str = "a100@v0",
    arch: str | None = None,
    device: str = "cuda:0",
    executable: str | Path | None = None,
    timeout: float = 60.0,
) -> TrainingKernelEmission:
    """Invoke the proved ``emit-training-bwd`` wire operation via ``source_core --worker``."""
    exe = _resolve_executable(executable)
    worker = shared_worker(exe)
    req: dict[str, Any] = {
        "operation": "emit-training-bwd",
        "profile": target,
        "device": device,
        "kind": kind,
        "symbol": symbol if symbol is not None else kind,
        "m": int(m),
        "n": int(n),
        "d": int(d),
        "block_threads": int(block_threads),
    }
    if arch is not None:
        req["arch"] = arch
    ans = worker.request(req, timeout=timeout)
    if ans.get("ok") is not True:
        reason = str(ans.get("reason", "training-bwd-rejected"))
        raise Rejected(
            f"Training backward kernel {kind!r} refused on {target!r}: {reason}",
            code=reason.replace("-", "_"),
            diagnostic={
                "code": reason,
                "kind": kind,
                "target": target,
                "arch": arch,
                "m": m,
                "n": n,
                "d": d,
                "block_threads": block_threads,
            },
        )
    grid = ans["grid_dim"]
    block = ans["block_dim"]
    return TrainingKernelEmission(
        kind=str(ans["kind"]),
        entry_point=str(ans["entry_point"]),
        mlir=str(ans["mlir"]).encode("utf-8"),
        grid_dim=(int(grid[0]), int(grid[1]), int(grid[2])),
        block_dim=(int(block[0]), int(block[1]), int(block[2])),
        argument_abi=tuple(str(x) for x in ans["argument_abi"]),
        theorem=str(ans["theorem"]),
        target_profile=str(ans["target_profile"]),
        architecture=str(ans["architecture"]),
    )


def emit_rmsnorm_backward(
    rows: int,
    cols: int,
    *,
    block_threads: int = 128,
    symbol: str = "rmsnorm_bwd",
    target: str = "a100@v0",
    arch: str | None = None,
    executable: str | Path | None = None,
) -> TrainingKernelEmission:
    """Emit proved ``rmsnorm_bwd(x, weight, dy, rstd, dx, dweight)``."""
    return emit_training_backward(
        "rmsnorm_bwd",
        m=rows,
        n=cols,
        d=1,
        block_threads=block_threads,
        symbol=symbol,
        target=target,
        arch=arch,
        executable=executable,
    )


def emit_layernorm_backward(
    rows: int,
    cols: int,
    *,
    block_threads: int = 128,
    symbol: str = "layernorm_bwd",
    target: str = "a100@v0",
    arch: str | None = None,
    executable: str | Path | None = None,
) -> TrainingKernelEmission:
    """Emit proved ``layernorm_bwd(x, weight, dy, mean, rstd, dx, dweight, dbias)``."""
    return emit_training_backward(
        "layernorm_bwd",
        m=rows,
        n=cols,
        d=1,
        block_threads=block_threads,
        symbol=symbol,
        target=target,
        arch=arch,
        executable=executable,
    )


def emit_cross_entropy_backward(
    batch_rows: int,
    vocab_size: int,
    *,
    block_threads: int = 128,
    symbol: str = "cross_entropy_bwd",
    target: str = "a100@v0",
    arch: str | None = None,
    executable: str | Path | None = None,
) -> TrainingKernelEmission:
    """Emit proved ``cross_entropy_bwd(logits, targets, dlogits)``."""
    return emit_training_backward(
        "cross_entropy_bwd",
        m=batch_rows,
        n=vocab_size,
        d=1,
        block_threads=block_threads,
        symbol=symbol,
        target=target,
        arch=arch,
        executable=executable,
    )


def emit_flash_attn_backward(
    seq_q: int,
    seq_kv: int,
    head_dim: int,
    *,
    block_threads: int = 64,
    symbol: str = "flash_attn_bwd",
    target: str = "a100@v0",
    arch: str | None = None,
    executable: str | Path | None = None,
) -> TrainingKernelEmission:
    """Emit proved ``flash_attn_bwd(q, k, v, o, lse, do, dq, dk, dv, scale)``."""
    return emit_training_backward(
        "flash_attn_bwd",
        m=seq_q,
        n=seq_kv,
        d=head_dim,
        block_threads=block_threads,
        symbol=symbol,
        target=target,
        arch=arch,
        executable=executable,
    )


def emit_fused_adamw(
    num_params: int,
    *,
    block_threads: int = 256,
    symbol: str = "fused_adamw",
    target: str = "a100@v0",
    arch: str | None = None,
    executable: str | Path | None = None,
) -> TrainingKernelEmission:
    """Emit proved ``fused_adamw(params, grads, exp_avg, exp_avg_sq, lr, beta1, beta2, eps, weight_decay, bc1, bc2)``."""
    return emit_training_backward(
        "fused_adamw",
        m=num_params,
        n=1,
        d=1,
        block_threads=block_threads,
        symbol=symbol,
        target=target,
        arch=arch,
        executable=executable,
    )
