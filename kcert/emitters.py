"""Proved Wave 1D kernel emitters backed by extracted Coq soundness certificates.

Each helper dispatches through the sealed `source_core --worker` executable's
`emit-proved` operation so that every target-capability gate (e.g. `a100@v0`
refusing Hopper-only `bf16x2` add/sub/mul/tanh, INT8 WGMMA,
`mma.sp::ordered_metadata`, TMA reduce, cluster DSMEM, and `.cluster` scope)
is enforced inside the extracted Rocq core.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

from kcert.diagnostics import Rejected
from kcert.worker import shared_worker


@dataclass(frozen=True)
class ProvedEmission:
    """Verified GPU MLIR emission and launch metadata from a proved Coq emitter."""

    emitter: str
    target_profile: str
    architecture: str
    entry_point: str
    grid_dim: tuple[int, int, int]
    block_dim: tuple[int, int, int]
    argument_abi: tuple[str, ...]
    mlir: bytes
    assurance: dict[str, str]
    cluster_dim: tuple[int, int, int] | None = None


def _default_exe(executable: str | Path | None) -> Path:
    if executable is not None:
        return Path(executable).resolve()
    from kcert.session import DEFAULT_CORE

    return DEFAULT_CORE


def emit_proved(
    emitter: str,
    *,
    target: str = "a100@v0",
    executable: str | Path | None = None,
    timeout: float = 60.0,
    **params: Any,
) -> ProvedEmission:
    """Invoke a proved Coq emitter via `source_core --worker`."""
    exe = _default_exe(executable)
    worker = shared_worker(exe)
    req = {
        "operation": "emit-proved",
        "profile": target,
        "emitter": emitter,
        "params": params,
    }
    ans = worker.request(req, timeout=timeout)
    if not ans.get("ok"):
        reason = str(ans.get("reason", "target-capability-refused"))
        raise Rejected(
            f"Proved emitter {emitter!r} refused on {target!r}: {reason}",
            code=reason.replace("-", "_"),
            diagnostic={"code": reason, "emitter": emitter, "target": target, "params": params},
        )
    grid = ans["grid_dim"]
    block = ans["block_dim"]
    raw_cluster = ans.get("cluster_dim")
    cluster = (
        (int(raw_cluster[0]), int(raw_cluster[1]), int(raw_cluster[2]))
        if raw_cluster is not None
        else None
    )
    return ProvedEmission(
        emitter=str(ans["emitter"]),
        target_profile=str(ans["target_profile"]),
        architecture=str(ans["architecture"]),
        entry_point=str(ans["entry_point"]),
        grid_dim=(int(grid[0]), int(grid[1]), int(grid[2])),
        block_dim=(int(block[0]), int(block[1]), int(block[2])),
        argument_abi=tuple(str(x) for x in ans["argument_abi"]),
        mlir=str(ans["emission"]).encode("utf-8"),
        assurance={str(k): str(v) for k, v in ans["emission_assurance"].items()},
        cluster_dim=cluster,
    )


def emit_proved_a100_approx(
    op: str,
    *,
    n: int = 128,
    block: int = 64,
    entry: str = "a100_approx_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "a100_scalar_approx",
        target=target,
        executable=executable,
        entry=entry,
        op=op,
        n=int(n),
        block=int(block),
    )


def emit_proved_cache_hint_load(
    hints: Sequence[str],
    *,
    n: int = 128,
    block: int = 64,
    entry: str = "cache_hint_load_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "cache_hint_load",
        target=target,
        executable=executable,
        entry=entry,
        hints=[str(h) for h in hints],
        n=int(n),
        block=int(block),
    )


def emit_proved_cache_hint_cp_async(
    hints: Sequence[str],
    *,
    n_words: int = 64,
    entry: str = "cache_hint_cp_async_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "cache_hint_cp_async",
        target=target,
        executable=executable,
        entry=entry,
        hints=[str(h) for h in hints],
        n_words=int(n_words),
    )


def emit_proved_packed_fp16_alu(
    fmt: str,
    op: str,
    *,
    n_pairs: int = 64,
    block: int = 64,
    entry: str = "packed_fp16_alu_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "packed_fp16_alu",
        target=target,
        executable=executable,
        entry=entry,
        fmt=fmt,
        op=op,
        n_pairs=int(n_pairs),
        block=int(block),
    )


def emit_proved_cp_async_ring(
    *,
    cop: str = "ca",
    stages: int = 2,
    n_tiles: int = 4,
    chunks_per_tile: int = 8,
    g_len_bytes: int | None = None,
    entry: str = "cp_async_ring_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    if g_len_bytes is None:
        g_len_bytes = int(n_tiles) * int(chunks_per_tile) * 16
    return emit_proved(
        "cp_async_ring",
        target=target,
        executable=executable,
        entry=entry,
        cop=cop,
        stages=int(stages),
        n_tiles=int(n_tiles),
        chunks_per_tile=int(chunks_per_tile),
        g_len_bytes=int(g_len_bytes),
    )


def emit_proved_warp_compact(
    *,
    n_warps: int = 4,
    entry: str = "warp_compact_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "warp_compact",
        target=target,
        executable=executable,
        entry=entry,
        n_warps=int(n_warps),
    )


def emit_proved_int8_mma(
    *,
    sa: str = "s8",
    sb: str = "s8",
    m: int = 16,
    n: int = 8,
    k: int = 32,
    acc0_bound: int = 1000,
    entry: str = "int8_mma_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "int8_mma",
        target=target,
        executable=executable,
        entry=entry,
        sa=sa,
        sb=sb,
        m=int(m),
        n=int(n),
        k=int(k),
        acc0_bound=int(acc0_bound),
    )


def emit_proved_int8_wgmma(
    *,
    sa: str = "s8",
    sb: str = "s8",
    m: int = 64,
    n: int = 16,
    k: int = 32,
    acc0_bound: int = 1000,
    entry: str = "int8_wgmma_kernel",
    target: str = "h100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "int8_wgmma",
        target=target,
        executable=executable,
        entry=entry,
        sa=sa,
        sb=sb,
        m=int(m),
        n=int(n),
        k=int(k),
        acc0_bound=int(acc0_bound),
    )


def emit_proved_int4_mma(
    *,
    sa: str = "s4",
    sb: str = "s4",
    k_tiles: int = 1,
    acc0_bound: int = 1000,
    entry: str = "int4_mma_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "int4_mma",
        target=target,
        executable=executable,
        entry=entry,
        sa=sa,
        sb=sb,
        k_tiles=int(k_tiles),
        acc0_bound=int(acc0_bound),
    )


def emit_proved_sparse_mma(
    *,
    ordered_meta: bool = False,
    entry: str = "sparse_mma_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "sparse_mma",
        target=target,
        executable=executable,
        entry=entry,
        ordered_meta=bool(ordered_meta),
    )


def emit_proved_fp64_dmma(
    *,
    k_tiles: int = 1,
    entry: str = "fp64_dmma_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "fp64_dmma",
        target=target,
        executable=executable,
        entry=entry,
        k_tiles=int(k_tiles),
    )


def emit_proved_atomic_reduce(
    *,
    op: str = "add.f32",
    n_elems: int = 128,
    out_len: int = 16,
    block: int = 64,
    entry: str = "atomic_reduce_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "atomic_reduce",
        target=target,
        executable=executable,
        entry=entry,
        op=op,
        n_elems=int(n_elems),
        out_len=int(out_len),
        block=int(block),
    )


def emit_proved_tma_reduce(
    *,
    op: str = "add.f32",
    box_d0: int = 32,
    entry: str = "tma_reduce_kernel",
    target: str = "h100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "tma_reduce",
        target=target,
        executable=executable,
        entry=entry,
        op=op,
        box_d0=int(box_d0),
    )


def emit_proved_cluster_dsmem(
    *,
    mode: str = "ring",
    n_ctas: int = 4,
    entry: str = "cluster_dsmem_kernel",
    target: str = "h100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "cluster_dsmem",
        target=target,
        executable=executable,
        entry=entry,
        mode=mode,
        n_ctas=int(n_ctas),
    )


def emit_proved_scoped_sync(
    *,
    scope: str = "gpu",
    style: str = "direct",
    n_words: int = 8,
    entry: str = "scoped_sync_kernel",
    target: str = "a100@v0",
    executable: str | Path | None = None,
) -> ProvedEmission:
    return emit_proved(
        "scoped_sync",
        target=target,
        executable=executable,
        entry=entry,
        scope=scope,
        style=style,
        n_words=int(n_words),
    )


__all__ = [
    "ProvedEmission",
    "emit_proved",
    "emit_proved_a100_approx",
    "emit_proved_cache_hint_load",
    "emit_proved_cache_hint_cp_async",
    "emit_proved_packed_fp16_alu",
    "emit_proved_cp_async_ring",
    "emit_proved_warp_compact",
    "emit_proved_int8_mma",
    "emit_proved_int8_wgmma",
    "emit_proved_int4_mma",
    "emit_proved_sparse_mma",
    "emit_proved_fp64_dmma",
    "emit_proved_atomic_reduce",
    "emit_proved_tma_reduce",
    "emit_proved_cluster_dsmem",
    "emit_proved_scoped_sync",
]
