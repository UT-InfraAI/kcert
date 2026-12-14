"""TF32 operand premises shared by the L1, L2 and L3 exporters.

A guard-free TF32 kernel needs both operands finite, |x| < 2^54 and free of subnormals. The exporters
declare this as `values` clauses on public buffers. A clause on a buffer that an earlier stage writes is
NOT proved, and an entry-time caller check sees the buffer before that write. A runner must check every
premised buffer after the launch.

The compiler's premised TF32 printer has no `contraction.tf32_wgmma` case. If both operands of such a
stage carry a magnitude and a no-subnormal clause, it silently prints `mma.sync` or scalar code. So a
no-subnormal clause must never reach a buffer that a `contraction.tf32_wgmma` stage reads.
"""
from __future__ import annotations

import copy
from typing import Any, Iterable

POWER = 54
WGMMA_PASS = "contraction.tf32_wgmma"
WGMMA_MARKER = b"wgmma.mma_async"
# Single-pass TF32 `mma.sync` passes with a guard-free form. Their operands are arguments 0 and 1.
MMA_PASSES = frozenset({
    "contraction.tf32_mma", "contraction.tf32_mma_gemm", "contraction.tf32_mma_gemm_epilogue",
    "contraction.tf32_phase_staged", "contraction.tf32_window_narrow",
})
DIRECT_TILE = [128, 128, 16, 32, 64, 4, 2]


def operand_values(arguments: Iterable[int] = (0, 1), power: int = POWER) -> list[dict[str, Any]]:
    arguments = tuple(arguments)
    return [{"argument": a, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": power}
            for a in arguments] + [{"argument": a, "kind": "no-subnormal", "format": "f32"} for a in arguments]


def premised(contract: dict[str, Any], power: int = POWER) -> dict[str, Any]:
    """The contract with the operand premises on arguments 0 and 1. Existing clauses are replaced."""
    return {**copy.deepcopy(contract), "schema": "kcert.source-contract/v2", "values": operand_values(power=power)}


def requests(steps: Iterable[Any], passes: Iterable[str]) -> bool:
    passes = set(passes)
    return any(step[0] in passes for step in steps or ())


def liftable(clause: dict[str, Any], buffer: str, wgmma_reads: set[str]) -> bool:
    """Whether a stage clause may be declared on `buffer` (see the module docstring)."""
    return clause["kind"] != "no-subnormal" or buffer not in wgmma_reads
