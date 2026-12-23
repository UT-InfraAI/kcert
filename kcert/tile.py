"""Generic Scratchpad Tile compilation API for AWS Trainium and Google TPU.

Provides the target-agnostic, workload-agnostic front-end for KCert's unified
``tile.compile`` subgraph lowering:
  - :data:`VALID_TILE_POLICIES`: minimal two-state numerical policy
    (``"exact"`` or ``"bounded"``), matching ``ScratchpadTileIR.tile_numerical_policy``.
  - :class:`TileSchedule`: immutable 12-field schedule specification matching
    ``TileSchedulePasses.tile_schedule_spec`` 1-to-1.
  - :func:`lower_tile`: single generic entry point routing 1-stage tile lowering
    and multi-stage scratchpad fusion through ``Session.lower_subgraph(..., family="tile.compile")``.

All legality, numerical policy, scratchpad allocation, and backend codegen
checks remain inside KCert's sealed Rocq core (``source_core``).
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Sequence, TYPE_CHECKING

if TYPE_CHECKING:
    from kcert.session import Session

TILE_SUBGRAPH_FAMILY: str = "tile.compile"
VALID_TILE_POLICIES: tuple[str, ...] = ("exact", "bounded")

_LEGACY_POLICY_PREFIXES: tuple[str, ...] = ("trn1-", "trn2-", "tpu-")


def validate_tile_policy(policy: str) -> str:
    """Validate that ``policy`` is one of :data:`VALID_TILE_POLICIES`.

    Rejects any legacy target- or workload-scoped policy names (such as
    ``"trn1-*"``, ``"trn2-*"``, or ``"tpu-*"``) with a clear ``ValueError``.
    """
    if not isinstance(policy, str):
        raise ValueError(
            f"Tile numerical policy must be a string in {VALID_TILE_POLICIES!r}, "
            f"got {type(policy).__name__}"
        )
    if policy in VALID_TILE_POLICIES:
        return policy
    if policy.startswith(_LEGACY_POLICY_PREFIXES):
        raise ValueError(
            f"Legacy workload-scoped policy {policy!r} is not supported by tile.compile; "
            f"use one of {VALID_TILE_POLICIES!r}"
        )
    raise ValueError(
        f"Invalid tile numerical policy {policy!r}; expected one of {VALID_TILE_POLICIES!r}"
    )


def _require_int(name: str, value: Any) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"TileSchedule.{name} must be an integer, got {value!r}")
    return value


def _require_bool(name: str, value: Any) -> bool:
    if not isinstance(value, bool):
        raise ValueError(f"TileSchedule.{name} must be a bool, got {value!r}")
    return value


@dataclass(frozen=True)
class TileSchedule:
    """Immutable schedule specification matching ``TileSchedulePasses.tile_schedule_spec`` 1-to-1.

    Fields control generic scratchpad tiling, buffering, accumulator banking,
    engine splitting/offloading, and target-gated hardware extensions. Target
    legality (e.g., ``spmd_lnc2`` / ``fp8_double_row`` requiring ``trn2@v0``, or
    dual-engine / scalar-offload flags requiring Trainium) is enforced in Rocq
    by ``TileSchedulePasses.tile_schedule_target_legalb``.
    """

    superblock_m: int = 1
    superblock_n: int = 1
    double_buffer: bool = False
    psum_banks: int = 1
    hoist_readonly: bool = False
    dual_engine_split: int | None = None
    offload_ve_to_se: bool = False
    pack_128: bool = False
    fuse_exp_scale: bool = False
    spmd_lnc2: bool = False
    fp8_double_row: bool = False
    sbuf_ssa_unpin: bool = False

    def __post_init__(self) -> None:
        sm = _require_int("superblock_m", self.superblock_m)
        sn = _require_int("superblock_n", self.superblock_n)
        banks = _require_int("psum_banks", self.psum_banks)

        if sm < 1:
            raise ValueError(f"TileSchedule.superblock_m must be >= 1, got {sm}")
        if sn < 1:
            raise ValueError(f"TileSchedule.superblock_n must be >= 1, got {sn}")
        if not (1 <= banks <= 8):
            raise ValueError(f"TileSchedule.psum_banks must be in [1, 8], got {banks}")

        if self.dual_engine_split is not None:
            split = _require_int("dual_engine_split", self.dual_engine_split)
            if not (0 <= split <= 8):
                raise ValueError(
                    f"TileSchedule.dual_engine_split must be in [0, 8], got {split}"
                )

        _require_bool("double_buffer", self.double_buffer)
        _require_bool("hoist_readonly", self.hoist_readonly)
        _require_bool("offload_ve_to_se", self.offload_ve_to_se)
        _require_bool("pack_128", self.pack_128)
        _require_bool("fuse_exp_scale", self.fuse_exp_scale)
        _require_bool("spmd_lnc2", self.spmd_lnc2)
        _require_bool("fp8_double_row", self.fp8_double_row)
        _require_bool("sbuf_ssa_unpin", self.sbuf_ssa_unpin)

    def to_params(self, *, symbol: str | None = None) -> dict[str, Any]:
        """Convert to flat JSON-serializable parameters for ``source_core``."""
        params: dict[str, Any] = {
            "superblock_m": self.superblock_m,
            "superblock_n": self.superblock_n,
            "double_buffer": self.double_buffer,
            "psum_banks": self.psum_banks,
            "hoist_readonly": self.hoist_readonly,
            "offload_ve_to_se": self.offload_ve_to_se,
            "pack_128": self.pack_128,
            "fuse_exp_scale": self.fuse_exp_scale,
            "spmd_lnc2": self.spmd_lnc2,
            "fp8_double_row": self.fp8_double_row,
            "sbuf_ssa_unpin": self.sbuf_ssa_unpin,
        }
        if self.dual_engine_split is not None:
            params["dual_engine_split"] = self.dual_engine_split
        if symbol is not None:
            if not isinstance(symbol, str) or not symbol.strip():
                raise ValueError(f"symbol must be a non-empty string, got {symbol!r}")
            params["symbol"] = symbol
        return params


def _normalize_stages(stages: str | Sequence[str]) -> str | list[str]:
    if isinstance(stages, str):
        if not stages.strip():
            raise ValueError("stages must be a non-empty stage ID or sequence of stage IDs")
        return stages
    if isinstance(stages, (bytes, bytearray)):
        raise ValueError("stages must be a stage ID string or sequence of strings, not bytes")
    stage_list = list(stages)
    if not stage_list:
        raise ValueError("stages must contain at least one stage ID")
    for idx, sid in enumerate(stage_list):
        if not isinstance(sid, str) or not sid.strip():
            raise ValueError(f"stages[{idx}] must be a non-empty string, got {sid!r}")
    return stage_list


def lower_tile(
    session: Session,
    stages: str | Sequence[str],
    *,
    schedule: TileSchedule | None = None,
    policy: str = "bounded",
    symbol: str | None = None,
) -> Session:
    """Lower one or more contiguous ``@pipeline`` stages via ``tile.compile``.

    Single generic entry point for both 1-stage tile lowering and multi-stage
    scratchpad fusion on Trainium (``trn1@v0``, ``trn2@v0``) and TPU
    (``tpu_v5e@v0``, ``tpu_v6e@v0``). Zero workload-specific names or dispatch.
    """
    eff_policy = validate_tile_policy(policy)
    stage_arg = _normalize_stages(stages)
    sched = TileSchedule() if schedule is None else schedule
    if not isinstance(sched, TileSchedule):
        raise ValueError(
            f"schedule must be a TileSchedule or None, got {type(sched).__name__}"
        )
    params = sched.to_params(symbol=symbol)
    return session.lower_subgraph(
        stage_arg,
        family=TILE_SUBGRAPH_FAMILY,
        policy=eff_policy,
        **params,
    )


__all__ = [
    "TILE_SUBGRAPH_FAMILY",
    "VALID_TILE_POLICIES",
    "TileSchedule",
    "lower_tile",
    "validate_tile_policy",
]
