"""General MLIR front-end intake for ExtendedSourceIR (`f64`, bounded `scf.while`,
`memref.atomic_rmw`, and indirect/varlen `cu_seqlens`).

Parses real MLIR text via the pinned `mlir-opt` parser, extracts a structured
`ExtendedSourceIR` descriptor, verifies admission in the extracted Rocq core
(`admit-extended`), and obtains a proved GPU MLIR emission (`emit-extended`)
with a deterministic replay receipt.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
from typing import Any, Sequence

from kcert.diagnostics import Rejected
from kcert.program import parse_extended_program_mlir
from kcert.worker import shared_worker


@dataclass(frozen=True)
class ExtendedAdmissionResult:
    """Verified ExtendedSourceIR admission, deterministic replay receipt, and proved MLIR."""

    family: str
    entry_point: str
    target_profile: str
    architecture: str
    grid_dim: tuple[int, int, int]
    block_dim: tuple[int, int, int]
    argument_abi: tuple[str, ...]
    mlir: bytes
    assurance: dict[str, str]
    descriptor: dict[str, Any]
    normalization_receipt: dict[str, Any]
    replay_receipt: dict[str, Any]


def _default_exe(executable: str | Path | None) -> Path:
    if executable is not None:
        return Path(executable).resolve()
    from kcert.session import DEFAULT_CORE

    return DEFAULT_CORE


def _sha256_json(obj: Any) -> str:
    return hashlib.sha256(
        json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()


def admit_extended_mlir(
    mlir_src: str | bytes,
    *,
    target: str = "a100@v0",
    cu_seqlens: Sequence[int] | None = None,
    block: int = 64,
    phase_separated: bool = True,
    arch_override: str | None = None,
    executable: str | Path | None = None,
    timeout: float = 60.0,
) -> ExtendedAdmissionResult:
    """Parse, admit, and emit a proved GPU MLIR kernel for ExtendedSourceIR.

    Supports:
      - `f64` elementwise & ordered dot kernels (`memref<Nxf64>`)
      - bounded `scf.while` with mandatory positive `kcert.variant_bound`
      - phase-separated `memref.atomic_rmw` (`addf`, `addi`, `maxs`, `mins`)
      - varlen `cu_seqlens` ragged indirect gather-reduce (`0 = o_0 <= ... <= o_B <= total_tokens`)
    """
    descriptor, norm_receipt = parse_extended_program_mlir(mlir_src)
    family = str(descriptor["family"])
    entry = str(descriptor["entry"])
    params: dict[str, Any] = dict(descriptor["params"])
    params["block"] = int(block)

    if family == "atomic_rmw":
        params["phase_separated"] = bool(phase_separated)
    elif family == "varlen_indirect":
        if cu_seqlens is None:
            raise Rejected(
                "varlen_indirect kernel requires explicit cu_seqlens prefix-sum sequence",
                code="missing_cu_seqlens",
                diagnostic={"code": "missing_cu_seqlens", "family": family},
            )
        cu_list = [int(x) for x in cu_seqlens]
        expected_batches = int(params["batch_count"])
        if len(cu_list) != expected_batches + 1:
            raise Rejected(
                f"cu_seqlens length ({len(cu_list)}) must equal batch_count + 1 ({expected_batches + 1})",
                code="cu_seqlens_batch_count_mismatch",
                diagnostic={
                    "code": "cu_seqlens_batch_count_mismatch",
                    "family": family,
                    "cu_seqlens_len": len(cu_list),
                    "expected_len": expected_batches + 1,
                },
            )
        params["cu_seqlens"] = cu_list
    elif family == "f64":
        params.pop("ops", None)

    if arch_override is not None:
        params["arch"] = str(arch_override)

    exe = _default_exe(executable)
    worker = shared_worker(exe)

    admit_req = {
        "operation": "admit-extended",
        "profile": target,
        "family": family,
        "entry": entry,
        "params": params,
    }
    admit_ans = worker.request(admit_req, timeout=timeout)
    if admit_ans.get("admitted") is not True:
        raise Rejected(
            f"ExtendedSourceIR admission refused for {family!r} on {target!r}",
            code="extended_admission_rejected",
            diagnostic={"code": "extended_admission_rejected", "family": family, "target": target},
        )

    emit_req = {
        "operation": "emit-extended",
        "profile": target,
        "family": family,
        "entry": entry,
        "params": params,
    }
    emit_ans = worker.request(emit_req, timeout=timeout)

    mlir_bytes = str(emit_ans["emission"]).encode("utf-8")
    grid = emit_ans["grid_dim"]
    blk = emit_ans["block_dim"]
    assurance = {str(k): str(v) for k, v in emit_ans["emission_assurance"].items()}

    replay_payload = {
        "schema": "kcert.extended-replay/v1",
        "family": family,
        "entry_point": str(emit_ans["entry_point"]),
        "target_profile": str(emit_ans["target_profile"]),
        "architecture": str(emit_ans["architecture"]),
        "source_sha256": norm_receipt["source_sha256"],
        "canonical_sha256": norm_receipt["canonical_sha256"],
        "descriptor_sha256": norm_receipt["descriptor_sha256"],
        "params_sha256": _sha256_json(params),
        "emission_sha256": hashlib.sha256(mlir_bytes).hexdigest(),
        "admission_theorem": str(admit_ans["theorem"]),
        "emission_theorem": assurance.get("theorem", ""),
    }
    replay_payload["replay_identity"] = _sha256_json(replay_payload)

    return ExtendedAdmissionResult(
        family=family,
        entry_point=str(emit_ans["entry_point"]),
        target_profile=str(emit_ans["target_profile"]),
        architecture=str(emit_ans["architecture"]),
        grid_dim=(int(grid[0]), int(grid[1]), int(grid[2])),
        block_dim=(int(blk[0]), int(blk[1]), int(blk[2])),
        argument_abi=tuple(str(x) for x in emit_ans["argument_abi"]),
        mlir=mlir_bytes,
        assurance=assurance,
        descriptor=descriptor,
        normalization_receipt=norm_receipt,
        replay_receipt=replay_payload,
    )


__all__ = [
    "ExtendedAdmissionResult",
    "admit_extended_mlir",
]
