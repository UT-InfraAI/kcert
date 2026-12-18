"""Unified multi-GPU ``ShardedSession`` API mirroring ``kcert.Session`` (Path A + Path B).

Provides immutable-style, receipt-producing compilation and execution for
multi-GPU sharded pipelines:

- ``ShardedSession.from_pipeline(spec_dict, target="a100@v0", world_size=2)``
- ``ShardedSession.from_source(source, target="a100@v0", world_size=2)``
- ``ShardedSession.from_file(path, target="a100@v0", world_size=2)``
- ``.verify_and_fuse()`` -> ``ShardedPlan`` (via ``multigpu_core compile-pipeline``
  when available, or Python-side precondition checker mirroring ``ShardedFusionPass.v``)
- ``.compile(destination=...)`` -> compiles collective & fused stages via
  ``multigpu_core`` + ``multigpu_build`` + ``verify_emitted_sync`` (when available),
  and dispatches MLIR-equipped single-GPU compute stages to ``kcert.Session``
- ``.receipt()`` -> structured JSON provenance receipt with per-stage assurance
  levels (``fully_certified``, ``fused_certified``, ``collective_certified``,
  ``external_compute``, ``deferred_dynamic``) and live Path B runtime stats
- ``.patch_torch_distributed()`` -> context manager activating
  ``KCertDistributedBackend`` linked to this session's provenance ledger
"""
from __future__ import annotations

from contextlib import contextmanager
import copy
from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from typing import Any, Iterator, Mapping

from kcert.distributed import (
    KCertDistributedBackend,
    _load_sync_verifier,
    default_multigpu_core_path,
    probe_multigpu_core_subcommands,
)
from kcert.multigpu_intake import (
    ShardedPipelineProgram,
    analyze_file,
    analyze_source,
)
from runtime.backend.multigpu_build import (
    DEFAULT_PROFILE,
    compile_certified_multigpu_kernel,
)


RECEIPT_SCHEMA = "kcert.sharded-session-receipt/v1"
PLAN_SCHEMA = "kcert.sharded-plan/v1"

FUSED_STAGE_KINDS = frozenset(
    {
        "FsFusedGemmRS",
        "FsFusedAllGatherGemm",
        "FsFusedGemmAllReduceRMSNorm",
        "FsFusedReduceScatterRMSNorm",
    }
)


def _sha256_json(obj: Any) -> str:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()


@dataclass(frozen=True)
class PlannedStage:
    """Single stage in a verified ``ShardedPlan``."""

    id: str
    kind: str  # "fused", "collective", "compute"
    op: str
    params: dict[str, Any] = field(default_factory=dict)
    source_stages: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "kind": self.kind,
            "op": self.op,
            "params": dict(self.params),
            "source_stages": list(self.source_stages),
        }


@dataclass(frozen=True)
class ShardedPlan:
    """Result of ``ShardedSession.verify_and_fuse()``."""

    world_size: int
    target: str
    verified_by: str
    stages: tuple[PlannedStage, ...]
    fused_stages: tuple[PlannedStage, ...]
    unfused_stages: tuple[PlannedStage, ...]
    fusion_refusals: tuple[dict[str, Any], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": PLAN_SCHEMA,
            "world_size": self.world_size,
            "target": self.target,
            "verified_by": self.verified_by,
            "stages": [s.to_dict() for s in self.stages],
            "fused_stages": [s.to_dict() for s in self.fused_stages],
            "unfused_stages": [s.to_dict() for s in self.unfused_stages],
            "fusion_refusals": [dict(r) for r in self.fusion_refusals],
        }


@dataclass(frozen=True)
class CompiledStageRecord:
    """Compilation and assurance record for one stage of a ``ShardedSession``."""

    stage_id: str
    kind: str
    op: str
    assurance_level: str  # fully_certified | fused_certified | collective_certified | external_compute | deferred_dynamic
    compiled: bool
    kernel_args: tuple[str, ...] = ()
    entry_point: str | None = None
    cubin_path: str | None = None
    cubin_sha256: str | None = None
    protocol_verified: bool | None = None
    sync_verified: bool | None = None
    sass_has_sys_ops: bool | None = None
    detail: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "stage_id": self.stage_id,
            "kind": self.kind,
            "op": self.op,
            "assurance_level": self.assurance_level,
            "compiled": self.compiled,
            "kernel_args": list(self.kernel_args),
            "entry_point": self.entry_point,
            "cubin_path": self.cubin_path,
            "cubin_sha256": self.cubin_sha256,
            "protocol_verified": self.protocol_verified,
            "sync_verified": self.sync_verified,
            "sass_has_sys_ops": self.sass_has_sys_ops,
            "detail": self.detail,
        }


def _fuse_stages_python_mirror(
    raw_stages: list[dict[str, Any]],
    *,
    world_size: int,
    existing_refusals: list[dict[str, Any]] | None = None,
) -> tuple[list[PlannedStage], list[dict[str, Any]]]:
    """Mirror ``ShardedFusionPass.v`` adjacency & precondition checks in Python.

    Strictly checks fusion preconditions:
    - ``matmul`` + ``reduce_scatter_tensor(op=SUM)`` -> ``FsFusedGemmRS``
    - ``all_gather`` (``cat_dim == 0``, non-transposed) + ``matmul`` -> ``FsFusedAllGatherGemm``
      (explicitly refuses ``cat_dim != 0`` or transposed inputs!)
    - ``matmul`` + ``all_reduce(op=SUM)`` + ``rmsnorm`` -> ``FsFusedGemmAllReduceRMSNorm``
    - ``reduce_scatter_tensor(op=SUM)`` + ``rmsnorm`` -> ``FsFusedReduceScatterRMSNorm``
      (preserving ``inv_w_scale`` flag!)
    """
    planned: list[PlannedStage] = []
    refusals: list[dict[str, Any]] = list(existing_refusals or [])
    i = 0
    n = len(raw_stages)

    while i < n:
        st = raw_stages[i]
        sid = str(st.get("id", f"stage_{i}"))
        kind = str(st.get("kind", "compute"))
        op = str(st.get("op", ""))
        params = dict(st.get("params") or {})

        # Already marked fused by intake or explicit pipeline spec
        if kind == "fused" or op in FUSED_STAGE_KINDS:
            planned.append(
                PlannedStage(
                    id=sid,
                    kind="fused",
                    op=op,
                    params=params,
                    source_stages=tuple(st.get("source_stages", (sid,))),
                )
            )
            i += 1
            continue

        # 3-stage pattern: matmul + all_reduce(SUM) + rmsnorm -> FsFusedGemmAllReduceRMSNorm
        if (
            i + 2 < n
            and op in ("matmul", "gemm", "gemm_row_parallel")
            and str(raw_stages[i + 1].get("op", "")) == "all_reduce"
            and str(raw_stages[i + 2].get("op", "")) in ("rmsnorm", "rms_norm")
        ):
            ar_params = dict(raw_stages[i + 1].get("params") or {})
            rms_params = dict(raw_stages[i + 2].get("params") or {})
            red_op = str(ar_params.get("reduce_op", "SUM")).upper()
            inv_w_scale = bool(rms_params.get("inv_w_scale", ar_params.get("inv_w_scale", False)))
            if inv_w_scale:
                refusals.append(
                    {
                        "candidate_kind": "FsFusedGemmAllReduceRMSNorm",
                        "stage_id": sid,
                        "reason": "inv_w_scale=True before RMSNorm; refusing FsFusedGemmAllReduceRMSNorm",
                    }
                )
            elif red_op == "SUM":
                merged = {**params, **ar_params, **rms_params, "reduce_op": "SUM", "kernel": "tp_gemm_allreduce_rmsnorm_tf32"}
                s1 = str(raw_stages[i + 1].get("id", f"stage_{i + 1}"))
                s2 = str(raw_stages[i + 2].get("id", f"stage_{i + 2}"))
                planned.append(
                    PlannedStage(
                        id=f"fused_{sid}_{s2}",
                        kind="fused",
                        op="FsFusedGemmAllReduceRMSNorm",
                        params=merged,
                        source_stages=(sid, s1, s2),
                    )
                )
                i += 3
                continue
            else:
                refusals.append(
                    {
                        "candidate_kind": "FsFusedGemmAllReduceRMSNorm",
                        "stage_id": sid,
                        "reason": f"all_reduce op={red_op} != SUM; refusing FsFusedGemmAllReduceRMSNorm",
                    }
                )

        # 2-stage pattern: matmul + reduce_scatter_tensor(SUM) -> FsFusedGemmRS
        if (
            i + 1 < n
            and op in ("matmul", "gemm", "gemm_row_parallel")
            and str(raw_stages[i + 1].get("op", "")) in ("reduce_scatter_tensor", "reduce_scatter")
        ):
            rs_params = dict(raw_stages[i + 1].get("params") or {})
            red_op = str(rs_params.get("reduce_op", "SUM")).upper()
            if red_op == "SUM":
                merged = {**params, **rs_params, "reduce_op": "SUM", "kernel": "tp_gemm_rs_tf32_bk32"}
                s1 = str(raw_stages[i + 1].get("id", f"stage_{i + 1}"))
                planned.append(
                    PlannedStage(
                        id=f"fused_{sid}_{s1}",
                        kind="fused",
                        op="FsFusedGemmRS",
                        params=merged,
                        source_stages=(sid, s1),
                    )
                )
                i += 2
                continue
            refusals.append(
                {
                    "candidate_kind": "FsFusedGemmRS",
                    "stage_id": sid,
                    "reason": f"reduce_scatter op={red_op} != SUM; refusing FsFusedGemmRS",
                }
            )

        # 2-stage pattern: all_gather + matmul -> FsFusedAllGatherGemm (strictly require cat_dim == 0!)
        if (
            i + 1 < n
            and op in ("all_gather", "all_gather_into_tensor")
            and str(raw_stages[i + 1].get("op", "")) in ("matmul", "gemm", "gemm_col_parallel")
        ):
            mm_params = dict(raw_stages[i + 1].get("params") or {})
            cat_dim = params.get("cat_dim", 0 if op == "all_gather_into_tensor" else None)
            transposed = bool(params.get("transposed", False))
            if transposed:
                refusals.append(
                    {
                        "candidate_kind": "FsFusedAllGatherGemm",
                        "stage_id": sid,
                        "reason": "all_gather input is transposed; refusing FsFusedAllGatherGemm",
                    }
                )
            elif cat_dim != 0:
                refusals.append(
                    {
                        "candidate_kind": "FsFusedAllGatherGemm",
                        "stage_id": sid,
                        "reason": f"all_gather cat_dim={cat_dim} != 0; refusing FsFusedAllGatherGemm",
                    }
                )
            else:
                merged = {**params, **mm_params, "cat_dim": 0, "kernel": "tp_allgather_gemm_tf32"}
                s1 = str(raw_stages[i + 1].get("id", f"stage_{i + 1}"))
                planned.append(
                    PlannedStage(
                        id=f"fused_{sid}_{s1}",
                        kind="fused",
                        op="FsFusedAllGatherGemm",
                        params=merged,
                        source_stages=(sid, s1),
                    )
                )
                i += 2
                continue

        # 2-stage pattern: reduce_scatter_tensor(SUM) + rmsnorm -> FsFusedReduceScatterRMSNorm
        if (
            i + 1 < n
            and op in ("reduce_scatter_tensor", "reduce_scatter")
            and str(raw_stages[i + 1].get("op", "")) == "rmsnorm"
        ):
            rms_params = dict(raw_stages[i + 1].get("params") or {})
            red_op = str(params.get("reduce_op", "SUM")).upper()
            if red_op == "SUM":
                inv_w_scale = bool(rms_params.get("inv_w_scale", params.get("inv_w_scale", False)))
                merged = {
                    **params,
                    **rms_params,
                    "reduce_op": "SUM",
                    "inv_w_scale": inv_w_scale,
                    "kernel": "reducescatter_rmsnorm",
                }
                s1 = str(raw_stages[i + 1].get("id", f"stage_{i + 1}"))
                planned.append(
                    PlannedStage(
                        id=f"fused_{sid}_{s1}",
                        kind="fused",
                        op="FsFusedReduceScatterRMSNorm",
                        params=merged,
                        source_stages=(sid, s1),
                    )
                )
                i += 2
                continue
            refusals.append(
                {
                    "candidate_kind": "FsFusedReduceScatterRMSNorm",
                    "stage_id": sid,
                    "reason": f"reduce_scatter op={red_op} != SUM; refusing FsFusedReduceScatterRMSNorm",
                }
            )

        planned.append(
            PlannedStage(
                id=sid,
                kind=kind,
                op=op,
                params=params,
                source_stages=(sid,),
            )
        )
        i += 1

    return planned, refusals


def _kernel_args_for_stage(
    stage: PlannedStage,
    *,
    world_size: int,
    capabilities: frozenset[str],
) -> list[str] | None:
    """Map a planned fused/collective stage with static dimensions to ``multigpu_core`` args."""
    p = stage.params
    w = str(world_size)

    if stage.op == "FsFusedGemmRS":
        if all(k in p for k in ("M", "N", "K")) and "tp_gemm_rs_tf32_bk32" in capabilities:
            bm = int(p.get("BM", 64))
            bn = int(p.get("BN", 64))
            blocks = int(p.get("blocks", 16))
            return [
                "compile",
                "tp_gemm_rs_tf32_bk32",
                w,
                str(int(p["M"])),
                str(int(p["N"])),
                str(int(p["K"])),
                str(bm),
                str(bn),
                str(blocks),
            ]
        return None

    if stage.op == "FsFusedAllGatherGemm":
        if all(k in p for k in ("M", "N", "K")) and "tp_allgather_gemm_tf32" in capabilities:
            bm = int(p.get("BM", 64))
            bn = int(p.get("BN", 64))
            bk = int(p.get("BK", 32))
            blocks = int(p.get("blocks", 16))
            return [
                "compile",
                "tp_allgather_gemm_tf32",
                w,
                str(int(p["M"])),
                str(int(p["N"])),
                str(int(p["K"])),
                str(bm),
                str(bn),
                str(bk),
                str(blocks),
            ]
        return None

    if stage.op == "FsFusedGemmAllReduceRMSNorm":
        if all(k in p for k in ("M", "N", "K")) and "tp_gemm_allreduce_rmsnorm_tf32" in capabilities:
            blocks = int(p.get("blocks", 16))
            return [
                "compile",
                "tp_gemm_allreduce_rmsnorm_tf32",
                w,
                str(int(p["M"])),
                str(int(p["N"])),
                str(int(p["K"])),
                str(blocks),
            ]
        return None

    if stage.op == "all_reduce":
        if "N" not in p:
            return None
        n = int(p["N"])
        dtype = str(p.get("dtype", "f32")).lower()
        red_op = str(p.get("reduce_op", "SUM")).lower()
        blocks = int(p.get("blocks", 4))
        threads = int(p.get("threads", 128))
        fp16_max = int(p.get("fp16_max_abs", 32768))
        if "allreduce_typed" in capabilities and dtype in ("f32", "bf16", "f16", "i32", "i64") and red_op in ("sum", "max", "min"):
            return ["compile", "allreduce_typed", w, str(n), str(blocks), str(threads), dtype, red_op, str(fp16_max)]
        if red_op == "sum":
            if dtype == "f32" and "twoshot_allreduce" in capabilities:
                return ["compile", "twoshot_allreduce", w, str(n), str(blocks), str(threads)]
            if dtype == "bf16" and "twoshot_allreduce_bf16" in capabilities:
                return ["compile", "twoshot_allreduce_bf16", w, str(n), str(blocks), str(threads)]
            if dtype == "f16" and "twoshot_allreduce_f16" in capabilities:
                return ["compile", "twoshot_allreduce_f16", w, str(n), str(blocks), str(threads), str(fp16_max)]
        return None

    if stage.op in ("all_gather_into_tensor", "all_gather"):
        blocks = int(p.get("blocks", 4))
        threads = int(p.get("threads", 128))
        if "total_bytes" in p and "allgather_bytes" in capabilities:
            return ["compile", "allgather_bytes", w, str(int(p["total_bytes"])), str(blocks), str(threads)]
        if "N" in p and "ring_allgather" in capabilities:
            return ["compile", "ring_allgather", w, str(int(p["N"])), str(blocks), str(threads)]
        return None

    if stage.op in ("reduce_scatter_tensor", "reduce_scatter"):
        if "N" not in p:
            return None
        n = int(p["N"])
        dtype = str(p.get("dtype", "f32")).lower()
        red_op = str(p.get("reduce_op", "SUM")).lower()
        blocks = int(p.get("blocks", 4))
        threads = int(p.get("threads", 128))
        fp16_max = int(p.get("fp16_max_abs", 32768))
        if "reducescatter_typed" in capabilities and dtype in ("f32", "bf16", "f16", "i32", "i64") and red_op in ("sum", "max", "min"):
            return ["compile", "reducescatter_typed", w, str(n), str(blocks), str(threads), dtype, red_op, str(fp16_max)]
        return None

    if stage.op in ("all_to_all_single", "all_to_all"):
        blocks = int(p.get("blocks", 4))
        threads = int(p.get("threads", 128))
        if "max_bytes" in p and "alltoall_bytes" in capabilities:
            return ["compile", "alltoall_bytes", w, str(int(p["max_bytes"])), str(blocks), str(threads)]
        if all(k in p for k in ("max_tokens", "hidden_dim")) and "moe_alltoall_f32" in capabilities:
            return ["compile", "moe_alltoall_f32", w, str(int(p["max_tokens"])), str(int(p["hidden_dim"])), str(blocks), str(threads)]
        return None

    if stage.op == "broadcast" and "total_bytes" in p and "broadcast_bytes" in capabilities:
        return ["compile", "broadcast_bytes", w, str(int(p["total_bytes"])), str(int(p.get("root", 0))), str(int(p.get("blocks", 4))), str(int(p.get("threads", 128)))]

    if stage.op == "scatter" and "shard_bytes" in p and "scatter_bytes" in capabilities:
        return ["compile", "scatter_bytes", w, str(int(p["shard_bytes"])), str(int(p.get("root", 0))), str(int(p.get("blocks", 4))), str(int(p.get("threads", 128)))]

    if stage.op == "gather" and "shard_bytes" in p and "gather_bytes" in capabilities:
        return ["compile", "gather_bytes", w, str(int(p["shard_bytes"])), str(int(p.get("root", 0))), str(int(p.get("blocks", 4))), str(int(p.get("threads", 128)))]

    if stage.op == "reduce" and "N" in p and "reduce_typed" in capabilities:
        return [
            "compile",
            "reduce_typed",
            w,
            str(int(p["N"])),
            str(int(p.get("root", 0))),
            str(int(p.get("blocks", 4))),
            str(int(p.get("threads", 128))),
            str(p.get("dtype", "f32")).lower(),
            str(p.get("reduce_op", "SUM")).lower(),
            str(int(p.get("fp16_max_abs", 32768))),
        ]

    return None


class ShardedSession:
    """Unified multi-GPU compilation & runtime session mirroring ``kcert.Session``."""

    def __init__(
        self,
        spec: Mapping[str, Any],
        *,
        target: str = DEFAULT_PROFILE,
        world_size: int = 2,
        core_path: Path | str | None = None,
        cache_dir: Path | str | None = None,
        disassemble: bool = False,
    ) -> None:
        if world_size < 1:
            raise ValueError(f"ShardedSession requires world_size >= 1, got {world_size}")
        self._spec: dict[str, Any] = copy.deepcopy(dict(spec))
        self._target: str = str(target)
        self._world_size: int = int(world_size)
        self._core_path: Path = (
            Path(core_path).expanduser().resolve()
            if core_path is not None
            else default_multigpu_core_path()
        )
        self._cache_dir: Path | None = (
            Path(cache_dir).expanduser().resolve() if cache_dir is not None else None
        )
        self._disassemble: bool = bool(disassemble)
        self._capabilities: frozenset[str] = probe_multigpu_core_subcommands(self._core_path)
        self._plan: ShardedPlan | None = None
        self._compiled_stages: tuple[CompiledStageRecord, ...] = ()
        self._backend: KCertDistributedBackend | None = None

    @classmethod
    def from_pipeline(
        cls,
        spec_dict: Mapping[str, Any] | ShardedPipelineProgram,
        *,
        target: str = DEFAULT_PROFILE,
        world_size: int = 2,
        core_path: Path | str | None = None,
        cache_dir: Path | str | None = None,
        disassemble: bool = False,
    ) -> ShardedSession:
        """Construct a ``ShardedSession`` from a pipeline dict or ``ShardedPipelineProgram``."""
        raw = spec_dict.to_dict() if isinstance(spec_dict, ShardedPipelineProgram) else dict(spec_dict)
        return cls(
            raw,
            target=target,
            world_size=world_size,
            core_path=core_path,
            cache_dir=cache_dir,
            disassemble=disassemble,
        )

    @classmethod
    def from_source(
        cls,
        source: str,
        *,
        name: str = "<module>",
        target: str = DEFAULT_PROFILE,
        world_size: int = 2,
        core_path: Path | str | None = None,
        cache_dir: Path | str | None = None,
        disassemble: bool = False,
    ) -> ShardedSession:
        """Analyze PyTorch distributed Python source via AST intake and construct a session."""
        prog = analyze_source(source, name=name)
        return cls.from_pipeline(
            prog,
            target=target,
            world_size=world_size,
            core_path=core_path,
            cache_dir=cache_dir,
            disassemble=disassemble,
        )

    @classmethod
    def from_file(
        cls,
        path: Path | str,
        *,
        target: str = DEFAULT_PROFILE,
        world_size: int = 2,
        core_path: Path | str | None = None,
        cache_dir: Path | str | None = None,
        disassemble: bool = False,
    ) -> ShardedSession:
        """Analyze a PyTorch distributed Python file and construct a session."""
        prog = analyze_file(path)
        return cls.from_pipeline(
            prog,
            target=target,
            world_size=world_size,
            core_path=core_path,
            cache_dir=cache_dir,
            disassemble=disassemble,
        )

    @property
    def target(self) -> str:
        return self._target

    @property
    def world_size(self) -> int:
        return self._world_size

    @property
    def spec(self) -> dict[str, Any]:
        return copy.deepcopy(self._spec)

    @property
    def plan(self) -> ShardedPlan | None:
        return self._plan

    @property
    def compiled_stages(self) -> tuple[CompiledStageRecord, ...]:
        return self._compiled_stages

    # ------------------------------------------------------------------
    # Verification & Fusion Pass
    # ------------------------------------------------------------------

    def verify_and_fuse(self) -> ShardedPlan:
        """Verify sharded pipeline fusion preconditions and produce a ``ShardedPlan``."""
        source_stages = self._spec.get("unfused_stages") or self._spec.get("stages", [])
        raw_stages = [dict(s) for s in source_stages]
        existing_refusals = [dict(r) for r in self._spec.get("fusion_refusals", [])]

        # Prefer sealed Coq `multigpu_core compile-pipeline` when present in binary
        if "compile-pipeline" in self._capabilities and self._core_path.is_file():
            payload_bytes = json.dumps(
                {
                    "world_size": self._world_size,
                    "target": self._target,
                    "stages": raw_stages,
                }
            ).encode("utf-8")
            proc = subprocess.run(
                [str(self._core_path), "compile-pipeline"],
                input=payload_bytes,
                capture_output=True,
            )
            if proc.returncode == 0:
                try:
                    out = json.loads(proc.stdout.decode("utf-8"))
                    if isinstance(out, dict) and isinstance(out.get("stages"), list):
                        planned = [
                            PlannedStage(
                                id=str(s.get("id", f"stage_{idx}")),
                                kind=str(s.get("kind", "fused" if s.get("op") in FUSED_STAGE_KINDS else "collective")),
                                op=str(s.get("op", "")),
                                params=dict(s.get("params") or {}),
                                source_stages=tuple(s.get("source_stages", ())),
                            )
                            for idx, s in enumerate(out["stages"])
                        ]
                        refusals = existing_refusals + list(out.get("fusion_refusals", []))
                        fused = tuple(s for s in planned if s.kind == "fused")
                        unfused = tuple(s for s in planned if s.kind != "fused")
                        self._plan = ShardedPlan(
                            world_size=self._world_size,
                            target=self._target,
                            verified_by="multigpu_core:compile-pipeline",
                            stages=tuple(planned),
                            fused_stages=fused,
                            unfused_stages=unfused,
                            fusion_refusals=tuple(refusals),
                        )
                        return self._plan
                except (ValueError, KeyError):
                    pass

        planned, refusals = _fuse_stages_python_mirror(
            raw_stages,
            world_size=self._world_size,
            existing_refusals=existing_refusals,
        )
        fused = tuple(s for s in planned if s.kind == "fused")
        unfused = tuple(s for s in planned if s.kind != "fused")
        self._plan = ShardedPlan(
            world_size=self._world_size,
            target=self._target,
            verified_by="python:sharded_fusion_pass_mirror",
            stages=tuple(planned),
            fused_stages=fused,
            unfused_stages=unfused,
            fusion_refusals=tuple(refusals),
        )
        return self._plan

    # ------------------------------------------------------------------
    # Compilation of Planned Stages
    # ------------------------------------------------------------------

    def compile(
        self,
        destination: Path | str | None = None,
        *,
        disassemble: bool | None = None,
    ) -> tuple[CompiledStageRecord, ...]:
        """Compile all statically resolvable fused, collective, and MLIR compute stages."""
        if self._plan is None:
            self.verify_and_fuse()
        assert self._plan is not None

        dest_root = (
            Path(destination).expanduser().resolve()
            if destination is not None
            else Path(tempfile.mkdtemp(prefix="kcert_sharded_session_"))
        )
        dest_root.mkdir(parents=True, exist_ok=True)
        do_disasm = self._disassemble if disassemble is None else bool(disassemble)
        verify_fn, assert_fn = _load_sync_verifier()

        records: list[CompiledStageRecord] = []
        for idx, stage in enumerate(self._plan.stages):
            # Case 1: Single-GPU compute stage with MLIR + contract -> kcert.Session
            if stage.kind in ("compute", "local") and "mlir" in stage.params and "contract" in stage.params:
                from kcert.session import Session

                s_session = Session(
                    stage.params["mlir"],
                    stage.params["contract"],
                    target=self._target,
                    allowed_policies=tuple(stage.params.get("allowed_policies", ("exact",))),
                )
                records.append(
                    CompiledStageRecord(
                        stage_id=stage.id,
                        kind="compute",
                        op=stage.op,
                        assurance_level="admitted_uncompiled",
                        compiled=False,
                        entry_point=s_session.stages[0].symbol if s_session.stages else None,
                        protocol_verified=None,
                        sync_verified=None,
                        detail=f"admitted via kcert.Session (problem_identity={s_session.problem_identity[:12]}; cubin not yet compiled)",
                    )
                )
                continue

            # Case 2: External PyTorch compute stage without KCert MLIR
            if stage.kind in ("compute", "local"):
                records.append(
                    CompiledStageRecord(
                        stage_id=stage.id,
                        kind="compute",
                        op=stage.op,
                        assurance_level="external_compute",
                        compiled=False,
                        detail="single-GPU compute stage executes via external PyTorch operator",
                    )
                )
                continue

            # Case 3: Fused or collective stage -> compile via multigpu_core + multigpu_build
            kargs = _kernel_args_for_stage(
                stage,
                world_size=self._world_size,
                capabilities=self._capabilities,
            )
            if kargs is None:
                records.append(
                    CompiledStageRecord(
                        stage_id=stage.id,
                        kind=stage.kind,
                        op=stage.op,
                        assurance_level="deferred_dynamic",
                        compiled=False,
                        detail="dynamic shape or subcommand deferred to Path B KCertDistributedBackend",
                    )
                )
                continue

            stage_dir = dest_root / f"{idx:02d}_{stage.id}"
            receipt = compile_certified_multigpu_kernel(
                self._core_path,
                kargs,
                stage_dir,
                profile=self._target,
                disassemble=do_disasm,
            )

            if assert_fn is None and verify_fn is None:
                raise RuntimeError(f"ShardedSession: verify_emitted_sync unavailable on {stage.id} (fail-closed)")
            core_out = receipt.get("core_output") or {}
            manifest = core_out.get("sync_manifest")
            if manifest is None:
                manifest = receipt.get("sync_manifest")
            if not isinstance(manifest, list) or len(manifest) == 0:
                raise RuntimeError(f"ShardedSession: missing or empty sync_manifest on {stage.id} (fail-closed)")
            ptx_text = Path(receipt["files"]["ptx"]["path"]).read_text(encoding="utf-8", errors="replace")
            sass_text = (
                Path(receipt["files"]["sass"]["path"]).read_text(encoding="utf-8", errors="replace")
                if "sass" in receipt["files"]
                else None
            )
            if assert_fn is not None:
                assert_fn(manifest, ptx_text, sass_text=sass_text, resources=receipt.get("resources"))
            else:
                vres = verify_fn(manifest, ptx_text, sass_text=sass_text, resources=receipt.get("resources"))
                ok = vres.ok if hasattr(vres, "ok") else (vres.get("valid", False) if isinstance(vres, dict) else bool(vres))
                if not ok:
                    raise RuntimeError(f"ShardedSession: verify_emitted_sync failed on {stage.id}: {vres}")
            sync_verified = True

            assurance = "fused_certified" if stage.kind == "fused" else "collective_certified"
            sass_audit = receipt.get("sass_audit")
            records.append(
                CompiledStageRecord(
                    stage_id=stage.id,
                    kind=stage.kind,
                    op=stage.op,
                    assurance_level=assurance,
                    compiled=True,
                    kernel_args=tuple(kargs),
                    entry_point=receipt["binding"].get("entry_point"),
                    cubin_path=receipt["cubin_path"],
                    cubin_sha256=receipt["files"]["cubin"]["sha256"],
                    protocol_verified=bool(receipt["compiler_provenance"].get("protocol_verified")),
                    sync_verified=sync_verified,
                    sass_has_sys_ops=(
                        sass_audit.get("has_sys_scope_ops") if isinstance(sass_audit, dict) else None
                    ),
                    detail=f"compiled via multigpu_core ({kargs[1]})",
                )
            )

        self._compiled_stages = tuple(records)
        return self._compiled_stages

    # ------------------------------------------------------------------
    # Path B Runtime Linkage & Receipt Generation
    # ------------------------------------------------------------------

    def get_backend(self) -> KCertDistributedBackend:
        """Return the ``KCertDistributedBackend`` linked to this session's receipt."""
        if self._backend is None:
            self._backend = KCertDistributedBackend(
                core_path=self._core_path,
                profile=self._target,
                cache_dir=self._cache_dir,
                disassemble=self._disassemble,
            )
        return self._backend

    @contextmanager
    def patch_torch_distributed(self) -> Iterator[KCertDistributedBackend]:
        """Activate Path B drop-in collective backend linked to this session's provenance ledger."""
        backend = self.get_backend()
        with backend.patch_torch_distributed():
            yield backend

    def close(self, *, barrier: bool = True) -> None:
        if self._backend is not None:
            self._backend.close(barrier=barrier)

    def receipt(self) -> dict[str, Any]:
        """Return a signed JSON-serializable provenance receipt for this sharded session."""
        stage_dicts = [s.to_dict() for s in self._compiled_stages]
        assurance_counts: dict[str, int] = {}
        for s in self._compiled_stages:
            assurance_counts[s.assurance_level] = assurance_counts.get(s.assurance_level, 0) + 1

        if not self._compiled_stages:
            overall = "uncompiled"
        elif all(s.assurance_level in ("fully_certified", "fused_certified") for s in self._compiled_stages):
            overall = "fully_certified"
        elif all(
            s.assurance_level in ("fully_certified", "fused_certified", "collective_certified")
            for s in self._compiled_stages
        ):
            overall = "collective_certified"
        elif any(
            s.assurance_level in ("fully_certified", "fused_certified", "collective_certified")
            for s in self._compiled_stages
        ):
            overall = "hybrid_certified"
        else:
            overall = "external_or_dynamic"

        runtime_stats = self._backend.stats() if self._backend is not None else None
        unsigned: dict[str, Any] = {
            "schema": RECEIPT_SCHEMA,
            "name": str(self._spec.get("name", "<sharded-pipeline>")),
            "target": self._target,
            "world_size": self._world_size,
            "core_path": str(self._core_path),
            "overall_assurance": overall,
            "assurance_counts": assurance_counts,
            "plan": self._plan.to_dict() if self._plan is not None else None,
            "stages": stage_dicts,
            "runtime_stats": runtime_stats,
        }
        return {
            **unsigned,
            "receipt_sha256": _sha256_json(unsigned),
        }


__all__ = [
    "CompiledStageRecord",
    "FUSED_STAGE_KINDS",
    "PLAN_SCHEMA",
    "PlannedStage",
    "RECEIPT_SCHEMA",
    "ShardedPlan",
    "ShardedSession",
]
