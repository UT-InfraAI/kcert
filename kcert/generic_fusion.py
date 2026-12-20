"""Generic Path A FX Fake-Tensor Tracer, ATen ``tile_axis_role`` Propagator, and Mode 1 / Mode 2 Fusion Engine.

Implements KCert's generic compute-communication fusion frontend and runtime:

1. **FX Fake-Tensor Graph Capture**:
   Registers trace-only ``torch.library.custom_op`` ops under ``kcert_fx_dist::*``
   with ``register_fake`` meta implementations, intercepts ``torch.distributed``
   calls during ``make_fx(..., tracing_mode="fake")``, and enforces strict
   soundness gates (autograd refusal, rank-dependence detection, exception-safe
   fallback, and local multi-rank fake-tensor trace equivalence
   (``rank=0`` vs ``rank=1``)).

2. **ATen ``tile_axis_role`` Propagator**:
   Propagates per-axis roles across the traced tensor DAG using the lattice
   ``AxisIndependent < {AxisHomomorphic, AxisOnlineMonoid} < AxisCoupled`` and
   tracks shape/view splits, merges, and permutations as well as Mode 1
   in-kernel compute region recognizers (``RcRoPEPair``, ``RcFusedAdamStep``,
   ``RcBlockFp8Dequant``, ``RcUnaryAct(Square)`` / ``VarianceSumSq``).

3. **Rocq ``fuse-generic-ir`` Validation Bridge & Mode 1 / Mode 2 Executors**:
   - Dynamically probes ``multigpu_core`` capabilities for ``fuse-generic-ir``
     and ``fused_region_{allgather,alltoall,allreduce}`` (failing
     closed in ``ShardedSession``).
   - **Mode 1 (``ModeInKernelRegion``)**: dispatches certified fused regions to
     ``multigpu_core`` cubins via ``fastlaunch.launch_generic`` or existing
     ``tp_gemm_rs_tf32_bk32`` / ``tp_allgather_gemm_tf32`` /
     ``tp_gemm_allreduce_rmsnorm_tf32`` kernels.
   - **Mode 2 (``ModeDualStreamOverlap``)**: overlaps chunked compute on
     ``caller_stream`` with non-cooperative async communication on high-priority
     ``pool.comm_stream`` enforcing ``DualStreamOverlap`` 2-tier handoff +
     event ordering + ``record_stream`` lifetime safety.
"""
from __future__ import annotations

import ast
from contextlib import contextmanager
from dataclasses import dataclass, field
from enum import Enum
import hashlib
import inspect
import json
import math
import os
from pathlib import Path
import subprocess
import textwrap
import threading
from typing import Any, Callable, Iterator, Mapping, Sequence

try:
    import torch
    import torch.distributed as dist
    import torch.nn.functional as F
    from torch.fx.experimental.proxy_tensor import make_fx
except ImportError:  # pragma: no cover - torch is installed in runtime venv
    torch = None  # type: ignore[assignment]
    dist = None  # type: ignore[assignment]
    F = None  # type: ignore[assignment]
    make_fx = None  # type: ignore[assignment]

from kcert.dist.compiler import (
    default_multigpu_core_path,
    probe_multigpu_core_subcommands,
)
from kcert.dist.pools import (
    _ORIG_DIST_FUNCS,
    _SymmetricStagingPool,
    _internal_dist_guard,
    _reduce_op_name,
)
from kcert.multigpu_intake import detect_rank_dependent_control_flow


GENERIC_IR_SCHEMA = "kcert.generic-fusion-ir/v1"


# ---------------------------------------------------------------------------
# Axis Role Lattice & Region Compute Kinds (matching Rocq GenericFusionIR.v)
# ---------------------------------------------------------------------------


class AxisRole(str, Enum):
    """Per-axis tiling/commutativity role for compute-communication fusion."""

    INDEPENDENT = "AxisIndependent"
    HOMOMORPHIC = "AxisHomomorphic"
    ONLINE_MONOID = "AxisOnlineMonoid"
    COUPLED = "AxisCoupled"


class RegionComputeKind(str, Enum):
    """Mode 1 in-kernel fused compute region kinds."""

    UNARY_RELU = "RcUnaryAct(ReLU)"
    UNARY_SILU = "RcUnaryAct(SiLU)"
    UNARY_GELU = "RcUnaryAct(GeLU)"
    UNARY_SQUARE = "RcUnaryAct(Square)"
    UNARY_RSQRT = "RcUnaryAct(Rsqrt)"
    BINARY_ADD = "RcBinaryElem(Add)"
    BINARY_MUL = "RcBinaryElem(Mul)"
    ROPE_PAIR = "RcRoPEPair"
    FUSED_ADAM_STEP = "RcFusedAdamStep"
    BLOCK_FP8_DEQUANT = "RcBlockFp8Dequant"


class FusionMode(str, Enum):
    """Certified execution mode selected for a fused compute-comm pair."""

    MODE1_IN_KERNEL = "ModeInKernelRegion"
    MODE2_DUAL_STREAM = "ModeDualStreamOverlap"
    UNFUSED = "ModeUnfused"


@dataclass(frozen=True)
class AxisSpec:
    """Detailed role specification for one tensor axis."""

    role: AxisRole
    reduce_op: str | None = None
    is_commutative: bool = True
    reason: str = ""

    def to_dict(self) -> dict[str, Any]:
        out: dict[str, Any] = {"role": self.role.value}
        if self.reduce_op is not None:
            out["reduce_op"] = self.reduce_op
        if self.role == AxisRole.ONLINE_MONOID:
            out["is_commutative"] = bool(self.is_commutative)
        if self.reason:
            out["reason"] = self.reason
        return out


@dataclass(frozen=True)
class GenericFusionStage:
    """Single stage in the generic compute/collective fusion IR."""

    id: str
    kind: str  # "GsCompute" | "GsCollective" | "FgsProducerPipe" | "FgsConsumerPipe" | "FgsRingOnline"
    op: str
    axis_roles: tuple[AxisSpec, ...] = ()
    fusion_dim: int | None = None
    reduce_op: str | None = None
    region_kind: RegionComputeKind | None = None
    mode: FusionMode = FusionMode.UNFUSED
    params: dict[str, Any] = field(default_factory=dict)
    source_stages: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "kind": self.kind,
            "op": self.op,
            "axis_roles": [
                {"dim": idx, **spec.to_dict()} for idx, spec in enumerate(self.axis_roles)
            ],
            "fusion_dim": self.fusion_dim,
            "reduce_op": self.reduce_op,
            "region_kind": self.region_kind.value if self.region_kind is not None else None,
            "mode": self.mode.value,
            "params": dict(self.params),
            "source_stages": list(self.source_stages),
        }


@dataclass(frozen=True)
class FusionSoundnessDecision:
    """Result of checking ``tile_axis_role`` soundness on a candidate fusion pair."""

    admitted: bool
    pipe_kind: str  # "FgsProducerPipe" | "FgsConsumerPipe" | "FgsRingOnline" | "Refused"
    mode: FusionMode
    axis: int | None
    axis_spec: AxisSpec | None
    reason: str
    region_kind: RegionComputeKind | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "admitted": self.admitted,
            "pipe_kind": self.pipe_kind,
            "mode": self.mode.value,
            "axis": self.axis,
            "axis_spec": self.axis_spec.to_dict() if self.axis_spec is not None else None,
            "region_kind": self.region_kind.value if self.region_kind is not None else None,
            "reason": self.reason,
        }


@dataclass(frozen=True)
class GenericFusionValidationResult:
    """Validation result from ``multigpu_core fuse-generic-ir`` (or local pre-check)."""

    ok: bool
    verified_by: str
    stages: tuple[GenericFusionStage, ...]
    refusals: tuple[dict[str, Any], ...] = ()
    raw_output: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class GenericFusionPlan:
    """Compiled generic fusion plan cached per ``(fn_id, arg_shapes_dtypes_strides, scalars, ws)``."""

    fn_name: str
    world_size: int
    admitted: bool
    mode: FusionMode
    pipe_kind: str  # "FgsProducerPipe" | "FgsConsumerPipe" | "FgsUlyssesSDPA" | "FgsRingOnline" | "PathBFallback"
    stages: tuple[GenericFusionStage, ...]
    decisions: tuple[FusionSoundnessDecision, ...] = ()
    refusal_reason: str = ""
    verified_by: str = "python:aten_axis_propagator"
    plan_digest63: int = 0
    params: dict[str, Any] = field(default_factory=dict)

    def to_ir_dict(self, target: str = "a100@v0") -> dict[str, Any]:
        return {
            "schema": GENERIC_IR_SCHEMA,
            "name": self.fn_name,
            "world_size": self.world_size,
            "target": target,
            "stages": [s.to_dict() for s in self.stages],
        }


# ---------------------------------------------------------------------------
# Trace-only torch.library.custom_op registrations (kcert_fx_dist::*)
# ---------------------------------------------------------------------------

_CUSTOM_OPS_REGISTERED = False
_CUSTOM_OPS_LOCK = threading.Lock()


def _ensure_fx_dist_custom_ops() -> None:
    """Idempotently register ``kcert_fx_dist::*`` custom ops with ``register_fake`` implementations."""
    global _CUSTOM_OPS_REGISTERED
    if _CUSTOM_OPS_REGISTERED or torch is None:
        return
    with _CUSTOM_OPS_LOCK:
        if _CUSTOM_OPS_REGISTERED:
            return

        @torch.library.custom_op("kcert_fx_dist::all_reduce", mutates_args=())
        def _op_all_reduce(x: torch.Tensor, op: str) -> torch.Tensor:
            return x.clone()

        @_op_all_reduce.register_fake
        def _fake_all_reduce(x: torch.Tensor, op: str) -> torch.Tensor:
            return torch.empty_like(x)

        @torch.library.custom_op("kcert_fx_dist::all_gather_into_tensor", mutates_args=())
        def _op_all_gather_into_tensor(x: torch.Tensor, world_size: int) -> torch.Tensor:
            return x.repeat([world_size] + [1] * max(0, x.dim() - 1)) if x.dim() > 0 else x.clone()

        @_op_all_gather_into_tensor.register_fake
        def _fake_all_gather_into_tensor(x: torch.Tensor, world_size: int) -> torch.Tensor:
            if x.dim() == 0:
                return torch.empty((world_size,), dtype=x.dtype, device=x.device)
            out_shape = (x.shape[0] * world_size, *x.shape[1:])
            return torch.empty(out_shape, dtype=x.dtype, device=x.device)

        @torch.library.custom_op("kcert_fx_dist::all_gather", mutates_args=())
        def _op_all_gather(x: torch.Tensor, world_size: int) -> torch.Tensor:
            return x.unsqueeze(0).expand((world_size, *x.shape)).contiguous()

        @_op_all_gather.register_fake
        def _fake_all_gather(x: torch.Tensor, world_size: int) -> torch.Tensor:
            return torch.empty((world_size, *x.shape), dtype=x.dtype, device=x.device)

        @torch.library.custom_op("kcert_fx_dist::reduce_scatter_tensor", mutates_args=())
        def _op_reduce_scatter_tensor(x: torch.Tensor, world_size: int, op: str) -> torch.Tensor:
            return x[: x.shape[0] // world_size].clone()

        @_op_reduce_scatter_tensor.register_fake
        def _fake_reduce_scatter_tensor(x: torch.Tensor, world_size: int, op: str) -> torch.Tensor:
            out_shape = (x.shape[0] // world_size, *x.shape[1:])
            return torch.empty(out_shape, dtype=x.dtype, device=x.device)

        @torch.library.custom_op("kcert_fx_dist::all_to_all_single", mutates_args=())
        def _op_all_to_all_single(x: torch.Tensor, world_size: int) -> torch.Tensor:
            return x.clone()

        @_op_all_to_all_single.register_fake
        def _fake_all_to_all_single(x: torch.Tensor, world_size: int) -> torch.Tensor:
            return torch.empty_like(x)

        @torch.library.custom_op("kcert_fx_dist::all_to_all", mutates_args=())
        def _op_all_to_all(x: torch.Tensor, world_size: int) -> torch.Tensor:
            return x.clone()

        @_op_all_to_all.register_fake
        def _fake_all_to_all(x: torch.Tensor, world_size: int) -> torch.Tensor:
            return torch.empty_like(x)

        @torch.library.custom_op("kcert_fx_dist::p2p_exchange", mutates_args=())
        def _op_p2p_exchange(x: torch.Tensor, send_peer: int, recv_peer: int) -> torch.Tensor:
            return x.clone()

        @_op_p2p_exchange.register_fake
        def _fake_p2p_exchange(x: torch.Tensor, send_peer: int, recv_peer: int) -> torch.Tensor:
            return torch.empty_like(x)

        @torch.library.custom_op("kcert_fx_dist::wait_work", mutates_args=())
        def _op_wait_work(x: torch.Tensor) -> torch.Tensor:
            return x.clone()

        @_op_wait_work.register_fake
        def _fake_wait_work(x: torch.Tensor) -> torch.Tensor:
            return torch.empty_like(x)

        _CUSTOM_OPS_REGISTERED = True


# ---------------------------------------------------------------------------
# ATen tile_axis_role Lattice Operations & Propagator
# ---------------------------------------------------------------------------

_POINTWISE_OPS = frozenset(
    {
        "add", "sub", "mul", "div", "true_divide", "floor_divide", "remainder",
        "neg", "abs", "pow", "rsqrt", "sqrt", "exp", "exp2", "log", "log2",
        "sigmoid", "tanh", "relu", "gelu", "silu", "elu", "leaky_relu",
        "sin", "cos", "clamp", "where", "masked_fill", "dropout", "native_dropout",
        "to", "_to_copy", "clone", "contiguous", "copy_", "copy", "detach",
        "alias", "lift_fresh_copy", "reciprocal", "square", "maximum", "minimum",
        "eq", "ne", "lt", "le", "gt", "ge", "logical_and", "logical_or", "logical_not",
        "bitwise_and", "bitwise_or", "bitwise_xor", "bitwise_not", "isnan", "isinf",
        "addcmul", "addcdiv", "lerp", "mul_", "add_", "sub_", "div_",
    }
)

_HOMOMORPHIC_REDUCE_OPS: dict[str, str] = {
    "sum": "sum",
    "amax": "max",
    "amin": "min",
    "max": "max",
    "min": "min",
}

_COUPLED_REDUCE_OPS = frozenset(
    {
        "mean", "var", "std", "norm", "linalg_vector_norm", "linalg_norm",
        "softmax", "_softmax", "log_softmax", "_log_softmax", "logsumexp",
        "rms_norm", "layer_norm", "native_layer_norm", "group_norm",
        "native_group_norm", "batch_norm", "native_batch_norm", "prod",
    }
)

_NONCOMMUTATIVE_SCAN_OPS = frozenset(
    {
        "cumsum", "cumprod", "cummax", "cummin", "scan", "associative_scan",
        "selective_scan", "ssm_scan", "linear_recurrence",
    }
)

_SDPA_OPS = frozenset(
    {
        "scaled_dot_product_attention",
        "_scaled_dot_product_flash_attention",
        "_scaled_dot_product_flash_attention_for_cpu",
        "_scaled_dot_product_efficient_attention",
        "_scaled_dot_product_math",
        "_scaled_dot_product_cudnn_attention",
    }
)

_MATMUL_OPS = frozenset({"mm", "matmul", "bmm", "addmm", "linear", "_scaled_mm"})


def _normalize_aten_name(target: Any) -> str:
    """Extract canonical ATen / Python op short name from an FX node target."""
    if isinstance(target, str):
        name = target
    else:
        name = getattr(target, "__name__", None) or str(target)
    # Strip namespaces like aten::add.Tensor, torch.ops.aten.mm.default, kcert_fx_dist.all_reduce.default
    if "::" in name:
        name = name.split("::", 1)[1]
    elif name.startswith("aten."):
        name = name[len("aten."):]
    elif ".aten." in name:
        name = name.split(".aten.", 1)[1]
    if "." in name and not name.startswith("kcert_fx_dist."):
        name = name.split(".", 1)[0]
    return name


def join_axis_specs(a: AxisSpec, b: AxisSpec) -> AxisSpec:
    """Conservative lattice join of two ``AxisSpec`` values along the same tensor axis."""
    if a.role == AxisRole.COUPLED:
        return a
    if b.role == AxisRole.COUPLED:
        return b
    if a.role == AxisRole.INDEPENDENT:
        return b
    if b.role == AxisRole.INDEPENDENT:
        return a
    if a.role == AxisRole.HOMOMORPHIC and b.role == AxisRole.HOMOMORPHIC:
        if a.reduce_op == b.reduce_op:
            return a
        return AxisSpec(
            AxisRole.COUPLED,
            reason=f"incompatible homomorphic ops ({a.reduce_op} vs {b.reduce_op})",
        )
    if a.role == AxisRole.ONLINE_MONOID and b.role == AxisRole.ONLINE_MONOID:
        return AxisSpec(
            AxisRole.ONLINE_MONOID,
            is_commutative=bool(a.is_commutative and b.is_commutative),
            reason=a.reason or b.reason,
        )
    return AxisSpec(AxisRole.COUPLED, reason=f"mixed roles ({a.role.value} vs {b.role.value})")


def _norm_dim(d: int, ndim: int) -> int:
    return d + ndim if d < 0 else d


def _propagate_reshape_roles(
    in_shape: tuple[int, ...],
    out_shape: tuple[int, ...],
    in_roles: tuple[AxisSpec, ...],
) -> tuple[AxisSpec, ...]:
    """Track axis splits and merges through ``view`` / ``reshape`` conservatively.

    - Unmerged dims whose extents match 1-to-1 keep their exact ``AxisSpec``.
    - Splitting one input axis into multiple output axes replicates its ``AxisSpec``.
    - Merging multiple input axes joins their roles; if any merged dim is
      ``AxisCoupled``, ``AxisHomomorphic``, or ``AxisOnlineMonoid``, the merged
      output dim inherits that joined role (promoting coupled merges to ``AxisCoupled``).
    - Non-``AxisIndependent`` size-1 input dims are NEVER silently dropped: their
      role is merged into the adjacent output dim.
    - Non-divisible refactorings (e.g. ``(2, 6) -> (3, 4)``) with any non-independent
      input axis conservatively mark all output axes in that group ``AxisCoupled``.
    """
    if not out_shape:
        return ()
    if not in_shape:
        return tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in out_shape)
    if in_shape == out_shape:
        return in_roles

    # Align contiguous dimension groups whose products match
    out_roles: list[AxisSpec] = []
    pending_role: AxisSpec | None = None
    i = 0
    j = 0
    n_in = len(in_shape)
    n_out = len(out_shape)

    def _emit(role: AxisSpec) -> None:
        nonlocal pending_role
        if pending_role is not None:
            role = join_axis_specs(pending_role, role)
            pending_role = None
        out_roles.append(role)

    while i < n_in and j < n_out:
        # Handle size-1 dims without dropping non-AxisIndependent roles
        if in_shape[i] == 1 and out_shape[j] != 1:
            if in_roles[i].role != AxisRole.INDEPENDENT:
                pending_role = (
                    in_roles[i]
                    if pending_role is None
                    else join_axis_specs(pending_role, in_roles[i])
                )
            i += 1
            continue
        if out_shape[j] == 1 and in_shape[i] != 1:
            _emit(AxisSpec(AxisRole.INDEPENDENT, reason="unit_dim"))
            j += 1
            continue
        if in_shape[i] == out_shape[j]:
            _emit(in_roles[i])
            i += 1
            j += 1
            continue

        # Accumulate smallest group with equal product
        prod_in = in_shape[i]
        prod_out = out_shape[j]
        i_end = i + 1
        j_end = j + 1
        while prod_in != prod_out and (i_end < n_in or j_end < n_out):
            if prod_in < prod_out and i_end < n_in:
                prod_in *= in_shape[i_end]
                i_end += 1
            elif prod_out < prod_in and j_end < n_out:
                prod_out *= out_shape[j_end]
                j_end += 1
            else:
                break

        if prod_in != prod_out:
            rem_role = AxisSpec(AxisRole.COUPLED, reason="unresolved_reshape")
            while len(out_roles) < n_out:
                _emit(rem_role)
            return tuple(out_roles[:n_out])

        group_in_roles = in_roles[i:i_end]
        out_count = j_end - j
        if len(group_in_roles) == 1:
            # Pure split of a single axis -> replicate its role across split dims
            for _ in range(out_count):
                _emit(group_in_roles[0])
        elif out_count >= 2:
            # Non-divisible group refactoring (e.g. (2, 6) -> (3, 4)):
            # if any input axis in the group is not AxisIndependent, couple all output axes in group!
            if any(r.role != AxisRole.INDEPENDENT for r in group_in_roles):
                coupled_grp = AxisSpec(AxisRole.COUPLED, reason="non_divisible_reshape_group")
                for _ in range(out_count):
                    _emit(coupled_grp)
            else:
                indep_grp = AxisSpec(AxisRole.INDEPENDENT)
                for _ in range(out_count):
                    _emit(indep_grp)
        else:
            # Pure merge of >= 2 axes into 1 output axis
            merged = group_in_roles[0]
            for r in group_in_roles[1:]:
                merged = join_axis_specs(merged, r)
            if merged.role != AxisRole.INDEPENDENT and any(
                r.role == AxisRole.COUPLED for r in group_in_roles
            ):
                merged = AxisSpec(AxisRole.COUPLED, reason="merged_with_coupled_dim")
            _emit(merged)
        i = i_end
        j = j_end

    # Collect any trailing dropped size-1 input dims so their non-independent roles are never lost
    while i < n_in:
        if in_roles[i].role != AxisRole.INDEPENDENT:
            pending_role = (
                in_roles[i]
                if pending_role is None
                else join_axis_specs(pending_role, in_roles[i])
            )
        i += 1

    while j < n_out:
        _emit(AxisSpec(AxisRole.INDEPENDENT, reason="trailing_unit_dim"))
        j += 1

    if pending_role is not None and out_roles:
        out_roles[-1] = join_axis_specs(out_roles[-1], pending_role)

    return tuple(out_roles[:n_out])


def propagate_op_axis_roles(
    op_name: str,
    input_shapes: Sequence[tuple[int, ...]],
    output_shape: tuple[int, ...],
    *,
    input_roles: Sequence[tuple[AxisSpec, ...]] | None = None,
    attrs: Mapping[str, Any] | None = None,
) -> tuple[tuple[AxisSpec, ...], list[tuple[AxisSpec, ...]]]:
    """Propagate ``tile_axis_role`` for a single ATen op.

    Returns ``(output_axis_roles, per_input_required_roles)`` where:
    - ``output_axis_roles`` describes how each output axis behaves for downstream
      producer-pipe collectives (e.g. ``Compute |> ReduceScatter``).
    - ``per_input_required_roles`` describes how this op consumes each input's
      axes for upstream consumer-pipe collectives (e.g. ``AllGather |> Compute``).
    """
    op = _normalize_aten_name(op_name)
    attrs = attrs or {}
    out_ndim = len(output_shape)
    in_roles_list: list[tuple[AxisSpec, ...]] = (
        list(input_roles)
        if input_roles is not None
        else [tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in sh) for sh in input_shapes]
    )

    # 1. Pointwise ops: all axes independent (propagating any non-independent upstream roles)
    if op in _POINTWISE_OPS:
        if not in_roles_list:
            out_r = tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in range(out_ndim))
            return out_r, []
        # Conservative broadcast join across inputs.
        # mul/mul_ is linear ONLY for tensor * scalar (1 tensor input);
        # div/div_/true_divide is linear ONLY for tensor / scalar (1 tensor input, tensor is dividend)!
        out_list = [AxisSpec(AxisRole.INDEPENDENT) for _ in range(out_ndim)]
        if op in ("mul", "mul_"):
            is_linear = len(input_shapes) == 1
        elif op in ("div", "div_", "true_divide"):
            is_linear = len(input_shapes) == 1 and not bool(attrs.get("_scalar_dividend", False))
        else:
            is_linear = op in (
                "add", "add_", "sub", "sub_", "neg",
                "to", "_to_copy", "clone", "contiguous", "copy_", "copy", "detach", "alias",
            )
        for sh, roles in zip(input_shapes, in_roles_list):
            offset = out_ndim - len(sh)
            for idx, r in enumerate(roles):
                od = offset + idx
                if 0 <= od < out_ndim:
                    eff = r
                    if not is_linear and r.role in (AxisRole.HOMOMORPHIC, AxisRole.ONLINE_MONOID):
                        eff = AxisSpec(AxisRole.COUPLED, reason=f"nonlinear_{op}_after_{r.role.value}")
                    out_list[od] = join_axis_specs(out_list[od], eff)
        req_in = [tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in sh) for sh in input_shapes]
        return tuple(out_list), req_in

    # 2. Matmul / MM / BMM / Linear / AddMM
    if op in _MATMUL_OPS:
        if op == "linear":
            # linear(x: [..., K], w: [N, K], bias?: [N]) -> [..., N]
            x_sh = input_shapes[0] if input_shapes else ()
            w_sh = input_shapes[1] if len(input_shapes) > 1 else ()
            req_x = tuple(
                AxisSpec(AxisRole.HOMOMORPHIC, reduce_op="sum", reason="linear_K_contraction")
                if i == len(x_sh) - 1
                else AxisSpec(AxisRole.INDEPENDENT, reason="linear_outer_axis")
                for i in range(len(x_sh))
            )
            req_w = tuple(
                AxisSpec(AxisRole.HOMOMORPHIC, reduce_op="sum", reason="linear_K_contraction")
                if i == len(w_sh) - 1
                else AxisSpec(AxisRole.INDEPENDENT, reason="linear_N_axis")
                for i in range(len(w_sh))
            )
            req_list = [req_x, req_w] + [
                tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in sh) for sh in input_shapes[2:]
            ]
            out_list = [AxisSpec(AxisRole.INDEPENDENT, reason="linear_output_axis") for _ in range(out_ndim)]
            if in_roles_list and out_ndim >= 1:
                x_r = in_roles_list[0]
                for d in range(min(out_ndim - 1, max(0, len(x_r) - 1))):
                    out_list[d] = join_axis_specs(out_list[d], x_r[d])
            if len(in_roles_list) > 1 and len(in_roles_list[1]) >= 2 and out_ndim >= 1:
                out_list[out_ndim - 1] = join_axis_specs(out_list[out_ndim - 1], in_roles_list[1][0])
            if len(in_roles_list) > 2 and in_roles_list[2] and out_ndim >= 1:
                out_list[out_ndim - 1] = join_axis_specs(out_list[out_ndim - 1], in_roles_list[2][-1])
            return tuple(out_list), req_list

        # addmm(bias, A, B) has A at idx 1, B at idx 2; mm/matmul/bmm have A at idx 0, B at idx 1
        a_idx = 1 if op == "addmm" else 0
        b_idx = a_idx + 1
        req_list = [tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in sh) for sh in input_shapes]
        if a_idx < len(input_shapes):
            a_sh = input_shapes[a_idx]
            req_list[a_idx] = tuple(
                AxisSpec(AxisRole.HOMOMORPHIC, reduce_op="sum", reason="gemm_K_contraction")
                if (len(a_sh) >= 2 and i == len(a_sh) - 1)
                else AxisSpec(AxisRole.INDEPENDENT, reason="gemm_batch_or_M")
                for i in range(len(a_sh))
            )
        if b_idx < len(input_shapes):
            b_sh = input_shapes[b_idx]
            req_list[b_idx] = tuple(
                AxisSpec(AxisRole.HOMOMORPHIC, reduce_op="sum", reason="gemm_K_contraction")
                if (len(b_sh) >= 2 and i == len(b_sh) - 2)
                else AxisSpec(AxisRole.INDEPENDENT, reason="gemm_batch_or_N")
                for i in range(len(b_sh))
            )
        out_list = [AxisSpec(AxisRole.INDEPENDENT, reason="gemm_output_axis") for _ in range(out_ndim)]
        if a_idx < len(in_roles_list):
            a_r = in_roles_list[a_idx]
            if len(a_r) >= 2 and out_ndim >= 2:
                out_list[out_ndim - 2] = join_axis_specs(out_list[out_ndim - 2], a_r[-2])
                a_batch = a_r[:-2]
                b_off = (out_ndim - 2) - len(a_batch)
                for idx, r in enumerate(a_batch):
                    od = b_off + idx
                    if 0 <= od < out_ndim - 2:
                        out_list[od] = join_axis_specs(out_list[od], r)
        if b_idx < len(in_roles_list):
            b_r = in_roles_list[b_idx]
            if len(b_r) >= 2 and out_ndim >= 1:
                out_list[out_ndim - 1] = join_axis_specs(out_list[out_ndim - 1], b_r[-1])
                b_batch = b_r[:-2]
                b_off = max(0, out_ndim - 2) - len(b_batch)
                for idx, r in enumerate(b_batch):
                    od = b_off + idx
                    if 0 <= od < max(0, out_ndim - 2):
                        out_list[od] = join_axis_specs(out_list[od], r)
        if op == "addmm" and in_roles_list:
            bias_r = in_roles_list[0]
            offset = out_ndim - len(bias_r)
            for idx, r in enumerate(bias_r):
                od = offset + idx
                if 0 <= od < out_ndim:
                    out_list[od] = join_axis_specs(out_list[od], r)
        return tuple(out_list), req_list

    # 3. Scaled Dot Product Attention (SDPA)
    if op in _SDPA_OPS:
        # q: [B, H, S_q, D], k: [B, H, S_kv, D], v: [B, H, S_kv, D]
        req_list = []
        for idx, sh in enumerate(input_shapes):
            nd = len(sh)
            if nd == 4:
                if idx == 0:  # Q
                    req_list.append(
                        (
                            AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_batch"),
                            AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_heads"),
                            AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_seq_q"),
                            AxisSpec(AxisRole.COUPLED, reason="sdpa_head_dim"),
                        )
                    )
                elif idx in (1, 2):  # K, V
                    req_list.append(
                        (
                            AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_batch"),
                            AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_heads"),
                            AxisSpec(
                                AxisRole.ONLINE_MONOID,
                                is_commutative=True,
                                reason="sdpa_online_softmax_seq_kv",
                            ),
                            AxisSpec(AxisRole.COUPLED, reason="sdpa_head_dim"),
                        )
                    )
                else:
                    req_list.append(tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in sh))
            else:
                req_list.append(tuple(AxisSpec(AxisRole.COUPLED, reason="sdpa_non4d") for _ in sh))
        if out_ndim == 4:
            b_role = AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_batch")
            h_role = AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_heads")
            sq_role = AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_seq_q")
            for idx in range(min(3, len(in_roles_list))):
                if len(in_roles_list[idx]) == 4:
                    b_role = join_axis_specs(b_role, in_roles_list[idx][0])
                    h_role = join_axis_specs(h_role, in_roles_list[idx][1])
            if in_roles_list and len(in_roles_list[0]) == 4:
                sq_role = join_axis_specs(sq_role, in_roles_list[0][2])
            out_r = (
                b_role,
                h_role,
                sq_role,
                AxisSpec(AxisRole.COUPLED, reason="sdpa_head_dim"),
            )
        else:
            out_list = [AxisSpec(AxisRole.INDEPENDENT) for _ in range(out_ndim)]
            for roles in in_roles_list:
                offset = out_ndim - len(roles)
                for idx, r in enumerate(roles):
                    od = offset + idx
                    if 0 <= od < out_ndim:
                        out_list[od] = join_axis_specs(out_list[od], r)
            out_r = tuple(out_list)
        return out_r, req_list

    # 4. Homomorphic reductions (sum, amax, amin, max, min)
    if op in _HOMOMORPHIC_REDUCE_OPS:
        red_op = _HOMOMORPHIC_REDUCE_OPS[op]
        in_sh = input_shapes[0] if input_shapes else ()
        in_nd = len(in_sh)
        in0_r = in_roles_list[0] if in_roles_list else tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in range(in_nd))
        raw_dims = attrs.get("dim", attrs.get("dims", None))
        keepdim = bool(attrs.get("keepdim", False))
        if raw_dims is None:
            red_dims = set(range(in_nd))
        elif isinstance(raw_dims, int):
            red_dims = {_norm_dim(raw_dims, in_nd)}
        else:
            red_dims = {_norm_dim(int(d), in_nd) for d in raw_dims}
        req_in0 = tuple(
            AxisSpec(AxisRole.HOMOMORPHIC, reduce_op=red_op, reason=f"{op}_reduced_axis")
            if d in red_dims
            else AxisSpec(AxisRole.INDEPENDENT, reason=f"{op}_outer_axis")
            for d in range(in_nd)
        )
        if keepdim:
            out_r = tuple(
                join_axis_specs(
                    AxisSpec(AxisRole.HOMOMORPHIC, reduce_op=red_op, reason=f"{op}_kept_reduced_axis"),
                    in0_r[d] if d < len(in0_r) else AxisSpec(AxisRole.INDEPENDENT),
                )
                if d in red_dims
                else join_axis_specs(
                    AxisSpec(AxisRole.INDEPENDENT, reason=f"{op}_outer_axis"),
                    in0_r[d] if d < len(in0_r) else AxisSpec(AxisRole.INDEPENDENT),
                )
                for d in range(in_nd)
            )
        else:
            out_r = tuple(
                join_axis_specs(
                    AxisSpec(AxisRole.INDEPENDENT, reason=f"{op}_outer_axis"),
                    in0_r[d] if d < len(in0_r) else AxisSpec(AxisRole.INDEPENDENT),
                )
                for d in range(in_nd)
                if d not in red_dims
            )
        return out_r, [req_in0]

    # 5. Coupled reductions & norms (rms_norm, layer_norm, softmax, mean, var, logsumexp, ...)
    if op in _COUPLED_REDUCE_OPS:
        in_sh = input_shapes[0] if input_shapes else ()
        in_nd = len(in_sh)
        in0_r = in_roles_list[0] if in_roles_list else tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in range(in_nd))
        keepdim = bool(attrs.get("keepdim", op in ("rms_norm", "layer_norm", "native_layer_norm", "softmax", "_softmax", "log_softmax", "_log_softmax", "group_norm", "native_group_norm")))
        if op in ("rms_norm", "layer_norm", "native_layer_norm"):
            norm_shape = attrs.get("normalized_shape")
            n_norm = len(norm_shape) if isinstance(norm_shape, (tuple, list)) else 1
            red_dims = set(range(max(0, in_nd - n_norm), in_nd))
        elif op in ("softmax", "_softmax", "log_softmax", "_log_softmax"):
            d = int(attrs.get("dim", -1))
            red_dims = {_norm_dim(d, in_nd)} if in_nd > 0 else set()
        else:
            raw_dims = attrs.get("dim", attrs.get("dims", None))
            if raw_dims is None:
                red_dims = set(range(in_nd))
            elif isinstance(raw_dims, int):
                red_dims = {_norm_dim(raw_dims, in_nd)}
            else:
                red_dims = {_norm_dim(int(d), in_nd) for d in raw_dims}

        req_in0 = tuple(
            AxisSpec(AxisRole.COUPLED, reason=f"{op}_reduced_axis")
            if d in red_dims
            else AxisSpec(AxisRole.INDEPENDENT, reason=f"{op}_outer_axis")
            for d in range(in_nd)
        )
        req_list = [req_in0] + [
            tuple(AxisSpec(AxisRole.COUPLED, reason=f"{op}_param") for _ in sh) for sh in input_shapes[1:]
        ]
        if keepdim or out_ndim == in_nd:
            out_r = tuple(
                req_in0[d]
                if d in red_dims
                else join_axis_specs(
                    req_in0[d],
                    in0_r[d] if d < len(in0_r) else AxisSpec(AxisRole.INDEPENDENT),
                )
                for d in range(in_nd)
            )
        else:
            out_r = tuple(
                join_axis_specs(
                    AxisSpec(AxisRole.INDEPENDENT, reason=f"{op}_outer_axis"),
                    in0_r[d] if d < len(in0_r) else AxisSpec(AxisRole.INDEPENDENT),
                )
                for d in range(in_nd)
                if d not in red_dims
            )
        return out_r, req_list

    # 6. Non-commutative sequential scans (cumsum, cumprod, SSM / Mamba recurrence)
    if op in _NONCOMMUTATIVE_SCAN_OPS:
        in_sh = input_shapes[0] if input_shapes else ()
        in_nd = len(in_sh)
        in0_r = in_roles_list[0] if in_roles_list else tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in range(in_nd))
        scan_dim = _norm_dim(int(attrs.get("dim", -1)), in_nd) if in_nd > 0 else 0
        req_roles = tuple(
            AxisSpec(
                AxisRole.ONLINE_MONOID,
                is_commutative=False,
                reason=f"non_commutative_scan:{op}",
            )
            if d == scan_dim
            else AxisSpec(AxisRole.INDEPENDENT, reason=f"{op}_batch_axis")
            for d in range(in_nd)
        )
        out_roles = tuple(
            join_axis_specs(req_roles[d], in0_r[d] if d < len(in0_r) else AxisSpec(AxisRole.INDEPENDENT))
            for d in range(in_nd)
        )
        return out_roles, [req_roles] + [tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in sh) for sh in input_shapes[1:]]

    # 7. Convolutions (conv1d, conv2d): spatial dims coupled, batch independent
    if op in ("conv1d", "conv2d", "convolution"):
        in_sh = input_shapes[0] if input_shapes else ()
        in_nd = len(in_sh)
        in0_r = in_roles_list[0] if in_roles_list else tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in range(in_nd))
        groups = int(attrs.get("groups", 1))
        in_ch = in_sh[1] if in_nd >= 2 else 1
        ch_indep = (groups == in_ch and groups > 0)
        req_in0 = tuple(
            AxisSpec(AxisRole.INDEPENDENT, reason="conv_batch")
            if d == 0
            else (
                AxisSpec(AxisRole.INDEPENDENT, reason="depthwise_conv_channel")
                if (d == 1 and ch_indep)
                else AxisSpec(AxisRole.COUPLED, reason="conv_spatial_or_channel_coupling")
            )
            for d in range(in_nd)
        )
        out_roles = tuple(
            join_axis_specs(req_in0[d], in0_r[d] if d < len(in0_r) else AxisSpec(AxisRole.INDEPENDENT))
            for d in range(in_nd)
        )
        return out_roles, [req_in0] + [tuple(AxisSpec(AxisRole.COUPLED) for _ in sh) for sh in input_shapes[1:]]

    # 8. Shape / View / Layout ops
    if op in ("view", "reshape", "_unsafe_view"):
        in_sh = input_shapes[0] if input_shapes else ()
        in_r = in_roles_list[0] if in_roles_list else ()
        out_r = _propagate_reshape_roles(in_sh, output_shape, in_r)
        return out_r, [in_r]

    if op in ("transpose", "swapaxes", "swapdims", "t"):
        in_r = list(in_roles_list[0]) if in_roles_list else [AxisSpec(AxisRole.INDEPENDENT) for _ in output_shape]
        nd = len(in_r)
        if op == "t" and nd == 2:
            d0, d1 = 0, 1
        else:
            d0 = _norm_dim(int(attrs.get("dim0", 0)), nd)
            d1 = _norm_dim(int(attrs.get("dim1", 1)), nd)
        if 0 <= d0 < nd and 0 <= d1 < nd:
            in_r[d0], in_r[d1] = in_r[d1], in_r[d0]
        return tuple(in_r), [in_roles_list[0] if in_roles_list else ()]

    if op == "permute":
        in_r = in_roles_list[0] if in_roles_list else ()
        dims = attrs.get("dims", tuple(range(len(in_r))))
        nd = len(in_r)
        out_r = tuple(in_r[_norm_dim(int(d), nd)] for d in dims) if in_r else ()
        return out_r, [in_r]

    if op == "unsqueeze":
        in_r = list(in_roles_list[0]) if in_roles_list else []
        d = _norm_dim(int(attrs.get("dim", 0)), len(in_r) + 1)
        in_r.insert(d, AxisSpec(AxisRole.INDEPENDENT, reason="unsqueeze"))
        return tuple(in_r), [in_roles_list[0] if in_roles_list else ()]

    if op == "squeeze":
        in_sh = input_shapes[0] if input_shapes else ()
        in_r = in_roles_list[0] if in_roles_list else ()
        dim_attr = attrs.get("dim", None)
        if dim_attr is None:
            drop_mask = [s == 1 for s in in_sh]
        elif isinstance(dim_attr, (list, tuple)):
            drop_dims = {_norm_dim(int(d), len(in_sh)) for d in dim_attr}
            drop_mask = [(idx in drop_dims and s == 1) for idx, s in enumerate(in_sh)]
        else:
            d = _norm_dim(int(dim_attr), len(in_sh))
            drop_mask = [(idx == d and s == 1) for idx, s in enumerate(in_sh)]
        out_list: list[AxisSpec] = []
        pending_sq: AxisSpec | None = None
        for idx, (r, dropped) in enumerate(zip(in_r, drop_mask)):
            if dropped:
                if r.role != AxisRole.INDEPENDENT:
                    pending_sq = r if pending_sq is None else join_axis_specs(pending_sq, r)
            else:
                if pending_sq is not None:
                    r = join_axis_specs(pending_sq, r)
                    pending_sq = None
                out_list.append(r)
        if pending_sq is not None and out_list:
            out_list[-1] = join_axis_specs(out_list[-1], pending_sq)
        return tuple(out_list), [in_r]

    if op in ("slice", "narrow", "split", "chunk", "tensor_split", "select"):
        in_r = in_roles_list[0] if in_roles_list else ()
        if op == "select" and in_r:
            d = _norm_dim(int(attrs.get("dim", 0)), len(in_r))
            out_r = tuple(r for idx, r in enumerate(in_r) if idx != d)
            return out_r, [in_r]
        return in_r, [in_r]

    if op in ("cat", "concat", "concatenate", "stack"):
        if not in_roles_list:
            return tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in range(out_ndim)), []
        if op == "stack":
            base = list(in_roles_list[0])
            for other in in_roles_list[1:]:
                base = [join_axis_specs(x, y) for x, y in zip(base, other)]
            d = _norm_dim(int(attrs.get("dim", 0)), len(base) + 1)
            base.insert(d, AxisSpec(AxisRole.INDEPENDENT, reason="stack_dim"))
            return tuple(base), in_roles_list
        base = list(in_roles_list[0])
        for other in in_roles_list[1:]:
            base = [join_axis_specs(x, y) for x, y in zip(base, other)]
        return tuple(base), in_roles_list

    # Conservative default: unknown/opaque op -> all axes AxisCoupled!
    coupled_out = tuple(AxisSpec(AxisRole.COUPLED, reason=f"unknown_op:{op}") for _ in range(out_ndim))
    coupled_in = [tuple(AxisSpec(AxisRole.COUPLED, reason=f"unknown_op:{op}") for _ in sh) for sh in input_shapes]
    return coupled_out, coupled_in


def propagate_aten_axis_roles(
    graph_or_ops: Any,
    *,
    input_axis_roles: Mapping[str, tuple[AxisSpec, ...]] | None = None,
) -> dict[str, tuple[AxisSpec, ...]]:
    """Propagate ``tile_axis_role`` across an FX ``GraphModule`` or list of op specs.

    Accepts either:
    - a ``torch.fx.GraphModule`` / ``torch.fx.Graph`` (with fake-tensor ``node.meta['val']``), OR
    - a sequence of dicts ``{"name", "op", "inputs", "input_shapes", "output_shape", "attrs"}``.
    """
    node_roles: dict[str, tuple[AxisSpec, ...]] = dict(input_axis_roles or {})

    if hasattr(graph_or_ops, "graph"):
        graph = graph_or_ops.graph
    elif hasattr(graph_or_ops, "nodes"):
        graph = graph_or_ops
    else:
        # List of lightweight op spec dicts (useful for unit tests and JSON IR)
        for spec in graph_or_ops:
            name = str(spec["name"])
            in_names = spec.get("inputs", ())
            in_shapes = [tuple(s) for s in spec.get("input_shapes", ())]
            out_shape = tuple(spec.get("output_shape", ()))
            in_r = [
                node_roles.get(n, tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in sh))
                for n, sh in zip(in_names, in_shapes)
            ]
            out_r, _req_in = propagate_op_axis_roles(
                str(spec["op"]),
                in_shapes,
                out_shape,
                input_roles=in_r,
                attrs=spec.get("attrs"),
            )
            node_roles[name] = out_r
        return node_roles

    for node in graph.nodes:
        val = node.meta.get("val")
        out_shape = tuple(int(d) for d in val.shape) if (torch is not None and isinstance(val, torch.Tensor)) else ()
        if node.op == "placeholder":
            if node.name not in node_roles:
                node_roles[node.name] = tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in out_shape)
            continue
        if node.op != "call_function":
            continue
        in_shapes: list[tuple[int, ...]] = []
        in_roles: list[tuple[AxisSpec, ...]] = []
        for arg in node.args:
            if hasattr(arg, "meta"):
                aval = arg.meta.get("val")
                if torch is not None and isinstance(aval, torch.Tensor):
                    sh = tuple(int(d) for d in aval.shape)
                    in_shapes.append(sh)
                    in_roles.append(
                        node_roles.get(arg.name, tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in sh))
                    )
            elif isinstance(arg, (list, tuple)):
                for sub in arg:
                    if hasattr(sub, "meta"):
                        aval = sub.meta.get("val")
                        if torch is not None and isinstance(aval, torch.Tensor):
                            sh = tuple(int(d) for d in aval.shape)
                            in_shapes.append(sh)
                            in_roles.append(
                                node_roles.get(sub.name, tuple(AxisSpec(AxisRole.INDEPENDENT) for _ in sh))
                            )

        attrs = dict(node.kwargs)
        op_name = _normalize_aten_name(node.target)
        # Extract positional dim args for common ATen ops
        if op_name in ("transpose",) and len(node.args) >= 3:
            attrs.setdefault("dim0", node.args[1])
            attrs.setdefault("dim1", node.args[2])
        elif op_name in ("permute",) and len(node.args) >= 2:
            attrs.setdefault("dims", node.args[1])
        elif op_name in ("unsqueeze", "squeeze", "cumsum", "cumprod", "softmax", "_softmax", "log_softmax", "_log_softmax") and len(node.args) >= 2:
            if isinstance(node.args[1], int):
                attrs.setdefault("dim", node.args[1])
        elif op_name in ("sum", "mean", "amax", "amin", "max", "min", "var", "std", "logsumexp") and len(node.args) >= 2:
            if isinstance(node.args[1], (int, list, tuple)):
                attrs.setdefault("dim", node.args[1])
            if len(node.args) >= 3 and isinstance(node.args[2], bool):
                attrs.setdefault("keepdim", node.args[2])
        elif op_name in ("div", "div_", "true_divide") and len(node.args) >= 2:
            a0 = node.args[0]
            a0_is_tensor = hasattr(a0, "meta") and torch is not None and isinstance(a0.meta.get("val"), torch.Tensor)
            if not a0_is_tensor:
                attrs["_scalar_dividend"] = True
        elif op_name in ("rms_norm", "layer_norm", "native_layer_norm") and len(node.args) >= 2:
            if isinstance(node.args[1], (list, tuple)):
                attrs.setdefault("normalized_shape", node.args[1])
        elif op_name in ("cat", "stack") and len(node.args) >= 2 and isinstance(node.args[1], int):
            attrs.setdefault("dim", node.args[1])

        out_r, _req_in = propagate_op_axis_roles(
            op_name,
            in_shapes,
            out_shape,
            input_roles=in_roles,
            attrs=attrs,
        )
        node_roles[node.name] = out_r
    return node_roles


# ---------------------------------------------------------------------------
# Fusion Soundness Checker & Compound Mode 1 Region Pattern Recognizer
# ---------------------------------------------------------------------------


def detect_mode1_region_kind(ops: Sequence[str], *, dtypes: Sequence[str] = ()) -> RegionComputeKind | None:
    """Recognize compound Mode 1 in-kernel compute regions from a sequence of ATen op names."""
    norm = [_normalize_aten_name(o).rstrip("_") for o in ops]
    op_set = set(norm)

    # 1. RoPEPair: rotate_half (slice/chunk + neg + cat) + cos/sin mul/add
    if (
        "neg" in op_set
        and "cat" in op_set
        and "mul" in op_set
        and "add" in op_set
        and (
            "cos" in op_set
            or "sin" in op_set
            or any(x in op_set for x in ("slice", "chunk", "split", "narrow"))
        )
    ):
        return RegionComputeKind.ROPE_PAIR

    # 2. FusedAdamStep: exp_avg + exp_avg_sq + sqrt + div + add/sub/addcmul/addcdiv
    if (
        ("sqrt" in op_set or "rsqrt" in op_set)
        and ("addcmul" in op_set or ("mul" in op_set and "pow" in op_set) or norm.count("mul") >= 2)
        and ("addcdiv" in op_set or "div" in op_set or "true_divide" in op_set)
        and ("add" in op_set or "sub" in op_set or "lerp" in op_set)
        and len(norm) >= 5
    ):
        return RegionComputeKind.FUSED_ADAM_STEP

    # 3. BlockFp8Dequant: float8 cast (_to_copy/to) + block scale multiply
    if (
        any(dt in ("fp8", "float8_e4m3fn", "float8_e5m2") for dt in dtypes)
        and ("_to_copy" in op_set or "to" in op_set)
        and "mul" in op_set
    ):
        return RegionComputeKind.BLOCK_FP8_DEQUANT

    # 4. VarianceSumSq: x.pow(2).sum(-1) or x.square().sum(-1) -> RcUnaryAct(Square)
    if ("pow" in op_set or "square" in op_set) and "sum" in op_set:
        return RegionComputeKind.UNARY_SQUARE

    # 5. Simple unary/binary pointwise regions
    if len(norm) == 1:
        single = norm[0]
        return {
            "relu": RegionComputeKind.UNARY_RELU,
            "silu": RegionComputeKind.UNARY_SILU,
            "gelu": RegionComputeKind.UNARY_GELU,
            "square": RegionComputeKind.UNARY_SQUARE,
            "rsqrt": RegionComputeKind.UNARY_RSQRT,
            "add": RegionComputeKind.BINARY_ADD,
            "mul": RegionComputeKind.BINARY_MUL,
        }.get(single)

    return None


def check_fusion_axis_soundness(
    *,
    direction: str,  # "consumer_pipe" (Coll |> Compute) | "producer_pipe" (Compute |> Coll) | "ring_online"
    collective_op: str,
    collective_dim: int,
    compute_op: str,
    input_shapes: Sequence[tuple[int, ...]],
    output_shape: tuple[int, ...],
    input_index: int = 0,
    reduce_op: str | None = None,
    attrs: Mapping[str, Any] | None = None,
    region_ops: Sequence[str] = (),
    dtypes: Sequence[str] = (),
) -> FusionSoundnessDecision:
    """Strictly verify whether ``(Compute, Collective)`` can fuse along ``collective_dim``.

    Soundness rules (mirroring ``GenericFusionIR.v``):
    - ``consumer_pipe`` (``AllGather/AllToAll |> Compute``):
      REQUIRES ``per_input_required_roles[input_index][collective_dim].role == AxisIndependent``!
      (e.g., ``AllGather(dim=0) |> GEMM(A, B)`` -> M axis is ``AxisIndependent`` -> ACCEPTED;
       ``AllGather(dim=1) |> GEMM(A, B)`` -> K axis is ``AxisHomomorphic`` != ``AxisIndependent`` -> REFUSED!)
    - ``producer_pipe`` (``Compute |> ReduceScatter/AllGather/AllToAll``):
      REQUIRES ``output_axis_roles[collective_dim].role == AxisIndependent``!
      (e.g., ``GEMM |> ReduceScatter(dim=0)`` -> M axis is ``AxisIndependent`` -> ACCEPTED;
       ``RMSNorm(dim=-1) |> ReduceScatter(dim=-1)`` -> hidden dim is ``AxisCoupled`` -> REFUSED!)
    - ``ring_online`` (``P2P Ring |> Compute``):
      REQUIRES ``axis_spec.role == AxisOnlineMonoid and axis_spec.is_commutative``!
      (e.g., ``SDPA`` over ``Seq_KV`` -> ``AxisOnlineMonoid(is_commutative=True)`` -> ACCEPTED;
       non-commutative ``cumsum``/SSM scan -> ``AxisOnlineMonoid(is_commutative=False)`` -> REFUSED!)
    """
    out_roles, req_in_roles = propagate_op_axis_roles(
        compute_op, input_shapes, output_shape, attrs=attrs
    )
    region_kind = detect_mode1_region_kind(region_ops or (compute_op,), dtypes=dtypes)

    if direction == "consumer_pipe":
        if input_index >= len(req_in_roles) or not req_in_roles[input_index]:
            return FusionSoundnessDecision(
                admitted=False,
                pipe_kind="Refused",
                mode=FusionMode.UNFUSED,
                axis=collective_dim,
                axis_spec=None,
                reason=f"consumer_pipe input_index={input_index} has no axis roles",
            )
        in_r = req_in_roles[input_index]
        dim = _norm_dim(collective_dim, len(in_r))
        if not (0 <= dim < len(in_r)):
            return FusionSoundnessDecision(
                admitted=False,
                pipe_kind="Refused",
                mode=FusionMode.UNFUSED,
                axis=collective_dim,
                axis_spec=None,
                reason=f"consumer_pipe axis {collective_dim} out of bounds for ndim={len(in_r)}",
            )
        spec = in_r[dim]
        if spec.role != AxisRole.INDEPENDENT:
            return FusionSoundnessDecision(
                admitted=False,
                pipe_kind="Refused",
                mode=FusionMode.UNFUSED,
                axis=dim,
                axis_spec=spec,
                reason=(
                    f"consumer_pipe ({collective_op} |> {compute_op}) along dim={dim} refused: "
                    f"role is {spec.role.value} ({spec.reason}), requires AxisIndependent"
                ),
            )
        mode = FusionMode.MODE1_IN_KERNEL if region_kind is not None else FusionMode.MODE2_DUAL_STREAM
        return FusionSoundnessDecision(
            admitted=True,
            pipe_kind="FgsConsumerPipe",
            mode=mode,
            axis=dim,
            axis_spec=spec,
            region_kind=region_kind,
            reason=f"consumer_pipe ({collective_op} |> {compute_op}) dim={dim} is AxisIndependent",
        )

    if direction == "producer_pipe":
        if not out_roles:
            return FusionSoundnessDecision(
                admitted=False,
                pipe_kind="Refused",
                mode=FusionMode.UNFUSED,
                axis=collective_dim,
                axis_spec=None,
                reason="producer_pipe compute has empty output axis roles",
            )
        dim = _norm_dim(collective_dim, len(out_roles))
        if not (0 <= dim < len(out_roles)):
            return FusionSoundnessDecision(
                admitted=False,
                pipe_kind="Refused",
                mode=FusionMode.UNFUSED,
                axis=collective_dim,
                axis_spec=None,
                reason=f"producer_pipe axis {collective_dim} out of bounds for ndim={len(out_roles)}",
            )
        spec = out_roles[dim]
        if spec.role != AxisRole.INDEPENDENT:
            return FusionSoundnessDecision(
                admitted=False,
                pipe_kind="Refused",
                mode=FusionMode.UNFUSED,
                axis=dim,
                axis_spec=spec,
                reason=(
                    f"producer_pipe ({compute_op} |> {collective_op}) along dim={dim} refused: "
                    f"role is {spec.role.value} ({spec.reason}), requires AxisIndependent"
                ),
            )
        if collective_op in ("reduce_scatter_tensor", "reduce_scatter") and reduce_op is not None:
            if reduce_op.lower() not in ("sum", "max", "min"):
                return FusionSoundnessDecision(
                    admitted=False,
                    pipe_kind="Refused",
                    mode=FusionMode.UNFUSED,
                    axis=dim,
                    axis_spec=spec,
                    reason=f"producer_pipe reduce_scatter op={reduce_op} is unsupported",
                )
        mode = FusionMode.MODE1_IN_KERNEL if region_kind is not None else FusionMode.MODE2_DUAL_STREAM
        return FusionSoundnessDecision(
            admitted=True,
            pipe_kind="FgsProducerPipe",
            mode=mode,
            axis=dim,
            axis_spec=spec,
            region_kind=region_kind,
            reason=f"producer_pipe ({compute_op} |> {collective_op}) dim={dim} is AxisIndependent",
        )

    if direction == "ring_online":
        if input_index >= len(req_in_roles) or not req_in_roles[input_index]:
            return FusionSoundnessDecision(
                admitted=False,
                pipe_kind="Refused",
                mode=FusionMode.UNFUSED,
                axis=collective_dim,
                axis_spec=None,
                reason="ring_online input has no axis roles",
            )
        in_r = req_in_roles[input_index]
        dim = _norm_dim(collective_dim, len(in_r))
        if not (0 <= dim < len(in_r)):
            return FusionSoundnessDecision(
                admitted=False,
                pipe_kind="Refused",
                mode=FusionMode.UNFUSED,
                axis=collective_dim,
                axis_spec=None,
                reason=f"ring_online axis {collective_dim} out of bounds for ndim={len(in_r)}",
            )
        spec = in_r[dim]
        if spec.role == AxisRole.ONLINE_MONOID and spec.is_commutative:
            return FusionSoundnessDecision(
                admitted=True,
                pipe_kind="FgsRingOnline",
                mode=FusionMode.MODE2_DUAL_STREAM,
                axis=dim,
                axis_spec=spec,
                reason=f"ring_online ({compute_op}) dim={dim} is commutative AxisOnlineMonoid",
            )
        return FusionSoundnessDecision(
            admitted=False,
            pipe_kind="Refused",
            mode=FusionMode.UNFUSED,
            axis=dim,
            axis_spec=spec,
            reason=(
                f"ring_online ({compute_op}) along dim={dim} refused: "
                f"role={spec.role.value}, is_commutative={spec.is_commutative} ({spec.reason})"
            ),
        )

    return FusionSoundnessDecision(
        admitted=False,
        pipe_kind="Refused",
        mode=FusionMode.UNFUSED,
        axis=collective_dim,
        axis_spec=None,
        reason=f"unknown fusion direction: {direction!r}",
    )


# ---------------------------------------------------------------------------
# Rocq multigpu_core fuse-generic-ir Validation Bridge
# ---------------------------------------------------------------------------


def validate_generic_fusion_ir(
    ir_dict: Mapping[str, Any],
    *,
    core_path: Path | str | None = None,
    capabilities: frozenset[str] | None = None,
    fail_closed: bool = False,
) -> GenericFusionValidationResult:
    """Validate generic fusion IR via sealed ``multigpu_core fuse-generic-ir``.

    Dynamically probes ``capabilities`` for ``fuse-generic-ir``:
    - When present: invokes ``multigpu_core fuse-generic-ir`` on stdin and fails
      closed on non-zero exit, malformed JSON, or rejected status.
    - When absent:
      - If ``fail_closed=True`` (e.g. ``ShardedSession``): raises ``RuntimeError``
        (or ``ShardedVerificationError`` when wrapped by ``ShardedSession``).
      - If ``fail_closed=False`` (runtime fallback before ``fuse-generic-ir`` is
        built): returns an explicitly tagged ``python:aten_axis_propagator`` result.
    """
    exe = Path(core_path).expanduser().resolve() if core_path is not None else default_multigpu_core_path()
    caps = capabilities if capabilities is not None else probe_multigpu_core_subcommands(exe)

    if "fuse-generic-ir" not in caps:
        if fail_closed:
            raise RuntimeError(
                f"kcert.generic_fusion: multigpu_core at {exe} does not support "
                "'fuse-generic-ir' (fail-closed)"
            )
        raw_stages = ir_dict.get("stages", ())
        parsed = tuple(
            GenericFusionStage(
                id=str(s.get("id", f"g{i}")),
                kind=str(s.get("kind", "GsCompute")),
                op=str(s.get("op", "")),
                fusion_dim=s.get("fusion_dim"),
                reduce_op=s.get("reduce_op"),
                mode=FusionMode(s["mode"]) if s.get("mode") in {m.value for m in FusionMode} else FusionMode.UNFUSED,
                params=dict(s.get("params") or {}),
                source_stages=tuple(s.get("source_stages", ())),
            )
            for i, s in enumerate(raw_stages)
            if isinstance(s, Mapping)
        )
        return GenericFusionValidationResult(
            ok=True,
            verified_by="python:aten_axis_propagator",
            stages=parsed,
            refusals=(),
            raw_output={"status": "local_precheck", "stages": list(raw_stages)},
        )

    if not exe.is_file():
        raise RuntimeError(f"kcert.generic_fusion: multigpu_core binary not found at {exe} (fail-closed)")

    payload = json.dumps(dict(ir_dict), sort_keys=True).encode("utf-8")
    try:
        proc = subprocess.run([str(exe), "fuse-generic-ir"], input=payload, capture_output=True)
    except OSError as exc:
        raise RuntimeError(
            f"kcert.generic_fusion: failed to invoke {exe} fuse-generic-ir: {exc} (fail-closed)"
        ) from exc

    if proc.returncode != 0:
        detail = (
            proc.stderr.decode("utf-8", errors="replace").strip()
            or proc.stdout.decode("utf-8", errors="replace").strip()
            or f"exit code {proc.returncode}"
        )
        raise RuntimeError(
            f"kcert.generic_fusion: multigpu_core fuse-generic-ir failed (rc={proc.returncode}): {detail}"
        )

    try:
        out = json.loads(proc.stdout.decode("utf-8"))
    except (UnicodeDecodeError, ValueError) as exc:
        raise RuntimeError(
            f"kcert.generic_fusion: multigpu_core fuse-generic-ir returned invalid JSON: {exc}"
        ) from exc

    if not isinstance(out, dict):
        raise RuntimeError("kcert.generic_fusion: multigpu_core fuse-generic-ir returned non-object JSON")
    if out.get("status") in ("error", "rejected"):
        reason = out.get("error") or out.get("reason") or out.get("status")
        raise RuntimeError(f"kcert.generic_fusion: multigpu_core fuse-generic-ir rejected IR: {reason}")

    out_stages = out.get("stages")
    if not isinstance(out_stages, list) or not all(isinstance(s, dict) for s in out_stages):
        raise RuntimeError("kcert.generic_fusion: multigpu_core fuse-generic-ir returned malformed 'stages'")
    out_refusals = out.get("fusion_refusals", out.get("refusals", []))
    if not isinstance(out_refusals, list):
        raise RuntimeError("kcert.generic_fusion: multigpu_core fuse-generic-ir returned malformed 'refusals'")

    parsed_stages: list[GenericFusionStage] = []
    for i, s in enumerate(out_stages):
        mode_raw = s.get("mode", FusionMode.UNFUSED.value)
        mode = FusionMode(mode_raw) if mode_raw in {m.value for m in FusionMode} else FusionMode.UNFUSED
        rk_raw = s.get("region_kind")
        rk = RegionComputeKind(rk_raw) if rk_raw in {r.value for r in RegionComputeKind} else None
        parsed_stages.append(
            GenericFusionStage(
                id=str(s.get("id", f"fg{i}")),
                kind=str(s.get("kind", "GsCompute")),
                op=str(s.get("op", "")),
                fusion_dim=s.get("fusion_dim"),
                reduce_op=s.get("reduce_op"),
                region_kind=rk,
                mode=mode,
                params=dict(s.get("params") or {}),
                source_stages=tuple(s.get("source_stages", ())),
            )
        )
    ok = out.get("pipeline_ok", True) is not False
    return GenericFusionValidationResult(
        ok=ok,
        verified_by="multigpu_core:fuse-generic-ir" if ok else "unverified:multigpu_core:fuse-generic-ir",
        stages=tuple(parsed_stages),
        refusals=tuple(dict(r) for r in out_refusals if isinstance(r, Mapping)),
        raw_output=out,
    )


# ---------------------------------------------------------------------------
# FX Fake-Tensor Tracer with Soundness Gates & Local Multi-Rank Trace Equivalence
# ---------------------------------------------------------------------------


class _FxTraceState:
    def __init__(self, *, rank: int, world_size: int, expected_group: Any = None) -> None:
        self.rank = rank
        self.world_size = world_size
        self.expected_group = expected_group
        self.rank_dependent = False
        self.dynamic_splits = False
        self.saw_p2p = False
        self.non_default_group = False
        self.collectives_seen: list[str] = []


class _FakeWork:
    def __init__(self, tensor: Any = None) -> None:
        self._tensor = tensor

    def wait(self, timeout: Any = None) -> bool:
        if self._tensor is not None and torch is not None:
            torch.ops.kcert_fx_dist.wait_work(self._tensor)
        return True


@contextmanager
def _intercept_dist_for_fx_trace(state: _FxTraceState) -> Iterator[None]:
    """Temporarily replace ``torch.distributed.*`` with ``kcert_fx_dist::*`` custom ops for fake tracing."""
    if dist is None or torch is None:
        yield
        return
    _ensure_fx_dist_custom_ops()

    saved: dict[str, Any] = {}

    def _check_group(group: Any) -> None:
        if group is None:
            return
        if state.expected_group is not None and group is state.expected_group:
            return
        if (
            state.expected_group is None
            and dist is not None
            and dist.is_initialized()
            and getattr(dist, "group", None) is not None
            and group is dist.group.WORLD
        ):
            return
        state.non_default_group = True

    def _trace_get_rank(group: Any = None) -> int:
        _check_group(group)
        state.rank_dependent = True
        return state.rank

    def _trace_get_world_size(group: Any = None) -> int:
        _check_group(group)
        return state.world_size

    def _trace_all_reduce(tensor: Any, op: Any = None, group: Any = None, async_op: bool = False) -> Any:
        _check_group(group)
        op_str = _reduce_op_name(op) or "sum"
        state.collectives_seen.append("all_reduce")
        res = torch.ops.kcert_fx_dist.all_reduce(tensor, op_str)
        tensor.copy_(res)
        return _FakeWork(tensor) if async_op else None

    def _trace_all_gather_into_tensor(output_tensor: Any, input_tensor: Any, group: Any = None, async_op: bool = False) -> Any:
        _check_group(group)
        state.collectives_seen.append("all_gather_into_tensor")
        res = torch.ops.kcert_fx_dist.all_gather_into_tensor(input_tensor, state.world_size)
        output_tensor.copy_(res.reshape(output_tensor.shape))
        return _FakeWork(output_tensor) if async_op else None

    def _trace_all_gather(tensor_list: Any, tensor: Any, group: Any = None, async_op: bool = False) -> Any:
        _check_group(group)
        state.collectives_seen.append("all_gather")
        stacked = torch.ops.kcert_fx_dist.all_gather(tensor, state.world_size)
        for i, out_t in enumerate(tensor_list):
            out_t.copy_(stacked[i].reshape(out_t.shape))
        return _FakeWork(stacked) if async_op else None

    def _trace_reduce_scatter_tensor(output: Any, input: Any, op: Any = None, group: Any = None, async_op: bool = False) -> Any:
        _check_group(group)
        op_str = _reduce_op_name(op) or "sum"
        state.collectives_seen.append("reduce_scatter_tensor")
        res = torch.ops.kcert_fx_dist.reduce_scatter_tensor(input, state.world_size, op_str)
        output.copy_(res.reshape(output.shape))
        return _FakeWork(output) if async_op else None

    def _trace_all_to_all_single(
        output: Any,
        input: Any,
        output_split_sizes: Any = None,
        input_split_sizes: Any = None,
        group: Any = None,
        async_op: bool = False,
    ) -> Any:
        _check_group(group)
        state.collectives_seen.append("all_to_all_single")
        if output_split_sizes is not None or input_split_sizes is not None:
            state.dynamic_splits = True
        res = torch.ops.kcert_fx_dist.all_to_all_single(input, state.world_size)
        output.copy_(res.reshape(output.shape))
        return _FakeWork(output) if async_op else None

    def _trace_all_to_all(output_tensor_list: Any, input_tensor_list: Any, group: Any = None, async_op: bool = False) -> Any:
        _check_group(group)
        state.collectives_seen.append("all_to_all")
        stacked = torch.stack([t.contiguous() for t in input_tensor_list], dim=0)
        res = torch.ops.kcert_fx_dist.all_to_all(stacked, state.world_size)
        for i, out_t in enumerate(output_tensor_list):
            out_t.copy_(res[i].reshape(out_t.shape))
        return _FakeWork(res) if async_op else None

    def _trace_batch_isend_irecv(p2p_op_list: Any) -> list[Any]:
        state.saw_p2p = True
        state.collectives_seen.append("batch_isend_irecv")
        works: list[Any] = []
        for op in p2p_op_list:
            _check_group(getattr(op, "group", None))
            t = getattr(op, "tensor", None)
            if isinstance(t, torch.Tensor):
                res = torch.ops.kcert_fx_dist.p2p_exchange(t, 0, 0)
                works.append(_FakeWork(res))
        return works or [_FakeWork()]

    overrides = {
        "is_initialized": lambda: state.world_size > 1,
        "get_rank": _trace_get_rank,
        "get_world_size": _trace_get_world_size,
        "all_reduce": _trace_all_reduce,
        "all_gather_into_tensor": _trace_all_gather_into_tensor,
        "all_gather": _trace_all_gather,
        "reduce_scatter_tensor": _trace_reduce_scatter_tensor,
        "all_to_all_single": _trace_all_to_all_single,
        "all_to_all": _trace_all_to_all,
        "batch_isend_irecv": _trace_batch_isend_irecv,
    }
    for name, fn in overrides.items():
        if hasattr(dist, name):
            saved[name] = getattr(dist, name)
            setattr(dist, name, fn)
    try:
        yield
    finally:
        for name, orig in saved.items():
            setattr(dist, name, orig)


def _plan_digest63(plan_payload: Mapping[str, Any]) -> int:
    """Deterministic non-zero 60-bit positive integer digest for plan identification."""
    raw = json.dumps(plan_payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = int(hashlib.sha256(raw).hexdigest()[:15], 16)
    return digest if digest != 0 else 1


def _check_source_rank_dependence(fn: Callable[..., Any]) -> bool:
    try:
        src = inspect.getsource(fn)
    except (OSError, TypeError):
        return False
    return detect_rank_dependent_control_flow(src)


def _fx_canon_val(v: Any) -> Any:
    if hasattr(v, "op") and hasattr(v, "name"):
        return ("node", str(v.name))
    if isinstance(v, (list, tuple)):
        return tuple(_fx_canon_val(x) for x in v)
    if isinstance(v, dict):
        return tuple(sorted((str(k), _fx_canon_val(val)) for k, val in v.items()))
    if torch is not None and isinstance(v, torch.dtype):
        return ("dtype", str(v))
    if torch is not None and isinstance(v, torch.device):
        return ("device", str(v.type))
    if isinstance(v, (int, float, bool, str, type(None))):
        return (type(v).__name__, v)
    return ("obj", str(v))


def _fx_graph_signature(gm: Any) -> tuple[Any, ...]:
    """Canonical structural + constant signature of a fake-traced FX graph."""
    sig: list[Any] = []
    for node in gm.graph.nodes:
        val = node.meta.get("val")
        meta_sig = (
            (tuple(int(d) for d in val.shape), str(val.dtype))
            if (torch is not None and isinstance(val, torch.Tensor))
            else None
        )
        sig.append(
            (
                node.op,
                str(node.target),
                _fx_canon_val(node.args),
                _fx_canon_val(node.kwargs),
                meta_sig,
            )
        )
    return tuple(sig)


def _is_float_mode1_dtype(dtype: Any) -> bool:
    if torch is None:
        return False
    return dtype in (torch.float32, torch.bfloat16, torch.float16)


def _any_tensor_requires_grad(args: Sequence[Any], kwargs: Mapping[str, Any]) -> bool:
    """Recursively check whether any tensor in ``args`` or ``kwargs`` has ``requires_grad=True``."""
    if torch is None:
        return False
    stack: list[Any] = list(args)
    if kwargs:
        stack.extend(kwargs.values())
    while stack:
        item = stack.pop()
        if isinstance(item, torch.Tensor):
            if item.requires_grad:
                return True
        elif isinstance(item, (list, tuple)):
            stack.extend(item)
        elif isinstance(item, dict):
            stack.extend(item.values())
    return False


def _resolve_torch_dtype(dt_name: str) -> Any:
    if torch is None:
        return None
    mapping = {
        "float32": torch.float32,
        "f32": torch.float32,
        "bfloat16": torch.bfloat16,
        "bf16": torch.bfloat16,
        "float16": torch.float16,
        "f16": torch.float16,
    }
    return mapping.get(str(dt_name).replace("torch.", "").lower())


def _is_fp8_e4m3fn_dtype(dtype: Any) -> bool:
    if torch is None:
        return False
    return hasattr(torch, "float8_e4m3fn") and dtype == torch.float8_e4m3fn


def _is_fp8_or_u8_dtype(dtype: Any) -> bool:
    if torch is None:
        return False
    if hasattr(torch, "float8_e5m2") and dtype == torch.float8_e5m2:
        return False
    fp8_types: list[Any] = [torch.uint8]
    if hasattr(torch, "float8_e4m3fn"):
        fp8_types.append(torch.float8_e4m3fn)
    return dtype in tuple(fp8_types)


def _extract_fn_default_arg(fn: Callable[..., Any], param_name: str, default: Any) -> Any:
    try:
        sig = inspect.signature(fn)
        p = sig.parameters.get(param_name)
        if p is not None and p.default is not inspect.Parameter.empty:
            return p.default
    except (ValueError, TypeError):
        pass
    return default


def _inspect_step_param_info(fn: Callable[..., Any]) -> tuple[int | None, bool]:
    """Return ``(positional_step_idx, can_bucket_step)`` for Adam-like ``step`` parameters."""
    step_idx: int | None = None
    try:
        sig = inspect.signature(fn)
        for idx, (pname, param) in enumerate(sig.parameters.items()):
            if pname == "step" and param.kind in (
                inspect.Parameter.POSITIONAL_ONLY,
                inspect.Parameter.POSITIONAL_OR_KEYWORD,
            ):
                step_idx = idx
                break
    except (ValueError, TypeError):
        return None, False

    can_bucket = True
    try:
        src = textwrap.dedent(inspect.getsource(fn))
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.If):
                names = {n.id for n in ast.walk(node.test) if isinstance(n, ast.Name)}
                if "step" in names:
                    # Check if comparing step to any constant > 1 or arbitrary expression
                    consts = [
                        n.value
                        for n in ast.walk(node.test)
                        if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)) and not isinstance(n.value, bool)
                    ]
                    if any(c > 1 for c in consts) or not consts:
                        can_bucket = False
                        break
    except (OSError, TypeError, SyntaxError):
        can_bucket = True
    return step_idx, can_bucket


def _try_plan_triton_fp8_alltoall(
    fn: Callable[..., Any],
    sample_args: Sequence[Any],
    sample_kwargs: Mapping[str, Any],
    *,
    world_size: int,
    core_path: Path | None = None,
    capabilities: frozenset[str] | None = None,
) -> GenericFusionPlan | None:
    """Strict AST-verified intake for Triton block-FP8 dequant + ``all_to_all_single`` (e.g., PKB #20)."""
    if torch is None or world_size <= 1 or world_size > 8:
        return None
    try:
        src = textwrap.dedent(inspect.getsource(fn))
    except (OSError, TypeError):
        return None
    src_l = src.lower()
    if "e5m2" in src_l:
        return None
    if "all_to_all_single" not in src_l or "dequant" not in src_l or ("fp8" not in src_l and "float8" not in src_l):
        return None
    if detect_rank_dependent_control_flow(src):
        return None

    # Parse AST strictly: refuse any extra compute statements, loops, aug-assigns, or extra collectives
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return None
    fn_defs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if len(fn_defs) != 1:
        return None
    fdef = fn_defs[0]
    param_names = [a.arg for a in fdef.args.args]
    if len(param_names) < 2:
        return None

    allowed_calls = frozenset(
        {
            "get_world_size", "numel", "view", "reshape", "contiguous",
            "empty", "empty_like", "cdiv", "all_to_all_single",
        }
    )
    tensor_vars: set[str] = {param_names[0], param_names[1]}
    saw_triton_dequant = False
    saw_a2a = False
    a2a_out_var: str | None = None
    a2a_in_var: str | None = None
    ret_var: str | None = None
    out_dtype_str = "float32"

    def _call_short_name(call: ast.Call) -> str | None:
        if isinstance(call.func, ast.Name):
            return call.func.id
        if isinstance(call.func, ast.Attribute):
            return call.func.attr
        return None

    def _check_expr(expr: ast.AST, *, allow_triton_call: bool = False) -> bool:
        nonlocal saw_triton_dequant, saw_a2a, a2a_out_var, a2a_in_var, out_dtype_str
        for sub in ast.walk(expr):
            if isinstance(sub, ast.Call):
                if isinstance(sub.func, ast.Subscript):
                    # Triton launch: kernel[grid](...)
                    if not allow_triton_call:
                        return False
                    kname = (
                        sub.func.value.id
                        if isinstance(sub.func.value, ast.Name)
                        else (sub.func.value.attr if isinstance(sub.func.value, ast.Attribute) else "")
                    )
                    if "dequant" not in kname.lower() or saw_triton_dequant:
                        return False
                    saw_triton_dequant = True
                    continue
                cname = _call_short_name(sub)
                if cname is None or cname not in allowed_calls:
                    return False
                if cname in ("empty", "empty_like"):
                    for kw in sub.keywords:
                        if kw.arg == "dtype":
                            if (
                                isinstance(kw.value, ast.Attribute)
                                and isinstance(kw.value.value, ast.Name)
                                and kw.value.value.id == "torch"
                                and kw.value.attr in ("float32", "bfloat16", "float16")
                            ):
                                out_dtype_str = kw.value.attr
                            else:
                                return False
                if cname == "all_to_all_single":
                    if saw_a2a or len(sub.args) < 2:
                        return False
                    for kw in sub.keywords:
                        if kw.arg in ("output_split_sizes", "input_split_sizes", "async_op"):
                            return False
                        if kw.arg == "group":
                            if not (
                                (isinstance(kw.value, ast.Constant) and kw.value.value is None)
                                or (isinstance(kw.value, ast.Name) and kw.value.id == "group" and "group" in sample_kwargs)
                            ):
                                return False
                    if not (isinstance(sub.args[0], ast.Name) and isinstance(sub.args[1], ast.Name)):
                        return False
                    saw_a2a = True
                    a2a_out_var = sub.args[0].id
                    a2a_in_var = sub.args[1].id
                if cname == "get_world_size":
                    if sub.args:
                        return False
                    for kw in sub.keywords:
                        if kw.arg == "group":
                            if not (
                                (isinstance(kw.value, ast.Constant) and kw.value.value is None)
                                or (isinstance(kw.value, ast.Name) and kw.value.id == "group" and "group" in sample_kwargs)
                            ):
                                return False
            elif isinstance(sub, ast.BinOp):
                # Allow integer shape arithmetic (e.g. local_y.numel() // world_size, chunk_numel % block_size);
                # refuse any BinOp directly on tensor variables (e.g. x + bias, out * scale)!
                def _is_scalar_expr(e: ast.AST) -> bool:
                    if isinstance(e, ast.Constant):
                        return True
                    if isinstance(e, ast.Name):
                        return e.id not in tensor_vars
                    if isinstance(e, ast.Call):
                        return _call_short_name(e) in ("numel", "dim", "cdiv", "len", "int")
                    if isinstance(e, ast.Subscript):
                        return isinstance(e.value, ast.Attribute) and e.value.attr == "shape"
                    if isinstance(e, ast.BinOp):
                        return _is_scalar_expr(e.left) and _is_scalar_expr(e.right)
                    if isinstance(e, ast.UnaryOp):
                        return _is_scalar_expr(e.operand)
                    return False

                if not (_is_scalar_expr(sub.left) and _is_scalar_expr(sub.right)):
                    return False
            elif isinstance(sub, ast.UnaryOp) and not isinstance(sub.op, ast.USub):
                return False
        return True

    def _check_stmts(stmts: Sequence[ast.stmt], *, in_if: bool = False) -> bool:
        nonlocal ret_var
        for st in stmts:
            if isinstance(st, (ast.Assign, ast.AnnAssign)):
                val = st.value
                if val is None or not _check_expr(val):
                    return False
                targets = st.targets if isinstance(st, ast.Assign) else [st.target]
                is_tensor_rhs = (
                    (isinstance(val, ast.Name) and val.id in tensor_vars)
                    or (
                        isinstance(val, ast.Call)
                        and _call_short_name(val) in ("view", "reshape", "contiguous", "empty", "empty_like")
                    )
                )
                for tgt in targets:
                    if isinstance(tgt, ast.Name) and is_tensor_rhs:
                        tensor_vars.add(tgt.id)
            elif isinstance(st, ast.Assert):
                if not _check_expr(st.test):
                    return False
            elif isinstance(st, ast.If) and not in_if:
                if st.orelse or not _check_expr(st.test):
                    return False
                if not _check_stmts(st.body, in_if=True):
                    return False
            elif isinstance(st, ast.Expr):
                if not _check_expr(st.value, allow_triton_call=True):
                    return False
            elif isinstance(st, ast.Return) and not in_if:
                if not isinstance(st.value, ast.Name) or ret_var is not None:
                    return False
                ret_var = st.value.id
            else:
                return False
        return True

    if not _check_stmts(fdef.body):
        return None
    if not (saw_triton_dequant and saw_a2a and ret_var is not None and ret_var == a2a_out_var and a2a_in_var is not None):
        return None

    y_slot: int | str = 0 if len(sample_args) >= 1 else param_names[0]
    s_slot: int | str = 1 if len(sample_args) >= 2 else param_names[1]
    local_y = sample_args[0] if len(sample_args) >= 1 else sample_kwargs.get(param_names[0], sample_kwargs.get("local_y"))
    local_s = sample_args[1] if len(sample_args) >= 2 else sample_kwargs.get(param_names[1], sample_kwargs.get("local_s"))
    if not (isinstance(local_y, torch.Tensor) and isinstance(local_s, torch.Tensor)):
        return None
    if not _is_fp8_or_u8_dtype(local_y.dtype) or local_s.dtype != torch.float32:
        return None
    if local_y.dim() < 1 or int(local_y.shape[0]) % world_size != 0:
        return None

    bs_slot: int | str | None = None
    if len(sample_args) >= 3 and isinstance(sample_args[2], int) and not isinstance(sample_args[2], bool):
        block_size = int(sample_args[2])
        bs_slot = 2
    elif "block_size" in sample_kwargs and isinstance(sample_kwargs["block_size"], int) and not isinstance(sample_kwargs["block_size"], bool):
        block_size = int(sample_kwargs["block_size"])
        bs_slot = "block_size"
    else:
        block_size = int(_extract_fn_default_arg(fn, "block_size", 128))
    if block_size <= 0:
        return None

    num_elements = int(local_y.numel())
    if num_elements > 0:
        if num_elements % world_size != 0:
            return None
        chunk_numel = num_elements // world_size
        if chunk_numel % block_size != 0 or int(local_s.numel()) < num_elements // block_size:
            return None

    fn_name = getattr(fn, "__name__", "<anonymous>")
    comp_stage = GenericFusionStage(
        id="c_0_block_fp8_dequant",
        kind="GsCompute",
        op="block_fp8_dequant",
        axis_roles=(
            AxisSpec(AxisRole.INDEPENDENT, reason="fp8_a2a_rank_axis"),
            AxisSpec(AxisRole.INDEPENDENT, reason="fp8_a2a_elem_axis"),
        ),
        region_kind=RegionComputeKind.BLOCK_FP8_DEQUANT,
        mode=FusionMode.MODE1_IN_KERNEL,
        params={"block_size": block_size, "out_dtype": out_dtype_str},
    )
    coll_stage = GenericFusionStage(
        id="d_1_all_to_all_single",
        kind="GsCollective",
        op="all_to_all_single",
        fusion_dim=0,
        reduce_op="sum",
        params={"world_size": world_size},
    )
    stages = (comp_stage, coll_stage)
    dec = FusionSoundnessDecision(
        admitted=True,
        pipe_kind="FgsProducerPipe",
        mode=FusionMode.MODE1_IN_KERNEL,
        axis=0,
        axis_spec=AxisSpec(AxisRole.INDEPENDENT, reason="fp8_a2a_rank_axis"),
        region_kind=RegionComputeKind.BLOCK_FP8_DEQUANT,
        reason="producer_pipe (block_fp8_dequant |> all_to_all_single) dim=0 is AxisIndependent",
    )
    plan_params: dict[str, Any] = {
        "pattern": "fp8_dequant_alltoall",
        "collective": "all_to_all_single",
        "block_size": block_size,
        "out_dtype": out_dtype_str,
        "arg_slots": {"local_y": y_slot, "local_s": s_slot, "block_size": bs_slot},
    }
    tentative = GenericFusionPlan(
        fn_name=fn_name,
        world_size=world_size,
        admitted=True,
        mode=FusionMode.MODE1_IN_KERNEL,
        pipe_kind="FgsProducerPipe",
        stages=stages,
        decisions=(dec,),
        params=plan_params,
    )
    val_res = validate_generic_fusion_ir(
        tentative.to_ir_dict(),
        core_path=core_path,
        capabilities=capabilities,
        fail_closed=False,
    )
    admitted = bool(val_res.ok)
    digest = _plan_digest63(
        {
            "fn_name": fn_name,
            "world_size": world_size,
            "admitted": admitted,
            "mode": FusionMode.MODE1_IN_KERNEL.value,
            "pipe_kind": "FgsProducerPipe",
            "params": plan_params,
            "stages": [s.to_dict() for s in stages],
        }
    ) if admitted else 0
    return GenericFusionPlan(
        fn_name=fn_name,
        world_size=world_size,
        admitted=admitted,
        mode=FusionMode.MODE1_IN_KERNEL if admitted else FusionMode.UNFUSED,
        pipe_kind="FgsProducerPipe" if admitted else "PathBFallback",
        stages=val_res.stages if val_res.stages else stages,
        decisions=(dec,),
        refusal_reason="" if admitted else "fuse_generic_ir_rejected",
        verified_by=val_res.verified_by,
        plan_digest63=digest,
        params=plan_params,
    )


_LAYOUT_ALLOC_OPS = frozenset(
    {
        "empty", "empty_like", "new_empty", "view", "reshape", "_unsafe_view",
        "clone", "contiguous", "copy_", "copy", "detach", "alias",
        "select", "slice", "narrow", "split", "chunk", "tensor_split", "unbind",
        "unsqueeze", "squeeze", "transpose", "permute", "t", "cat", "concat", "stack",
        "getitem",
    }
)


def _extract_sdpa_schema_attrs(sdpa_node: Any) -> tuple[bool, bool, float | None, Any | None]:
    """Bind ATen SDPA node args/kwargs via its PyTorch schema.

    Returns ``(ok, is_causal, scale, scale_node)``. ``ok`` is False when
    ``attn_mask`` is set, ``dropout_p != 0.0``, or ``enable_gqa`` is True.
    If ``scale`` is an FX placeholder node, ``scale`` is None and ``scale_node``
    holds that placeholder node so runtime scale values are fetched dynamically.
    """
    schema = getattr(sdpa_node.target, "_schema", None)
    bound: dict[str, Any] = {}
    if schema is not None:
        for idx, arg_def in enumerate(schema.arguments):
            if idx < len(sdpa_node.args):
                bound[arg_def.name] = sdpa_node.args[idx]
            elif arg_def.name in sdpa_node.kwargs:
                bound[arg_def.name] = sdpa_node.kwargs[arg_def.name]
            else:
                bound[arg_def.name] = arg_def.default_value
    else:
        bound = dict(sdpa_node.kwargs)

    attn_mask = bound.get("attn_mask", None)
    if attn_mask is not None:
        return False, False, None, None
    dropout_p = bound.get("dropout_p", 0.0)
    if not isinstance(dropout_p, (int, float)) or isinstance(dropout_p, bool) or float(dropout_p) != 0.0:
        return False, False, None, None
    enable_gqa = bound.get("enable_gqa", False)
    if not isinstance(enable_gqa, bool) or enable_gqa:
        return False, False, None, None
    raw_causal = bound.get("is_causal", False)
    if not isinstance(raw_causal, bool):
        return False, False, None, None
    is_causal = bool(raw_causal)
    scale_val = bound.get("scale", None)
    if scale_val is None:
        return True, is_causal, None, None
    if isinstance(scale_val, (int, float)) and not isinstance(scale_val, bool):
        return True, is_causal, float(scale_val), None
    if getattr(scale_val, "op", None) == "placeholder":
        return True, is_causal, None, scale_val
    return False, False, None, None


def _analyze_fx_graph_for_fusion(
    gm: Any,
    *,
    fn_name: str,
    world_size: int,
    fn: Callable[..., Any] | None = None,
    sample_args: Sequence[Any] = (),
    sample_kwargs: Mapping[str, Any] | None = None,
    core_path: Path | None = None,
    capabilities: frozenset[str] | None = None,
) -> GenericFusionPlan:
    """Analyze a fake-traced FX graph via ATen ``tile_axis_role`` propagation & build a certified plan."""
    sample_kwargs = sample_kwargs or {}
    node_roles = propagate_aten_axis_roles(gm)
    nodes = list(gm.graph.nodes)

    decisions: list[FusionSoundnessDecision] = []
    dist_nodes: list[tuple[int, Any, str]] = []
    compute_nodes: list[tuple[int, Any, str]] = []
    all_op_nodes: list[tuple[int, Any, str]] = []
    all_dtypes: set[str] = set()
    placeholders: list[Any] = []
    has_non_cf_op = False

    for idx, node in enumerate(nodes):
        val = node.meta.get("val")
        if torch is not None and isinstance(val, torch.Tensor):
            all_dtypes.add(str(val.dtype).replace("torch.", ""))
        if node.op == "placeholder":
            placeholders.append(node)
            continue
        if node.op in ("call_method", "call_module", "get_attr"):
            has_non_cf_op = True
            continue
        if node.op != "call_function":
            continue
        dt_kw = node.kwargs.get("dtype")
        if torch is not None and isinstance(dt_kw, torch.dtype):
            all_dtypes.add(str(dt_kw).replace("torch.", ""))
        tstr = str(node.target)
        if "kcert_fx_dist" in tstr:
            coll_op = tstr.split(".")[-2] if tstr.endswith(".default") else tstr.split(".")[-1]
            if coll_op != "wait_work":
                dist_nodes.append((idx, node, coll_op))
        else:
            op_name = _normalize_aten_name(node.target)
            all_op_nodes.append((idx, node, op_name))
            if (
                op_name in _MATMUL_OPS
                or op_name in _SDPA_OPS
                or op_name in _COUPLED_REDUCE_OPS
                or op_name in _NONCOMMUTATIVE_SCAN_OPS
            ):
                compute_nodes.append((idx, node, op_name))

    if not dist_nodes:
        return GenericFusionPlan(
            fn_name=fn_name,
            world_size=world_size,
            admitted=False,
            mode=FusionMode.UNFUSED,
            pipe_kind="PathBFallback",
            stages=(),
            refusal_reason="no_collectives_in_traced_graph",
        )

    pos_count = len(sample_args)
    kw_keys = tuple(sample_kwargs.keys())
    # P0-A: PyTree flattening of list/tuple/dict args expands placeholders beyond
    # (sample_args, sample_kwargs), shifting positional indices. Leave ph_to_slot
    # empty whenever any argument is a container or placeholder arity mismatches
    # so container-taking functions cleanly fall back to Path B.
    has_container_arg = any(
        isinstance(x, (list, tuple, dict))
        for x in (*sample_args, *sample_kwargs.values())
    )
    ph_to_slot: dict[Any, int | str] = {}
    if not has_container_arg and len(placeholders) == pos_count + len(kw_keys):
        for p_i, ph in enumerate(placeholders):
            if p_i < pos_count:
                ph_to_slot[ph] = p_i
            elif p_i - pos_count < len(kw_keys):
                ph_to_slot[ph] = kw_keys[p_i - pos_count]

    def _slot_val(slot: int | str) -> Any:
        return sample_args[slot] if isinstance(slot, int) else sample_kwargs[slot]

    def _node_in_shapes(n: Any) -> list[tuple[int, ...]]:
        return [
            tuple(int(d) for d in a.meta["val"].shape)
            for a in n.args
            if hasattr(a, "meta") and torch is not None and isinstance(a.meta.get("val"), torch.Tensor)
        ]

    def _node_out_shape(n: Any) -> tuple[int, ...]:
        v = n.meta.get("val")
        return tuple(int(d) for d in v.shape) if (torch is not None and isinstance(v, torch.Tensor)) else ()

    def _op_name_of(n: Any) -> str:
        tstr = str(n.target)
        if "kcert_fx_dist" in tstr:
            return tstr.split(".")[-2] if tstr.endswith(".default") else tstr.split(".")[-1]
        return _normalize_aten_name(n.target)

    def _walk_to_ph(node: Any, allow_ops: frozenset[str]) -> Any | None:
        cur = node
        seen: set[int] = set()
        while cur is not None and id(cur) not in seen:
            seen.add(id(cur))
            if getattr(cur, "op", None) == "placeholder":
                return cur
            if getattr(cur, "op", None) != "call_function":
                return None
            op = _op_name_of(cur)
            if op not in allow_ops:
                return None
            if op == "copy_" and len(cur.args) >= 2:
                cur = cur.args[1]
            elif cur.args:
                cur = cur.args[0]
            else:
                return None
        return None

    def _reachable_phs(node: Any) -> set[Any]:
        out: set[Any] = set()
        stack: list[Any] = [node]
        seen: set[int] = set()
        while stack:
            cur = stack.pop()
            if not hasattr(cur, "op") or id(cur) in seen:
                continue
            seen.add(id(cur))
            if cur.op == "placeholder":
                out.add(cur)
                continue
            if cur.op == "call_function":
                for a in cur.args:
                    if hasattr(a, "op"):
                        stack.append(a)
                    elif isinstance(a, (list, tuple)):
                        for sub in a:
                            if hasattr(sub, "op"):
                                stack.append(sub)
        return out

    def _reachable_nodes(node: Any) -> set[Any]:
        out: set[Any] = set()
        stack: list[Any] = [node]
        while stack:
            cur = stack.pop()
            if not hasattr(cur, "op") or cur in out:
                continue
            out.add(cur)
            if cur.op == "call_function":
                for a in cur.args:
                    if hasattr(a, "op"):
                        stack.append(a)
                    elif isinstance(a, (list, tuple)):
                        for sub in a:
                            if hasattr(sub, "op"):
                                stack.append(sub)
        return out

    _IDENTITY_COPY_OPS = frozenset({"copy_", "clone", "contiguous", "detach", "alias"})
    _SHAPE_PRESERVING_VIEW_OPS = frozenset({"view", "reshape", "_unsafe_view"})

    def _is_exact_output_chain(
        out_node: Any,
        src_node: Any,
        expected_shape: tuple[int, ...],
        *,
        allow_dtype_cast: bool = False,
    ) -> bool:
        """Verify ``out_node`` derives from ``src_node`` solely via value- & shape-preserving identity/copy ops."""
        if not hasattr(out_node, "op") or _node_out_shape(out_node) != expected_shape:
            return False
        cur = out_node
        seen: set[int] = set()
        while cur is not None and id(cur) not in seen:
            if cur is src_node:
                return _node_out_shape(cur) == expected_shape
            seen.add(id(cur))
            if getattr(cur, "op", None) != "call_function":
                return False
            op = _op_name_of(cur)
            if op in _IDENTITY_COPY_OPS:
                cur = cur.args[1] if (op == "copy_" and len(cur.args) >= 2) else (cur.args[0] if cur.args else None)
            elif op in _SHAPE_PRESERVING_VIEW_OPS:
                if _node_out_shape(cur) != expected_shape:
                    return False
                cur = cur.args[0] if cur.args else None
            elif allow_dtype_cast and op in ("_to_copy", "to"):
                if _node_out_shape(cur) != expected_shape:
                    return False
                cur = cur.args[0] if cur.args else None
            else:
                return False
        return False

    def _is_all_gather_cat_chain(
        out_node: Any,
        d_node: Any,
        expected_shape: tuple[int, ...],
        expected_cat_dim: int,
    ) -> bool:
        """Verify ``out_node`` is exact identity/copy around ``cat([d_node[0], ..., d_node[ws-1]], dim=expected_cat_dim)``."""
        if not hasattr(out_node, "op") or _node_out_shape(out_node) != expected_shape:
            return False
        cur = out_node
        seen: set[int] = set()
        while cur is not None and id(cur) not in seen:
            seen.add(id(cur))
            if getattr(cur, "op", None) != "call_function":
                return False
            op = _op_name_of(cur)
            if op in _IDENTITY_COPY_OPS:
                cur = cur.args[1] if (op == "copy_" and len(cur.args) >= 2) else (cur.args[0] if cur.args else None)
            elif op in _SHAPE_PRESERVING_VIEW_OPS:
                if _node_out_shape(cur) != expected_shape:
                    return False
                cur = cur.args[0] if cur.args else None
            elif op in ("cat", "concat"):
                if _node_out_shape(cur) != expected_shape or not cur.args:
                    return False
                d_arg = cur.args[1] if len(cur.args) >= 2 else cur.kwargs.get("dim", 0)
                if not isinstance(d_arg, int) or isinstance(d_arg, bool):
                    return False
                norm_d = _norm_dim(int(d_arg), len(expected_shape))
                if norm_d != _norm_dim(expected_cat_dim, len(expected_shape)):
                    return False
                elems = cur.args[0]
                if not isinstance(elems, (list, tuple)) or len(elems) != world_size:
                    return False
                for r_idx, elem in enumerate(elems):
                    e_sh = _node_out_shape(elem)
                    e_cur = elem
                    e_seen: set[int] = set()
                    matched = False
                    while e_cur is not None and id(e_cur) not in e_seen:
                        e_seen.add(id(e_cur))
                        if getattr(e_cur, "op", None) != "call_function":
                            break
                        e_op = _op_name_of(e_cur)
                        if e_op in _IDENTITY_COPY_OPS:
                            e_cur = e_cur.args[1] if (e_op == "copy_" and len(e_cur.args) >= 2) else (e_cur.args[0] if e_cur.args else None)
                        elif e_op in _SHAPE_PRESERVING_VIEW_OPS:
                            if _node_out_shape(e_cur) != e_sh:
                                break
                            e_cur = e_cur.args[0] if e_cur.args else None
                        elif e_op == "select":
                            if (
                                len(e_cur.args) >= 3
                                and e_cur.args[0] is d_node
                                and e_cur.args[1] == 0
                                and e_cur.args[2] == r_idx
                            ):
                                matched = True
                            break
                        else:
                            break
                    if not matched:
                        return False
                return True
            else:
                return False
        return False

    all_op_names = [op for _, _, op in all_op_nodes]
    all_op_set = set(all_op_names)

    def _ops_subset(allowed: frozenset[str]) -> bool:
        return (not has_non_cf_op) and all_op_set.issubset(allowed)

    first_dist_idx = dist_nodes[0][0]
    pre_dist_ops = [op for idx, _, op in all_op_nodes if idx < first_dist_idx]
    post_last_dist_idx = dist_nodes[-1][0]
    pre_region_kind = detect_mode1_region_kind(pre_dist_ops, dtypes=tuple(all_dtypes))
    output_node = next((n for n in reversed(nodes) if n.op == "output"), None)
    if output_node is not None and output_node.args:
        raw_out_arg = output_node.args[0]
        output_items = list(raw_out_arg) if isinstance(raw_out_arg, (tuple, list)) else [raw_out_arg]
    else:
        output_items = []
    output_arity = len(output_items)

    admitted_mode = FusionMode.UNFUSED
    admitted_pipe = "PathBFallback"
    plan_params: dict[str, Any] = {}
    stages_override: list[GenericFusionStage] | None = None

    # 1. Mode 1: RoPE + AllGather (e.g., PKB #17_rope_allgather)
    if (
        pre_region_kind == RegionComputeKind.ROPE_PAIR
        and len(dist_nodes) == 2
        and all(op in ("all_gather", "all_gather_into_tensor") for _, _, op in dist_nodes)
        and output_arity == 2
        and _ops_subset(_LAYOUT_ALLOC_OPS | {"mul", "neg", "add", "_to_copy", "to", "expand", "broadcast_to"})
        and all_op_names.count("add") == 2
        and all_op_names.count("mul") in (4, 6)
        and all_op_names.count("neg") in (0, 2)
    ):
        # Trace exact (q, k, cos, sin) placeholders AND exact rotate_half([-x[..., D//2:], x[..., :D//2]])!
        add_nodes = [n for idx, n, op in all_op_nodes if op == "add" and idx < first_dist_idx]
        d0_in = dist_nodes[0][1].args[0] if dist_nodes[0][1].args else None
        d1_in = dist_nodes[1][1].args[0] if dist_nodes[1][1].args else None

        def _strip_layout(n: Any) -> Any:
            cur = n
            seen: set[int] = set()
            while cur is not None and id(cur) not in seen and getattr(cur, "op", None) == "call_function" and _op_name_of(cur) in ("clone", "contiguous", "view", "reshape", "copy_", "detach"):
                seen.add(id(cur))
                cur = cur.args[1] if _op_name_of(cur) == "copy_" and len(cur.args) >= 2 else cur.args[0]
            return cur

        def _strip_id_cast(n: Any) -> Any:
            cur = n
            seen: set[int] = set()
            while cur is not None and id(cur) not in seen and getattr(cur, "op", None) == "call_function" and _op_name_of(cur) in (_IDENTITY_COPY_OPS | {"_to_copy", "to"}):
                seen.add(id(cur))
                cur = cur.args[1] if (_op_name_of(cur) == "copy_" and len(cur.args) >= 2) else (cur.args[0] if cur.args else None)
            return cur

        _CS_BROADCAST_OPS = _IDENTITY_COPY_OPS | {
            "_to_copy", "to", "unsqueeze", "squeeze", "view", "reshape", "_unsafe_view", "expand", "broadcast_to",
        }

        def _rope_cs_shape_ok(cs_shape: Sequence[int], x_shape: Sequence[int]) -> bool:
            b_x, s_x, _h_x, d_x = (int(v) for v in x_shape)
            return tuple(int(v) for v in cs_shape) in {
                (s_x, d_x),
                (b_x, s_x, d_x),
                (1, s_x, d_x),
                (b_x, s_x, 1, d_x),
                (1, s_x, 1, d_x),
            }

        def _match_cs_arg(arg: Any, x_shape: tuple[int, int, int, int]) -> Any | None:
            cs_ph = _walk_to_ph(arg, _CS_BROADCAST_OPS)
            if cs_ph is None or cs_ph not in ph_to_slot:
                return None
            cs_t = _slot_val(ph_to_slot[cs_ph])
            if not isinstance(cs_t, torch.Tensor) or not _rope_cs_shape_ok(cs_t.shape, x_shape):
                return None
            arg_sh = _node_out_shape(arg)
            if not arg_sh or len(arg_sh) > 4:
                return None
            aligned = (1,) * (4 - len(arg_sh)) + arg_sh
            b_x, s_x, h_x, d_x = x_shape
            if aligned[0] not in (1, b_x) or aligned[1] != s_x or aligned[2] not in (1, h_x) or aligned[3] != d_x:
                return None
            return cs_ph

        def _is_half_slice(n: Any, x_ph: Any, half_idx: int, head_dim: int) -> bool:
            cur = _strip_id_cast(n)
            if getattr(cur, "op", None) != "call_function":
                return False
            op = _op_name_of(cur)
            half = head_dim // 2
            sh = _node_out_shape(cur)
            if len(sh) != 4 or sh[3] != half:
                return False
            if op == "slice":
                if not cur.args or _strip_id_cast(cur.args[0]) is not x_ph:
                    return False
                dim = cur.args[1] if len(cur.args) >= 2 else cur.kwargs.get("dim", 0)
                start = cur.args[2] if len(cur.args) >= 3 else cur.kwargs.get("start", None)
                end = cur.args[3] if len(cur.args) >= 4 else cur.kwargs.get("end", None)
                step = cur.args[4] if len(cur.args) >= 5 else cur.kwargs.get("step", 1)
                if not isinstance(dim, int) or isinstance(dim, bool) or _norm_dim(int(dim), 4) != 3:
                    return False
                if step not in (None, 1):
                    return False
                if half_idx == 0:
                    return start in (None, 0) and isinstance(end, int) and not isinstance(end, bool) and int(end) == half
                return (
                    isinstance(start, int) and not isinstance(start, bool) and int(start) == half
                    and (end is None or (isinstance(end, int) and not isinstance(end, bool) and int(end) >= head_dim))
                )
            if op == "narrow":
                if len(cur.args) < 4 or _strip_id_cast(cur.args[0]) is not x_ph:
                    return False
                dim, start, length = cur.args[1], cur.args[2], cur.args[3]
                if not all(isinstance(v, int) and not isinstance(v, bool) for v in (dim, start, length)):
                    return False
                return _norm_dim(int(dim), 4) == 3 and int(length) == half and int(start) == (0 if half_idx == 0 else half)
            if op == "getitem" and len(cur.args) >= 2 and cur.args[1] == half_idx:
                sp = cur.args[0]
                if getattr(sp, "op", None) != "call_function" or not sp.args:
                    return False
                sp_op = _op_name_of(sp)
                if sp_op not in ("chunk", "split", "split_with_sizes"):
                    return False
                if _strip_id_cast(sp.args[0]) is not x_ph:
                    return False
                dim = sp.args[2] if len(sp.args) >= 3 else sp.kwargs.get("dim", 0)
                if not isinstance(dim, int) or isinstance(dim, bool) or _norm_dim(int(dim), 4) != 3:
                    return False
                if sp_op == "chunk":
                    return len(sp.args) >= 2 and sp.args[1] == 2
                if sp_op == "split":
                    return len(sp.args) >= 2 and sp.args[1] == half
                return len(sp.args) >= 2 and isinstance(sp.args[1], (list, tuple)) and list(sp.args[1]) == [half, half]
            return False

        def _is_neg_hi_half(n: Any, x_ph: Any, head_dim: int) -> bool:
            cur = _strip_id_cast(n)
            if getattr(cur, "op", None) != "call_function":
                return False
            op = _op_name_of(cur)
            if op == "neg" and cur.args:
                return _is_half_slice(cur.args[0], x_ph, 1, head_dim)
            if op == "mul" and len(cur.args) >= 2:
                a0, a1 = cur.args[0], cur.args[1]
                if isinstance(a1, (int, float)) and not isinstance(a1, bool) and float(a1) == -1.0:
                    return _is_half_slice(a0, x_ph, 1, head_dim)
                if isinstance(a0, (int, float)) and not isinstance(a0, bool) and float(a0) == -1.0:
                    return _is_half_slice(a1, x_ph, 1, head_dim)
            return False

        def _is_rotate_half(n: Any, x_ph: Any, head_dim: int) -> bool:
            cur = _strip_id_cast(n)
            if getattr(cur, "op", None) != "call_function" or _op_name_of(cur) not in ("cat", "concat"):
                return False
            if not cur.args:
                return False
            d_arg = cur.args[1] if len(cur.args) >= 2 else cur.kwargs.get("dim", 0)
            if not isinstance(d_arg, int) or isinstance(d_arg, bool) or _norm_dim(int(d_arg), 4) != 3:
                return False
            elems = cur.args[0]
            if not isinstance(elems, (list, tuple)) or len(elems) != 2:
                return False
            return _is_neg_hi_half(elems[0], x_ph, head_dim) and _is_half_slice(elems[1], x_ph, 0, head_dim)

        q_add_n = _strip_layout(d0_in)
        k_add_n = _strip_layout(d1_in)
        if len(add_nodes) == 2 and q_add_n in add_nodes and k_add_n in add_nodes and q_add_n is not k_add_n:
            def _parse_rope_add(an: Any) -> tuple[Any | None, Any | None, Any | None]:
                if len(an.args) < 2:
                    return None, None, None
                m0, m1 = an.args[0], an.args[1]
                if not (getattr(m0, "op", None) == "call_function" and _op_name_of(m0) == "mul" and len(m0.args) >= 2):
                    return None, None, None
                if not (getattr(m1, "op", None) == "call_function" and _op_name_of(m1) == "mul" and len(m1.args) >= 2):
                    return None, None, None
                for direct_m, rot_m in ((m0, m1), (m1, m0)):
                    for xa, ca in ((direct_m.args[0], direct_m.args[1]), (direct_m.args[1], direct_m.args[0])):
                        x_ph = _strip_id_cast(xa)
                        if getattr(x_ph, "op", None) != "placeholder" or x_ph not in ph_to_slot:
                            continue
                        x_t = _slot_val(ph_to_slot[x_ph])
                        if not isinstance(x_t, torch.Tensor) or x_t.dim() != 4:
                            continue
                        x_shape = (int(x_t.shape[0]), int(x_t.shape[1]), int(x_t.shape[2]), int(x_t.shape[3]))
                        if x_shape[3] < 2 or x_shape[3] % 2 != 0:
                            continue
                        cos_ph = _match_cs_arg(ca, x_shape)
                        if cos_ph is None or cos_ph is x_ph:
                            continue
                        for ra, sa in ((rot_m.args[0], rot_m.args[1]), (rot_m.args[1], rot_m.args[0])):
                            sin_ph = _match_cs_arg(sa, x_shape)
                            if sin_ph is not None and sin_ph is not x_ph and _is_rotate_half(ra, x_ph, x_shape[3]):
                                return x_ph, cos_ph, sin_ph
                return None, None, None

            q_ph, cos_ph0, sin_ph0 = _parse_rope_add(q_add_n)
            k_ph, cos_ph1, sin_ph1 = _parse_rope_add(k_add_n)
            if (
                q_ph is not None and k_ph is not None and cos_ph0 is not None and sin_ph0 is not None
                and q_ph is not k_ph and cos_ph0 is not sin_ph0
                and len({q_ph, k_ph, cos_ph0, sin_ph0}) == 4
                and cos_ph0 is cos_ph1 and sin_ph0 is sin_ph1
                and all(p in ph_to_slot for p in (q_ph, k_ph, cos_ph0, sin_ph0))
            ):
                q_slot, k_slot = ph_to_slot[q_ph], ph_to_slot[k_ph]
                cos_slot, sin_slot = ph_to_slot[cos_ph0], ph_to_slot[sin_ph0]
                q_a, k_a = _slot_val(q_slot), _slot_val(k_slot)
                cos_a, sin_a = _slot_val(cos_slot), _slot_val(sin_slot)
                if (
                    isinstance(q_a, torch.Tensor) and isinstance(k_a, torch.Tensor)
                    and isinstance(cos_a, torch.Tensor) and isinstance(sin_a, torch.Tensor)
                    and q_a.dim() == 4
                    and k_a.dim() == 4
                    and int(q_a.shape[-1]) >= 2
                    and int(q_a.shape[-1]) % 2 == 0
                    and int(k_a.shape[-1]) >= 2
                    and int(k_a.shape[-1]) % 2 == 0
                    and q_a.dtype == k_a.dtype
                    and _is_float_mode1_dtype(q_a.dtype)
                    and _rope_cs_shape_ok(cos_a.shape, q_a.shape)
                    and _rope_cs_shape_ok(sin_a.shape, q_a.shape)
                    and _rope_cs_shape_ok(cos_a.shape, k_a.shape)
                    and _rope_cs_shape_ok(sin_a.shape, k_a.shape)
                ):
                    exp_q_sh = (int(q_a.shape[0]), world_size * int(q_a.shape[1]), int(q_a.shape[2]), int(q_a.shape[3]))
                    exp_k_sh = (int(k_a.shape[0]), world_size * int(k_a.shape[1]), int(k_a.shape[2]), int(k_a.shape[3]))
                    out0_ok = (
                        _is_all_gather_cat_chain(output_items[0], dist_nodes[0][1], exp_q_sh, expected_cat_dim=1)
                        if dist_nodes[0][2] == "all_gather"
                        else _is_exact_output_chain(output_items[0], dist_nodes[0][1], exp_q_sh)
                    )
                    out1_ok = (
                        _is_all_gather_cat_chain(output_items[1], dist_nodes[1][1], exp_k_sh, expected_cat_dim=1)
                        if dist_nodes[1][2] == "all_gather"
                        else _is_exact_output_chain(output_items[1], dist_nodes[1][1], exp_k_sh)
                    )
                    post_ops_only_allowed = all(
                        op in (_IDENTITY_COPY_OPS | _SHAPE_PRESERVING_VIEW_OPS | {"select", "cat", "concat", "empty", "empty_like", "new_empty"})
                        for idx, _, op in all_op_nodes
                        if idx > first_dist_idx
                    )
                    if out0_ok and out1_ok and post_ops_only_allowed:
                        dec = FusionSoundnessDecision(
                            admitted=True,
                            pipe_kind="FgsProducerPipe",
                            mode=FusionMode.MODE1_IN_KERNEL,
                            axis=1,
                            axis_spec=AxisSpec(AxisRole.INDEPENDENT, reason="rope_seq_axis"),
                            region_kind=RegionComputeKind.ROPE_PAIR,
                            reason="producer_pipe (rope_pair |> all_gather) dim=1 is AxisIndependent",
                        )
                        decisions.append(dec)
                        admitted_mode = FusionMode.MODE1_IN_KERNEL
                        admitted_pipe = "FgsProducerPipe"
                        plan_params.update(
                            {
                                "pattern": "rope_allgather",
                                "collective": dist_nodes[0][2],
                                "dim": 1,
                                "arg_slots": {"q": q_slot, "k": k_slot, "cos": cos_slot, "sin": sin_slot},
                            }
                        )
                        stages_override = [
                            GenericFusionStage(
                                id=f"c_{first_dist_idx}_rope_pair",
                                kind="GsCompute",
                                op="rope_pair",
                                axis_roles=(
                                    AxisSpec(AxisRole.INDEPENDENT, reason="rope_batch"),
                                    AxisSpec(AxisRole.INDEPENDENT, reason="rope_seq"),
                                    AxisSpec(AxisRole.INDEPENDENT, reason="rope_head"),
                                    AxisSpec(AxisRole.COUPLED, reason="rope_half_pair_dim"),
                                ),
                                region_kind=RegionComputeKind.ROPE_PAIR,
                                mode=FusionMode.MODE1_IN_KERNEL,
                            ),
                            GenericFusionStage(
                                id=f"d_{first_dist_idx}_{dist_nodes[0][2]}",
                                kind="GsCollective",
                                op=dist_nodes[0][2],
                                fusion_dim=1,
                                reduce_op="sum",
                            ),
                        ]

    # 2. Mode 1: Fused Adam + AllGather (e.g., PKB #43_fused_adam_grad_unshard_allgather)
    _ADAM_ALLOWED_OPS = _LAYOUT_ALLOC_OPS | {
        "mul", "mul_", "add", "add_", "sub", "sub_", "div", "div_", "true_divide",
        "addcmul", "addcmul_", "addcdiv", "addcdiv_", "sqrt", "rsqrt", "pow", "square", "neg",
        "_to_copy", "to",
    }
    if (
        admitted_pipe == "PathBFallback"
        and pre_region_kind == RegionComputeKind.FUSED_ADAM_STEP
        and len(dist_nodes) == 1
        and dist_nodes[0][2] in ("all_gather_into_tensor", "all_gather")
        and output_arity == 1
        and _ops_subset(_ADAM_ALLOWED_OPS)
    ):
        # Trace the weight update node feeding all_gather
        d_in = dist_nodes[0][1].args[0] if dist_nodes[0][1].args else None
        cur_u = d_in
        while getattr(cur_u, "op", None) == "call_function" and _op_name_of(cur_u) in ("clone", "contiguous", "view", "reshape", "detach", "alias", "_to_copy", "to"):
            cur_u = cur_u.args[0]
        u_op = _op_name_of(cur_u) if getattr(cur_u, "op", None) == "call_function" else ""
        sqrt_nodes = [n for idx, n, op in all_op_nodes if idx < first_dist_idx and op in ("sqrt", "rsqrt")]

        if (
            u_op in ("add", "add_", "sub", "sub_", "addcdiv", "addcdiv_")
            and len(sqrt_nodes) == 1
            and _op_name_of(sqrt_nodes[0]) == "sqrt"
        ):
            sqrt_n = sqrt_nodes[0]
            w_base = cur_u.args[0] if cur_u.args else None
            w_ph = _walk_to_ph(w_base, frozenset({"clone", "contiguous", "detach", "alias", "_to_copy", "to"}))
            # Soundness check for NO weight decay: w_ph (and any clone/view of w_ph) must ONLY feed cur_u!
            w_chain_nodes: set[Any] = set()
            if w_ph is not None:
                w_chain_nodes.add(w_ph)
                for _, n, op in all_op_nodes:
                    if op in ("clone", "contiguous", "detach", "alias", "_to_copy", "to") and n.args and n.args[0] in w_chain_nodes:
                        w_chain_nodes.add(n)
            w_arith_users: list[Any] = []
            for _, n, op in all_op_nodes:
                if n in w_chain_nodes or op in ("empty", "empty_like", "new_empty"):
                    continue
                if any((a in w_chain_nodes) for a in n.args if hasattr(a, "op")):
                    w_arith_users.append(n)

            # Identify g_ph, m_ph, v_ph from the graph topology
            v_branch_phs = _reachable_phs(sqrt_n)
            step_rhs = cur_u.args[1] if len(cur_u.args) >= 2 else None
            m_branch_phs: set[Any] = set()
            adam_div_node: Any | None = None
            denom_node: Any | None = None
            if u_op in ("addcdiv", "addcdiv_") and len(cur_u.args) >= 3:
                m_branch_phs = _reachable_phs(cur_u.args[1])
                denom_node = cur_u.args[2]
            elif step_rhs is not None:
                div_nodes = [
                    n for n in _reachable_nodes(step_rhs)
                    if getattr(n, "op", None) == "call_function"
                    and _op_name_of(n) in ("div", "true_divide")
                    and sqrt_n in _reachable_nodes(n.args[1])
                ]
                if len(div_nodes) == 1:
                    adam_div_node = div_nodes[0]
                    m_branch_phs = _reachable_phs(adam_div_node.args[0])
                    denom_node = adam_div_node.args[1]

            def _peel_scalar_scale(node: Any, stop_node: Any | None = None) -> tuple[Any | None, float | None]:
                """Peel identity/copy/cast/neg/scalar-mul/scalar-div ops, returning ``(base_node, factor)``."""
                factor = 1.0
                cur = node
                seen: set[int] = set()
                while cur is not None and id(cur) not in seen:
                    if stop_node is not None and cur is stop_node:
                        return cur, factor
                    seen.add(id(cur))
                    if getattr(cur, "op", None) != "call_function":
                        return (cur, factor) if stop_node is None else (None, None)
                    op = _op_name_of(cur)
                    if op in ("clone", "contiguous", "detach", "alias", "_to_copy", "to", "view", "reshape"):
                        cur = cur.args[0] if cur.args else None
                    elif op == "neg":
                        factor = -factor
                        cur = cur.args[0] if cur.args else None
                    elif op in ("mul", "mul_"):
                        if len(cur.args) < 2:
                            return None, None
                        a0, a1 = cur.args[0], cur.args[1]
                        if isinstance(a1, (int, float)) and not isinstance(a1, bool):
                            if float(a1) == 0.0:
                                return None, None
                            factor *= float(a1)
                            cur = a0
                        elif isinstance(a0, (int, float)) and not isinstance(a0, bool):
                            if float(a0) == 0.0:
                                return None, None
                            factor *= float(a0)
                            cur = a1
                        else:
                            return (cur, factor) if stop_node is None else (None, None)
                    elif op in ("div", "div_", "true_divide"):
                        if len(cur.args) < 2:
                            return None, None
                        a0, a1 = cur.args[0], cur.args[1]
                        if isinstance(a1, (int, float)) and not isinstance(a1, bool):
                            if float(a1) == 0.0:
                                return None, None
                            factor /= float(a1)
                            cur = a0
                        else:
                            return (cur, factor) if stop_node is None else (None, None)
                    else:
                        return (cur, factor) if stop_node is None else (None, None)
                return None, None

            shared_gv = v_branch_phs & m_branch_phs
            v_only = v_branch_phs - shared_gv
            m_only = m_branch_phs - shared_gv

            if (
                denom_node is not None
                and w_ph is not None
                and len(w_arith_users) == 1
                and w_arith_users[0] is cur_u
                and len(shared_gv) == 1
                and len(v_only) == 1
                and len(m_only) == 1
            ):
                g_ph = next(iter(shared_gv))
                v_ph = next(iter(v_only))
                m_ph = next(iter(m_only))
                if len({g_ph, w_ph, m_ph, v_ph}) == 4 and all(p in ph_to_slot for p in (g_ph, w_ph, m_ph, v_ph)):
                    g_slot, w_slot, m_slot, v_slot = (
                        ph_to_slot[g_ph], ph_to_slot[w_ph], ph_to_slot[m_ph], ph_to_slot[v_ph]
                    )
                    g_a, w_a, m_a, v_a = _slot_val(g_slot), _slot_val(w_slot), _slot_val(m_slot), _slot_val(v_slot)

                    exp_adam_sh = (
                        (world_size * int(w_a.shape[0]), *(int(d) for d in w_a.shape[1:]))
                        if (isinstance(w_a, torch.Tensor) and w_a.dim() >= 1)
                        else ()
                    )
                    adam_post_ok = (
                        bool(exp_adam_sh)
                        and (
                            _is_exact_output_chain(output_items[0], dist_nodes[0][1], exp_adam_sh)
                            if dist_nodes[0][2] == "all_gather_into_tensor"
                            else _is_all_gather_cat_chain(output_items[0], dist_nodes[0][1], exp_adam_sh, expected_cat_dim=0)
                        )
                    )

                    # Exact in-place mutation check: True ONLY when in-place ops mutate un-cloned placeholders!
                    _INPLACE_OPS = frozenset({"mul_", "add_", "sub_", "div_", "addcmul_", "addcdiv_", "copy_"})

                    def _ph_mutated_inplace(ph: Any) -> bool:
                        alias_set: set[Any] = {ph}
                        mutated = False
                        for _, n, op in all_op_nodes:
                            if not n.args:
                                continue
                            a0 = n.args[0]
                            if a0 in alias_set:
                                if op in _INPLACE_OPS:
                                    mutated = True
                                    alias_set.add(n)
                                elif op in ("view", "reshape", "detach", "alias"):
                                    alias_set.add(n)
                        return mutated

                    m_mut = _ph_mutated_inplace(m_ph)
                    v_mut = _ph_mutated_inplace(v_ph)
                    w_mut = _ph_mutated_inplace(w_ph)
                    mutation_consistent = adam_post_ok and (m_mut == v_mut == w_mut)

                    # P1-6: Resolve scalar slots ONLY by explicit parameter name (NEVER guess by position!)
                    scalar_slots: dict[str, int | str] = {}
                    if fn is not None:
                        try:
                            sig = inspect.signature(fn)
                            for p_idx, (pname, param) in enumerate(sig.parameters.items()):
                                if pname in ("lr", "beta1", "beta2", "eps", "step"):
                                    if param.kind in (
                                        inspect.Parameter.POSITIONAL_ONLY,
                                        inspect.Parameter.POSITIONAL_OR_KEYWORD,
                                    ) and p_idx < pos_count:
                                        scalar_slots[pname] = p_idx
                                    elif pname in sample_kwargs:
                                        scalar_slots[pname] = pname
                        except (ValueError, TypeError):
                            pass
                    if len(scalar_slots) < 5:
                        for nm in ("lr", "beta1", "beta2", "eps", "step"):
                            if nm not in scalar_slots and nm in sample_kwargs:
                                scalar_slots[nm] = nm

                    # Verify exact Adam equations: eps OUTSIDE sqrt, bias correction (1 - beta**step),
                    # exact beta1/beta2 EMA formulas, and descent step (-lr)!
                    adam_math_ok = False
                    if len(scalar_slots) == 5:
                        lr_v = _slot_val(scalar_slots["lr"])
                        b1_v = _slot_val(scalar_slots["beta1"])
                        b2_v = _slot_val(scalar_slots["beta2"])
                        eps_v = _slot_val(scalar_slots["eps"])
                        step_v = _slot_val(scalar_slots["step"])
                        scalars_valid = (
                            isinstance(lr_v, (int, float)) and not isinstance(lr_v, bool) and float(lr_v) > 0.0
                            and isinstance(b1_v, (int, float)) and not isinstance(b1_v, bool) and 0.0 <= float(b1_v) < 1.0
                            and isinstance(b2_v, (int, float)) and not isinstance(b2_v, bool) and 0.0 <= float(b2_v) < 1.0
                            and isinstance(eps_v, (int, float)) and not isinstance(eps_v, bool) and float(eps_v) >= 0.0
                            and isinstance(step_v, int) and not isinstance(step_v, bool) and int(step_v) >= 1
                        )
                        if scalars_valid:
                            lr_f, b1_f, b2_f, eps_f, step_i = (
                                float(lr_v), float(b1_v), float(b2_v), float(eps_v), int(step_v)
                            )
                            bc1_f = 1.0 - math.pow(b1_f, step_i)
                            bc2_f = 1.0 - math.pow(b2_f, step_i)

                            # 1. Verify eps is added OUTSIDE sqrt: denom = add(scale * sqrt(pre_scale * v_ema), eps)
                            d_cur = denom_node
                            while getattr(d_cur, "op", None) == "call_function" and _op_name_of(d_cur) in (
                                "clone", "contiguous", "detach", "alias", "_to_copy", "to", "view", "reshape"
                            ):
                                d_cur = d_cur.args[0] if d_cur.args else None
                            denom_ok = False
                            v_ema_node: Any | None = None
                            if getattr(d_cur, "op", None) == "call_function" and _op_name_of(d_cur) in ("add", "add_") and len(d_cur.args) >= 2:
                                d_alpha = d_cur.kwargs.get("alpha", 1.0)
                                if isinstance(d_alpha, (int, float)) and not isinstance(d_alpha, bool):
                                    da0, da1 = d_cur.args[0], d_cur.args[1]
                                    sqrt_term: Any | None = None
                                    eps_term: float | None = None
                                    if isinstance(da1, (int, float)) and not isinstance(da1, bool):
                                        sqrt_term, eps_term = da0, float(da1) * float(d_alpha)
                                    elif isinstance(da0, (int, float)) and not isinstance(da0, bool) and float(d_alpha) == 1.0:
                                        sqrt_term, eps_term = da1, float(da0)
                                    if (
                                        sqrt_term is not None
                                        and eps_term is not None
                                        and math.isclose(eps_term, eps_f, rel_tol=1e-5, abs_tol=1e-12)
                                    ):
                                        post_base, post_scale = _peel_scalar_scale(sqrt_term, stop_node=sqrt_n)
                                        pre_base, pre_scale = _peel_scalar_scale(sqrt_n.args[0])
                                        if (
                                            post_base is sqrt_n
                                            and post_scale is not None and post_scale > 0.0
                                            and pre_base is not None
                                            and pre_scale is not None and pre_scale > 0.0
                                            and bc2_f > 0.0
                                            and math.isclose(
                                                post_scale * math.sqrt(pre_scale),
                                                1.0 / math.sqrt(bc2_f),
                                                rel_tol=1e-5,
                                                abs_tol=1e-7,
                                            )
                                        ):
                                            denom_ok = True
                                            v_ema_node = pre_base

                            # 2. Verify v_ema_node == v * beta2 + (g * g) * (1 - beta2) (NO +eps inside sqrt!)
                            def _is_g_sq(n: Any) -> bool:
                                base_n, sc = _peel_scalar_scale(n)
                                if base_n is None or sc is None or not math.isclose(sc, 1.0, rel_tol=1e-5, abs_tol=1e-9):
                                    return False
                                if getattr(base_n, "op", None) != "call_function":
                                    return False
                                bop = _op_name_of(base_n)
                                if bop == "mul" and len(base_n.args) >= 2:
                                    b0, s0 = _peel_scalar_scale(base_n.args[0])
                                    b1, s1 = _peel_scalar_scale(base_n.args[1])
                                    return b0 is g_ph and b1 is g_ph and s0 is not None and s1 is not None and math.isclose(s0 * s1, 1.0, rel_tol=1e-5, abs_tol=1e-9)
                                if bop == "square" and base_n.args:
                                    b0, s0 = _peel_scalar_scale(base_n.args[0])
                                    return b0 is g_ph and s0 is not None and math.isclose(s0, 1.0, rel_tol=1e-5, abs_tol=1e-9)
                                if bop == "pow" and len(base_n.args) >= 2 and isinstance(base_n.args[1], (int, float)) and not isinstance(base_n.args[1], bool) and float(base_n.args[1]) == 2.0:
                                    b0, s0 = _peel_scalar_scale(base_n.args[0])
                                    return b0 is g_ph and s0 is not None and math.isclose(s0, 1.0, rel_tol=1e-5, abs_tol=1e-9)
                                return False

                            v_ema_ok = False
                            if denom_ok and getattr(v_ema_node, "op", None) == "call_function":
                                vop = _op_name_of(v_ema_node)
                                if vop in ("addcmul", "addcmul_") and len(v_ema_node.args) >= 3:
                                    val_kw = v_ema_node.kwargs.get("value", 1.0)
                                    vb, vs = _peel_scalar_scale(v_ema_node.args[0])
                                    g0b, g0s = _peel_scalar_scale(v_ema_node.args[1])
                                    g1b, g1s = _peel_scalar_scale(v_ema_node.args[2])
                                    if (
                                        isinstance(val_kw, (int, float)) and not isinstance(val_kw, bool)
                                        and vb is v_ph and vs is not None and math.isclose(vs, b2_f, rel_tol=1e-5, abs_tol=1e-7)
                                        and g0b is g_ph and g1b is g_ph and g0s is not None and g1s is not None
                                        and math.isclose(float(val_kw) * g0s * g1s, 1.0 - b2_f, rel_tol=1e-5, abs_tol=1e-7)
                                    ):
                                        v_ema_ok = True
                                elif vop in ("add", "add_") and len(v_ema_node.args) >= 2:
                                    a_kw = v_ema_node.kwargs.get("alpha", 1.0)
                                    if isinstance(a_kw, (int, float)) and not isinstance(a_kw, bool):
                                        va0, va1 = v_ema_node.args[0], v_ema_node.args[1]
                                        for v_cand, g_cand, v_alpha, g_alpha in (
                                            (va0, va1, 1.0, float(a_kw)),
                                            (va1, va0, float(a_kw), 1.0),
                                        ):
                                            vb, vs = _peel_scalar_scale(v_cand)
                                            gb, gs = _peel_scalar_scale(g_cand)
                                            if (
                                                vb is v_ph and vs is not None
                                                and math.isclose(vs * v_alpha, b2_f, rel_tol=1e-5, abs_tol=1e-7)
                                                and gb is not None and gs is not None
                                                and _is_g_sq(gb)
                                                and math.isclose(gs * g_alpha, 1.0 - b2_f, rel_tol=1e-5, abs_tol=1e-7)
                                            ):
                                                v_ema_ok = True
                                                break

                            # 3. Verify descent step + m bias correction (-lr / bc1) and m_ema == m*beta1 + g*(1-beta1)
                            m_ema_node: Any | None = None
                            total_m_scale: float | None = None
                            if v_ema_ok:
                                if u_op in ("addcdiv", "addcdiv_") and len(cur_u.args) >= 3:
                                    val_kw = cur_u.kwargs.get("value", 1.0)
                                    if isinstance(val_kw, (int, float)) and not isinstance(val_kw, bool):
                                        mb, ms = _peel_scalar_scale(cur_u.args[1])
                                        if mb is not None and ms is not None:
                                            m_ema_node = mb
                                            total_m_scale = float(val_kw) * ms
                                elif adam_div_node is not None and step_rhs is not None:
                                    alpha_kw = cur_u.kwargs.get("alpha", 1.0)
                                    if isinstance(alpha_kw, (int, float)) and not isinstance(alpha_kw, bool):
                                        base_s = -1.0 if u_op in ("sub", "sub_") else 1.0
                                        st_b, st_s = _peel_scalar_scale(step_rhs, stop_node=adam_div_node)
                                        mb, ms = _peel_scalar_scale(adam_div_node.args[0])
                                        if st_b is adam_div_node and st_s is not None and mb is not None and ms is not None:
                                            m_ema_node = mb
                                            total_m_scale = base_s * float(alpha_kw) * st_s * ms

                            m_ema_ok = False
                            if (
                                m_ema_node is not None
                                and total_m_scale is not None
                                and bc1_f > 0.0
                                and math.isclose(total_m_scale, -lr_f / bc1_f, rel_tol=1e-5, abs_tol=1e-9)
                                and getattr(m_ema_node, "op", None) == "call_function"
                                and _op_name_of(m_ema_node) in ("add", "add_")
                                and len(m_ema_node.args) >= 2
                            ):
                                ma_kw = m_ema_node.kwargs.get("alpha", 1.0)
                                if isinstance(ma_kw, (int, float)) and not isinstance(ma_kw, bool):
                                    ma0, ma1 = m_ema_node.args[0], m_ema_node.args[1]
                                    for m_cand, g_cand, m_alpha, g_alpha in (
                                        (ma0, ma1, 1.0, float(ma_kw)),
                                        (ma1, ma0, float(ma_kw), 1.0),
                                    ):
                                        mb, ms = _peel_scalar_scale(m_cand)
                                        gb, gs = _peel_scalar_scale(g_cand)
                                        if (
                                            mb is m_ph and ms is not None
                                            and math.isclose(ms * m_alpha, b1_f, rel_tol=1e-5, abs_tol=1e-7)
                                            and gb is g_ph and gs is not None
                                            and math.isclose(gs * g_alpha, 1.0 - b1_f, rel_tol=1e-5, abs_tol=1e-7)
                                        ):
                                            m_ema_ok = True
                                            break
                            adam_math_ok = denom_ok and v_ema_ok and m_ema_ok

                    if (
                        mutation_consistent
                        and adam_math_ok
                        and len(scalar_slots) == 5
                        and isinstance(g_a, torch.Tensor)
                        and isinstance(w_a, torch.Tensor)
                        and isinstance(m_a, torch.Tensor)
                        and isinstance(v_a, torch.Tensor)
                        and g_a.shape == w_a.shape == m_a.shape == v_a.shape
                        and g_a.dtype == w_a.dtype == m_a.dtype == v_a.dtype
                        and _is_float_mode1_dtype(w_a.dtype)
                    ):
                        mutate_state = bool(w_mut)
                        dec = FusionSoundnessDecision(
                            admitted=True,
                            pipe_kind="FgsProducerPipe",
                            mode=FusionMode.MODE1_IN_KERNEL,
                            axis=0,
                            axis_spec=AxisSpec(AxisRole.INDEPENDENT, reason="adam_elem_axis"),
                            region_kind=RegionComputeKind.FUSED_ADAM_STEP,
                            reason="producer_pipe (fused_adam_step |> all_gather) dim=0 is AxisIndependent",
                        )
                        decisions.append(dec)
                        admitted_mode = FusionMode.MODE1_IN_KERNEL
                        admitted_pipe = "FgsProducerPipe"
                        plan_params.update(
                            {
                                "pattern": "adam_allgather",
                                "collective": dist_nodes[0][2],
                                "dim": 0,
                                "mutate_state": mutate_state,
                                "arg_slots": {
                                    "grad": g_slot,
                                    "master": w_slot,
                                    "exp_avg": m_slot,
                                    "exp_avg_sq": v_slot,
                                    **scalar_slots,
                                },
                            }
                        )
                        stages_override = [
                            GenericFusionStage(
                                id=f"c_{first_dist_idx}_fused_adam_step",
                                kind="GsCompute",
                                op="fused_adam_step",
                                axis_roles=(AxisSpec(AxisRole.INDEPENDENT, reason="adam_elem_axis"),),
                                region_kind=RegionComputeKind.FUSED_ADAM_STEP,
                                mode=FusionMode.MODE1_IN_KERNEL,
                            ),
                            GenericFusionStage(
                                id=f"d_{first_dist_idx}_{dist_nodes[0][2]}",
                                kind="GsCollective",
                                op=dist_nodes[0][2],
                                fusion_dim=0,
                                reduce_op="sum",
                            ),
                        ]

    # 3. Mode 1: Pure-PyTorch Block FP8 Dequant + AllToAll
    _FP8_A2A_ALLOWED_OPS = _LAYOUT_ALLOC_OPS | {
        "_to_copy", "to", "mul", "repeat_interleave", "expand", "broadcast_to",
    }
    if (
        admitted_pipe == "PathBFallback"
        and pre_region_kind == RegionComputeKind.BLOCK_FP8_DEQUANT
        and len(dist_nodes) == 1
        and dist_nodes[0][2] == "all_to_all_single"
        and output_arity == 1
        and "float8_e5m2" not in all_dtypes
        and _ops_subset(_FP8_A2A_ALLOWED_OPS)
        and all_op_names.count("mul") == 1
        and dist_nodes[0][1] in _reachable_nodes(output_items[0])
    ):
        mul_node = next(n for _, n, op in all_op_nodes if op == "mul")
        mul_phs = list(_reachable_phs(mul_node))
        if len(mul_phs) == 2 and all(p in ph_to_slot for p in mul_phs) and len(mul_node.args) >= 2:
            s0, s1 = ph_to_slot[mul_phs[0]], ph_to_slot[mul_phs[1]]
            t0, t1 = _slot_val(s0), _slot_val(s1)
            # P0-2: Pure-PyTorch Pattern 3 MUST require actual torch.float8_e4m3fn (NEVER raw uint8!)
            if isinstance(t0, torch.Tensor) and isinstance(t1, torch.Tensor):
                if _is_fp8_e4m3fn_dtype(t0.dtype) and t1.dtype == torch.float32:
                    y_ph, s_ph = mul_phs[0], mul_phs[1]
                    y_slot, s_slot, local_y, local_s = s0, s1, t0, t1
                elif _is_fp8_e4m3fn_dtype(t1.dtype) and t0.dtype == torch.float32:
                    y_ph, s_ph = mul_phs[1], mul_phs[0]
                    y_slot, s_slot, local_y, local_s = s1, s0, t1, t0
                else:
                    y_ph = s_ph = y_slot = s_slot = local_y = local_s = None
            else:
                y_ph = s_ph = y_slot = s_slot = local_y = local_s = None

            if local_y is not None and local_s is not None:
                bs_slot: int | str | None = None
                if len(sample_args) >= 3 and isinstance(sample_args[2], int) and not isinstance(sample_args[2], bool):
                    bs = int(sample_args[2])
                    bs_slot = 2
                elif "block_size" in sample_kwargs and isinstance(sample_kwargs["block_size"], int) and not isinstance(sample_kwargs["block_size"], bool):
                    bs = int(sample_kwargs["block_size"])
                    bs_slot = "block_size"
                else:
                    bs = int(_extract_fn_default_arg(fn, "block_size", 128)) if fn is not None else 128
                out_val = output_items[0].meta.get("val") if hasattr(output_items[0], "meta") else None
                dist_val = dist_nodes[0][1].meta.get("val")
                ref_val = out_val if (torch is not None and isinstance(out_val, torch.Tensor)) else dist_val
                out_dt_str = (
                    str(ref_val.dtype).replace("torch.", "")
                    if (torch is not None and isinstance(ref_val, torch.Tensor))
                    else "float32"
                )
                num_el = int(local_y.numel())
                chunk_el = num_el // world_size if world_size > 0 else 0
                exp_fp8_a2a_sh = tuple(int(d) for d in local_y.shape)
                post_ops_ok = _is_exact_output_chain(
                    output_items[0], dist_nodes[0][1], exp_fp8_a2a_sh, allow_dtype_cast=True
                )

                # P0-2: Verify exact flat block-size `bs` scale mapping:
                # 1) y operand preserves flat linear order from y_ph
                # 2) s operand broadcasts/repeats s_ph[i // bs] onto every flat element i
                # 3) mul_node -> dist_node preserves flat linear order into exp_fp8_a2a_sh
                _ORDER_PRESERVING_OPS = _IDENTITY_COPY_OPS | _SHAPE_PRESERVING_VIEW_OPS | {
                    "_to_copy", "to", "unsqueeze", "squeeze",
                }

                def _is_order_preserving_chain(node: Any, src: Any, expected_numel: int) -> bool:
                    cur = node
                    seen: set[int] = set()
                    while cur is not None and id(cur) not in seen:
                        sh = _node_out_shape(cur)
                        if math.prod(sh) != expected_numel:
                            return False
                        if cur is src:
                            return True
                        seen.add(id(cur))
                        if getattr(cur, "op", None) != "call_function":
                            return False
                        op = _op_name_of(cur)
                        if op not in _ORDER_PRESERVING_OPS:
                            return False
                        cur = cur.args[1] if (op == "copy_" and len(cur.args) >= 2) else (cur.args[0] if cur.args else None)
                    return False

                def _suffix_broadcast_ok(pre_sh: tuple[int, ...], tgt_sh: tuple[int, ...], n_s: int, block_sz: int) -> bool:
                    if math.prod(pre_sh) != n_s or math.prod(tgt_sh) != n_s * block_sz:
                        return False
                    if len(pre_sh) > len(tgt_sh):
                        return False
                    aligned = (1,) * (len(tgt_sh) - len(pre_sh)) + pre_sh
                    # Find a split point k where tgt_sh[:k] matches aligned[:k] (product n_s)
                    # and aligned[k:] are all 1s (product of tgt_sh[k:] == block_sz).
                    for k in range(len(tgt_sh) + 1):
                        if math.prod(tgt_sh[:k]) == n_s and math.prod(tgt_sh[k:]) == block_sz:
                            if all(aligned[j] == tgt_sh[j] for j in range(k)) and all(aligned[j] == 1 for j in range(k, len(tgt_sh))):
                                return True
                    return False

                def _verify_fp8_block_scale_structure() -> bool:
                    if num_el == 0:
                        return int(local_s.numel()) == 0
                    if bs <= 0 or num_el % bs != 0 or int(local_s.numel()) * bs != num_el:
                        return False
                    n_s = int(local_s.numel())
                    a0, a1 = mul_node.args[0], mul_node.args[1]
                    if _is_order_preserving_chain(a0, y_ph, num_el):
                        y_arg, s_arg = a0, a1
                    elif _is_order_preserving_chain(a1, y_ph, num_el):
                        y_arg, s_arg = a1, a0
                    else:
                        return False
                    m_sh = _node_out_shape(mul_node)
                    if math.prod(m_sh) != num_el:
                        return False
                    d_in_node = dist_nodes[0][1].args[0] if dist_nodes[0][1].args else None
                    if not (
                        _node_out_shape(d_in_node) == exp_fp8_a2a_sh
                        and _is_order_preserving_chain(d_in_node, mul_node, num_el)
                    ):
                        return False
                    # Walk s_arg back to s_ph recording any expand/broadcast_to/repeat_interleave
                    chain: list[Any] = []
                    cur = s_arg
                    seen: set[int] = set()
                    while cur is not None and id(cur) not in seen and cur is not s_ph:
                        seen.add(id(cur))
                        if getattr(cur, "op", None) != "call_function":
                            return False
                        op = _op_name_of(cur)
                        if op not in (_ORDER_PRESERVING_OPS | {"expand", "broadcast_to", "repeat_interleave"}):
                            return False
                        chain.append(cur)
                        cur = cur.args[1] if (op == "copy_" and len(cur.args) >= 2) else (cur.args[0] if cur.args else None)
                    if cur is not s_ph:
                        return False
                    chain.reverse()  # from s_ph -> s_arg
                    expanded = False
                    pre_sh = tuple(int(d) for d in local_s.shape)
                    for step_n in chain:
                        sop = _op_name_of(step_n)
                        step_sh = _node_out_shape(step_n)
                        if sop in _ORDER_PRESERVING_OPS:
                            if not expanded:
                                if math.prod(step_sh) != n_s:
                                    return False
                                pre_sh = step_sh
                            else:
                                if math.prod(step_sh) != num_el:
                                    return False
                        elif sop == "repeat_interleave":
                            if expanded:
                                return False
                            rep = step_n.args[1] if len(step_n.args) >= 2 else step_n.kwargs.get("repeats")
                            rep_dim = step_n.args[2] if len(step_n.args) >= 3 else step_n.kwargs.get("dim", None)
                            if not isinstance(rep, int) or isinstance(rep, bool) or int(rep) != bs:
                                return False
                            if rep_dim is not None:
                                if not isinstance(rep_dim, int) or isinstance(rep_dim, bool):
                                    return False
                                nd = _norm_dim(int(rep_dim), len(pre_sh))
                                if not (0 <= nd < len(pre_sh)) or math.prod(pre_sh[nd + 1 :]) != 1:
                                    return False
                            if math.prod(step_sh) != num_el:
                                return False
                            expanded = True
                        elif sop in ("expand", "broadcast_to"):
                            if expanded:
                                if step_sh != m_sh or math.prod(step_sh) != num_el:
                                    return False
                            else:
                                if not _suffix_broadcast_ok(pre_sh, step_sh, n_s, bs):
                                    return False
                                expanded = True
                    s_sh = _node_out_shape(s_arg)
                    if expanded:
                        return s_sh == m_sh and _node_out_shape(y_arg) == m_sh
                    return _suffix_broadcast_ok(pre_sh, m_sh, n_s, bs) and _node_out_shape(y_arg) == m_sh

                if (
                    post_ops_ok
                    and _resolve_torch_dtype(out_dt_str) is not None
                    and local_y.dim() >= 1
                    and int(local_y.shape[0]) % world_size == 0
                    and bs > 0
                    and (num_el == 0 or (num_el % world_size == 0 and chunk_el % bs == 0 and int(local_s.numel()) * bs == num_el))
                    and _verify_fp8_block_scale_structure()
                ):
                    dec = FusionSoundnessDecision(
                        admitted=True,
                        pipe_kind="FgsProducerPipe",
                        mode=FusionMode.MODE1_IN_KERNEL,
                        axis=0,
                        axis_spec=AxisSpec(AxisRole.INDEPENDENT, reason="fp8_a2a_rank_axis"),
                        region_kind=RegionComputeKind.BLOCK_FP8_DEQUANT,
                        reason="producer_pipe (block_fp8_dequant |> all_to_all_single) dim=0 is AxisIndependent",
                    )
                    decisions.append(dec)
                    admitted_mode = FusionMode.MODE1_IN_KERNEL
                    admitted_pipe = "FgsProducerPipe"
                    plan_params.update(
                        {
                            "pattern": "fp8_dequant_alltoall",
                            "collective": "all_to_all_single",
                            "block_size": bs,
                            "out_dtype": out_dt_str,
                            "arg_slots": {"local_y": y_slot, "local_s": s_slot, "block_size": bs_slot},
                        }
                    )
                    stages_override = [
                        GenericFusionStage(
                            id=f"c_{first_dist_idx}_block_fp8_dequant",
                            kind="GsCompute",
                            op="block_fp8_dequant",
                            axis_roles=(
                                AxisSpec(AxisRole.INDEPENDENT, reason="fp8_a2a_rank_axis"),
                                AxisSpec(AxisRole.INDEPENDENT, reason="fp8_a2a_elem_axis"),
                            ),
                            region_kind=RegionComputeKind.BLOCK_FP8_DEQUANT,
                            mode=FusionMode.MODE1_IN_KERNEL,
                        ),
                        GenericFusionStage(
                            id=f"d_{first_dist_idx}_all_to_all_single",
                            kind="GsCollective",
                            op="all_to_all_single",
                            fusion_dim=0,
                            reduce_op="sum",
                        ),
                    ]

    # 4. Mode 1: FP8 Roundtrip + AllGather (e.g., PKB #53_fp8_allgather_params)
    _FP8_AG_ALLOWED_OPS = _LAYOUT_ALLOC_OPS | {
        "abs", "max", "amax", "roll", "clamp", "div", "true_divide", "mul", "_to_copy", "to",
    }
    if (
        admitted_pipe == "PathBFallback"
        and pre_region_kind == RegionComputeKind.BLOCK_FP8_DEQUANT
        and len(dist_nodes) == 1
        and dist_nodes[0][2] in ("all_gather_into_tensor", "all_gather")
        and output_arity == 2
        and "float8_e4m3fn" in all_dtypes
        and "float8_e5m2" not in all_dtypes
        and _ops_subset(_FP8_AG_ALLOWED_OPS)
        and all_op_names.count("abs") == 1
        and all_op_names.count("roll") == 1
        and all_op_names.count("clamp") == 1
        and all_op_names.count("mul") == 1
        and (all_op_names.count("div") + all_op_names.count("true_divide")) == 2
        and all(op in _LAYOUT_ALLOC_OPS for idx, _, op in all_op_nodes if idx > first_dist_idx)
    ):
        abs_node = next(n for _, n, op in all_op_nodes if op == "abs")
        roll_node = next(n for _, n, op in all_op_nodes if op == "roll")
        clamp_node = next(n for _, n, op in all_op_nodes if op == "clamp")
        div_nodes = [n for _, n, op in all_op_nodes if op in ("div", "true_divide")]
        p_ph = _walk_to_ph(abs_node.args[0], _LAYOUT_ALLOC_OPS) if abs_node.args else None
        h_ph = _walk_to_ph(roll_node.args[0], _LAYOUT_ALLOC_OPS) if roll_node.args else None
        has_448 = any(len(dn.args) >= 2 and isinstance(dn.args[1], (int, float)) and abs(float(dn.args[1]) - 448.0) < 1e-6 for dn in div_nodes)
        clamp_min_ok = len(clamp_node.args) >= 2 and isinstance(clamp_node.args[1], (int, float)) and abs(float(clamp_node.args[1]) - 1e-12) < 1e-15
        if (
            p_ph is not None
            and h_ph is not None
            and p_ph is not h_ph
            and p_ph in ph_to_slot
            and h_ph in ph_to_slot
            and has_448
            and clamp_min_ok
        ):
            p_slot, h_slot = ph_to_slot[p_ph], ph_to_slot[h_ph]
            p_t, h_t = _slot_val(p_slot), _slot_val(h_slot)
            if (
                isinstance(p_t, torch.Tensor)
                and isinstance(h_t, torch.Tensor)
                and _is_float_mode1_dtype(p_t.dtype)
                and p_t.dim() == 1
            ):
                exp_p_out_sh = (world_size * int(p_t.shape[0]),)
                exp_h_out_sh = tuple(int(d) for d in h_t.shape)
                fp8_out0_ok = (
                    _is_exact_output_chain(output_items[0], dist_nodes[0][1], exp_p_out_sh)
                    if dist_nodes[0][2] == "all_gather_into_tensor"
                    else _is_all_gather_cat_chain(output_items[0], dist_nodes[0][1], exp_p_out_sh, expected_cat_dim=0)
                )
                fp8_out1_ok = _is_exact_output_chain(output_items[1], roll_node, exp_h_out_sh)
                if fp8_out0_ok and fp8_out1_ok:
                    dec = FusionSoundnessDecision(
                        admitted=True,
                        pipe_kind="FgsProducerPipe",
                        mode=FusionMode.MODE1_IN_KERNEL,
                        axis=0,
                        axis_spec=AxisSpec(AxisRole.INDEPENDENT, reason="fp8_param_elem_axis"),
                        region_kind=RegionComputeKind.BLOCK_FP8_DEQUANT,
                        reason="producer_pipe (fp8_dequant |> all_gather_into_tensor) dim=0 is AxisIndependent",
                    )
                    decisions.append(dec)
                    admitted_mode = FusionMode.MODE1_IN_KERNEL
                    admitted_pipe = "FgsProducerPipe"
                    plan_params.update(
                        {
                            "pattern": "fp8_allgather_params",
                            "collective": dist_nodes[0][2],
                            "dim": 0,
                            "arg_slots": {"flat_param_shard": p_slot, "amax_history": h_slot},
                        }
                    )
                    stages_override = [
                        GenericFusionStage(
                            id=f"c_{first_dist_idx}_block_fp8_dequant",
                            kind="GsCompute",
                            op="block_fp8_dequant",
                            axis_roles=(AxisSpec(AxisRole.INDEPENDENT, reason="fp8_param_elem_axis"),),
                            region_kind=RegionComputeKind.BLOCK_FP8_DEQUANT,
                            mode=FusionMode.MODE1_IN_KERNEL,
                        ),
                        GenericFusionStage(
                            id=f"d_{first_dist_idx}_{dist_nodes[0][2]}",
                            kind="GsCollective",
                            op=dist_nodes[0][2],
                            fusion_dim=0,
                            reduce_op="sum",
                        ),
                    ]

    # 5. Mode 2: Ulysses Attention pattern: pure all_to_all -> genuine SDPA -> all_to_all (NO pre/post linear!)
    sdpa_nodes = [(i, n, o) for i, n, o in compute_nodes if o in _SDPA_OPS]
    a2a_indices = [idx for idx, _, op in dist_nodes if op in ("all_to_all", "all_to_all_single")]
    if (
        admitted_pipe == "PathBFallback"
        and len(sdpa_nodes) == 1
        and len(compute_nodes) == 1
        and len(a2a_indices) >= 2
        and len(a2a_indices) == len(dist_nodes)
        and output_arity == 1
        and _ops_subset(_LAYOUT_ALLOC_OPS | _SDPA_OPS)
    ):
        sdpa_idx, sdpa_node, sdpa_op = sdpa_nodes[0]
        if any(i < sdpa_idx for i in a2a_indices) and any(i > sdpa_idx for i in a2a_indices):
            sdpa_ok, sdpa_is_causal, sdpa_scale, sdpa_scale_node = _extract_sdpa_schema_attrs(sdpa_node)
            scale_slot = ph_to_slot.get(sdpa_scale_node) if sdpa_scale_node is not None else None
            if sdpa_scale_node is not None and scale_slot is None:
                sdpa_ok = False
            q_phs = _reachable_phs(sdpa_node.args[0]) if len(sdpa_node.args) >= 3 else set()
            k_phs = _reachable_phs(sdpa_node.args[1]) if len(sdpa_node.args) >= 3 else set()
            v_phs = _reachable_phs(sdpa_node.args[2]) if len(sdpa_node.args) >= 3 else set()
            if (
                sdpa_ok
                and len(q_phs) == 1 and len(k_phs) == 1 and len(v_phs) == 1
                and dist_nodes[-1][1] in _reachable_nodes(output_items[0])
            ):
                q_ph, k_ph, v_ph = next(iter(q_phs)), next(iter(k_phs)), next(iter(v_phs))
                if len({q_ph, k_ph, v_ph}) == 3 and all(p in ph_to_slot for p in (q_ph, k_ph, v_ph)):
                    q_slot, k_slot, v_slot = ph_to_slot[q_ph], ph_to_slot[k_ph], ph_to_slot[v_ph]
                    q_t, k_t, v_t = _slot_val(q_slot), _slot_val(k_slot), _slot_val(v_slot)
                    if (
                        isinstance(q_t, torch.Tensor) and isinstance(k_t, torch.Tensor) and isinstance(v_t, torch.Tensor)
                        and q_t.dim() == 4 and k_t.dim() == 4 and v_t.dim() == 4
                        and q_t.shape == k_t.shape == v_t.shape
                        and int(q_t.shape[2]) % world_size == 0
                    ):
                        b_u, s_u, h_u, d_u = (int(q_t.shape[0]), int(q_t.shape[1]), int(q_t.shape[2]), int(q_t.shape[3]))
                        h_loc_u = h_u // world_size
                        s_full_u = s_u * world_size
                        exp_ul_sh = (b_u, s_u, h_u, d_u)
                        exp_sdpa_sh = (b_u, h_loc_u, s_full_u, d_u)
                        sdpa_in_shapes = _node_in_shapes(sdpa_node)
                        sdpa_val_raw = sdpa_node.meta.get("val")
                        sdpa_out_node = sdpa_node
                        if isinstance(sdpa_val_raw, (tuple, list)) and sdpa_val_raw and isinstance(sdpa_val_raw[0], torch.Tensor):
                            sdpa_out_sh = tuple(int(d) for d in sdpa_val_raw[0].shape)
                            gi_nodes = [
                                n for _, n, op in all_op_nodes
                                if op == "getitem" and len(n.args) >= 2 and n.args[0] is sdpa_node and n.args[1] == 0
                            ]
                            if gi_nodes:
                                sdpa_out_node = gi_nodes[0]
                        else:
                            sdpa_out_sh = _node_out_shape(sdpa_node)

                        def _strip_id_only(n: Any) -> Any:
                            cur = n
                            seen: set[int] = set()
                            while cur is not None and id(cur) not in seen and getattr(cur, "op", None) == "call_function" and _op_name_of(cur) in _IDENTITY_COPY_OPS:
                                seen.add(id(cur))
                                cur = cur.args[1] if (_op_name_of(cur) == "copy_" and len(cur.args) >= 2) else (cur.args[0] if cur.args else None)
                            return cur

                        def _is_t12_node(n: Any) -> bool:
                            if getattr(n, "op", None) != "call_function":
                                return False
                            op = _op_name_of(n)
                            if op == "transpose" and len(n.args) >= 3:
                                a1, a2 = n.args[1], n.args[2]
                                if isinstance(a1, int) and not isinstance(a1, bool) and isinstance(a2, int) and not isinstance(a2, bool):
                                    return {_norm_dim(int(a1), 4), _norm_dim(int(a2), 4)} == {1, 2}
                            if op == "permute" and len(n.args) >= 2 and isinstance(n.args[1], (list, tuple)) and len(n.args[1]) == 4:
                                if all(isinstance(x, int) and not isinstance(x, bool) for x in n.args[1]):
                                    return [_norm_dim(int(x), 4) for x in n.args[1]] == [0, 2, 1, 3]
                            return False

                        def _is_split_dim_stack(
                            stack_node: Any,
                            src_pred: Callable[[Any], bool],
                            split_dim: int,
                            chunk_len: int,
                        ) -> bool:
                            st = _strip_id_only(stack_node)
                            if getattr(st, "op", None) != "call_function" or _op_name_of(st) != "stack" or not st.args:
                                return False
                            st_dim = st.args[1] if len(st.args) >= 2 else st.kwargs.get("dim", 0)
                            if not isinstance(st_dim, int) or isinstance(st_dim, bool) or int(st_dim) != 0:
                                return False
                            elems = st.args[0]
                            if not isinstance(elems, (list, tuple)) or len(elems) != world_size:
                                return False
                            for r_idx, elem in enumerate(elems):
                                ec = _strip_id_only(elem)
                                if getattr(ec, "op", None) != "call_function":
                                    return False
                                eop = _op_name_of(ec)
                                if eop == "getitem" and len(ec.args) >= 2 and ec.args[1] == r_idx:
                                    sp = ec.args[0]
                                    if getattr(sp, "op", None) != "call_function" or not sp.args:
                                        return False
                                    sp_op = _op_name_of(sp)
                                    if sp_op not in ("tensor_split", "split", "split_with_sizes", "chunk"):
                                        return False
                                    if not src_pred(sp.args[0]):
                                        return False
                                    dim_a = sp.args[2] if len(sp.args) >= 3 else sp.kwargs.get("dim", 0)
                                    if not isinstance(dim_a, int) or isinstance(dim_a, bool) or _norm_dim(int(dim_a), 4) != split_dim:
                                        return False
                                    if sp_op in ("tensor_split", "chunk"):
                                        if len(sp.args) < 2 or sp.args[1] != world_size:
                                            return False
                                    elif sp_op == "split":
                                        if len(sp.args) < 2 or sp.args[1] != chunk_len:
                                            return False
                                    else:
                                        if len(sp.args) < 2 or not isinstance(sp.args[1], (list, tuple)) or list(sp.args[1]) != [chunk_len] * world_size:
                                            return False
                                elif eop == "slice" and ec.args and src_pred(ec.args[0]):
                                    dim_a = ec.args[1] if len(ec.args) >= 2 else ec.kwargs.get("dim", 0)
                                    st_a = ec.args[2] if len(ec.args) >= 3 else ec.kwargs.get("start", None)
                                    en_a = ec.args[3] if len(ec.args) >= 4 else ec.kwargs.get("end", None)
                                    step_a = ec.args[4] if len(ec.args) >= 5 else ec.kwargs.get("step", 1)
                                    if not isinstance(dim_a, int) or isinstance(dim_a, bool) or _norm_dim(int(dim_a), 4) != split_dim:
                                        return False
                                    if step_a not in (None, 1):
                                        return False
                                    exp_st = r_idx * chunk_len
                                    exp_en = (r_idx + 1) * chunk_len
                                    st_ok = (st_a == exp_st) or (exp_st == 0 and st_a is None)
                                    en_ok = (en_a == exp_en) or (r_idx == world_size - 1 and (en_a is None or (isinstance(en_a, int) and en_a >= exp_en)))
                                    if not (st_ok and en_ok):
                                        return False
                                elif eop == "narrow" and len(ec.args) >= 4 and src_pred(ec.args[0]):
                                    dim_a, st_a, ln_a = ec.args[1], ec.args[2], ec.args[3]
                                    if not all(isinstance(v, int) and not isinstance(v, bool) for v in (dim_a, st_a, ln_a)):
                                        return False
                                    if _norm_dim(int(dim_a), 4) != split_dim or int(st_a) != r_idx * chunk_len or int(ln_a) != chunk_len:
                                        return False
                                else:
                                    return False
                            return True

                        def _propagate_ulysses_labels(
                            src_node: Any,
                            dst_node: Any,
                            init_labels: list[tuple[str, int]],
                            *,
                            allow_split: tuple[str, list[tuple[str, int]]] | None = None,
                            allow_merge: tuple[tuple[str, str], tuple[str, int]] | None = None,
                        ) -> list[tuple[str, int]] | None:
                            chain: list[Any] = []
                            cur = dst_node
                            seen: set[int] = set()
                            while cur is not None and id(cur) not in seen and cur is not src_node:
                                seen.add(id(cur))
                                if getattr(cur, "op", None) != "call_function":
                                    return None
                                op = _op_name_of(cur)
                                if op not in (_IDENTITY_COPY_OPS | _SHAPE_PRESERVING_VIEW_OPS | {"transpose", "permute"}):
                                    return None
                                chain.append(cur)
                                cur = cur.args[1] if (op == "copy_" and len(cur.args) >= 2) else (cur.args[0] if cur.args else None)
                            if cur is not src_node:
                                return None
                            chain.reverse()
                            labels = list(init_labels)
                            for st in chain:
                                op = _op_name_of(st)
                                out_s = _node_out_shape(st)
                                if op in _IDENTITY_COPY_OPS:
                                    if tuple(sz for _, sz in labels) != out_s:
                                        return None
                                elif op == "transpose" and len(st.args) >= 3:
                                    a1, a2 = st.args[1], st.args[2]
                                    if not (isinstance(a1, int) and not isinstance(a1, bool) and isinstance(a2, int) and not isinstance(a2, bool)):
                                        return None
                                    d0, d1 = _norm_dim(int(a1), len(labels)), _norm_dim(int(a2), len(labels))
                                    if not (0 <= d0 < len(labels) and 0 <= d1 < len(labels)):
                                        return None
                                    labels[d0], labels[d1] = labels[d1], labels[d0]
                                elif op == "permute" and len(st.args) >= 2 and isinstance(st.args[1], (list, tuple)) and len(st.args[1]) == len(labels):
                                    if not all(isinstance(x, int) and not isinstance(x, bool) for x in st.args[1]):
                                        return None
                                    perm = [_norm_dim(int(x), len(labels)) for x in st.args[1]]
                                    if sorted(perm) != list(range(len(labels))):
                                        return None
                                    labels = [labels[p] for p in perm]
                                elif op in _SHAPE_PRESERVING_VIEW_OPS:
                                    cur_s = tuple(sz for _, sz in labels)
                                    if out_s == cur_s:
                                        continue
                                    matched = False
                                    if allow_split is not None:
                                        sp_name, sp_rep = allow_split
                                        for idx_l, (nm, _sz) in enumerate(labels):
                                            if nm == sp_name:
                                                cand = labels[:idx_l] + list(sp_rep) + labels[idx_l + 1 :]
                                                if tuple(sz for _, sz in cand) == out_s:
                                                    labels = cand
                                                    matched = True
                                                    break
                                    if not matched and allow_merge is not None:
                                        (m0, m1), m_rep = allow_merge
                                        for idx_l in range(len(labels) - 1):
                                            if labels[idx_l][0] == m0 and labels[idx_l + 1][0] == m1:
                                                cand = labels[:idx_l] + [m_rep] + labels[idx_l + 2 :]
                                                if tuple(sz for _, sz in cand) == out_s:
                                                    labels = cand
                                                    matched = True
                                                    break
                                    if not matched:
                                        return None
                                else:
                                    return None
                                if tuple(sz for _, sz in labels) != out_s:
                                    return None
                            return labels

                        def _verify_ulysses_seq_first_layout() -> bool:
                            if sdpa_out_sh != exp_sdpa_sh or len(sdpa_in_shapes) < 3:
                                return False
                            if not all(sh == exp_sdpa_sh for sh in sdpa_in_shapes[:3]):
                                return False
                            pre_a2a = [(idx, n, op) for idx, n, op in dist_nodes if idx < sdpa_idx]
                            post_a2a = [(idx, n, op) for idx, n, op in dist_nodes if idx > sdpa_idx]
                            if len(pre_a2a) != 3 or len(post_a2a) != 1:
                                return False
                            used_pre: set[Any] = set()
                            for sdpa_in, x_ph in (
                                (sdpa_node.args[0], q_ph),
                                (sdpa_node.args[1], k_ph),
                                (sdpa_node.args[2], v_ph),
                            ):
                                reach = _reachable_nodes(sdpa_in)
                                matching_pre = [(idx, n, op) for idx, n, op in pre_a2a if n in reach]
                                if len(matching_pre) != 1:
                                    return False
                                _, d_pre_n, d_pre_op = matching_pre[0]
                                if d_pre_n in used_pre or not d_pre_n.args:
                                    return False
                                used_pre.add(d_pre_n)
                                if d_pre_op == "all_to_all":
                                    if not _is_split_dim_stack(
                                        d_pre_n.args[0], lambda x: _strip_id_only(x) is x_ph, 2, h_loc_u
                                    ):
                                        return False
                                    t12 = _strip_id_only(sdpa_in)
                                    if not _is_t12_node(t12) or not t12.args:
                                        return False
                                    if not _is_all_gather_cat_chain(
                                        t12.args[0], d_pre_n, (b_u, s_full_u, h_loc_u, d_u), expected_cat_dim=1
                                    ):
                                        return False
                                else:
                                    # all_to_all_single: verify H (dim=2) is split & placed on dim 0, then gathered onto S (dim=1) and laid out as [B, H_loc, S_full, D]
                                    in_lbls = _propagate_ulysses_labels(
                                        x_ph,
                                        d_pre_n.args[0],
                                        [("B", b_u), ("S", s_u), ("H", h_u), ("D", d_u)],
                                        allow_split=("H", [("WS_H", world_size), ("H_loc", h_loc_u)]),
                                    )
                                    if in_lbls is None or not in_lbls or in_lbls[0] != ("WS_H", world_size):
                                        return False
                                    after_lbls = [("WS_S", world_size)] + in_lbls[1:]
                                    sdpa_lbls = _propagate_ulysses_labels(
                                        d_pre_n,
                                        sdpa_in,
                                        after_lbls,
                                        allow_merge=(("WS_S", "S"), ("S_full", s_full_u)),
                                    )
                                    if sdpa_lbls != [("B", b_u), ("H_loc", h_loc_u), ("S_full", s_full_u), ("D", d_u)]:
                                        return False
                            _, d_post_n, d_post_op = post_a2a[0]
                            if not d_post_n.args:
                                return False
                            if d_post_op == "all_to_all":
                                def _is_sdpa_t12(node: Any) -> bool:
                                    t12 = _strip_id_only(node)
                                    return _is_t12_node(t12) and bool(t12.args) and (_strip_id_only(t12.args[0]) is sdpa_out_node)

                                if not _is_split_dim_stack(d_post_n.args[0], _is_sdpa_t12, 1, s_u):
                                    return False
                                return _is_all_gather_cat_chain(
                                    output_items[0], d_post_n, exp_ul_sh, expected_cat_dim=2
                                )
                            post_in_lbls = _propagate_ulysses_labels(
                                sdpa_out_node,
                                d_post_n.args[0],
                                [("B", b_u), ("H_loc", h_loc_u), ("S_full", s_full_u), ("D", d_u)],
                                allow_split=("S_full", [("WS_S", world_size), ("S", s_u)]),
                            )
                            if post_in_lbls is None or not post_in_lbls or post_in_lbls[0] != ("WS_S", world_size):
                                return False
                            post_after_lbls = [("WS_H", world_size)] + post_in_lbls[1:]
                            out_lbls = _propagate_ulysses_labels(
                                d_post_n,
                                output_items[0],
                                post_after_lbls,
                                allow_merge=(("WS_H", "H_loc"), ("H", h_u)),
                            )
                            return out_lbls == [("B", b_u), ("S", s_u), ("H", h_u), ("D", d_u)]

                        if _verify_ulysses_seq_first_layout():
                            dec = check_fusion_axis_soundness(
                                direction="consumer_pipe",
                                collective_op="all_to_all",
                                collective_dim=1,  # head axis H in [B, H, S, D]
                                compute_op=sdpa_op,
                                input_shapes=sdpa_in_shapes,
                                output_shape=sdpa_out_sh,
                                input_index=0,
                            )
                            decisions.append(dec)
                            if dec.admitted:
                                admitted_mode = FusionMode.MODE2_DUAL_STREAM
                                admitted_pipe = "FgsUlyssesSDPA"
                                ul_arg_slots: dict[str, int | str] = {"q": q_slot, "k": k_slot, "v": v_slot}
                                if scale_slot is not None:
                                    ul_arg_slots["scale"] = scale_slot
                                plan_params.update(
                                    {
                                        "pattern": "ulysses_sdpa",
                                        "sdpa_shape": list(sdpa_out_sh),
                                        "is_causal": bool(sdpa_is_causal),
                                        "scale": sdpa_scale,
                                        "arg_slots": ul_arg_slots,
                                    }
                                )
                                stages_override = [
                                    GenericFusionStage(
                                        id=f"d_{a2a_indices[0]}_all_to_all",
                                        kind="GsCollective",
                                        op="all_to_all",
                                        fusion_dim=1,
                                        reduce_op="sum",
                                    ),
                                    GenericFusionStage(
                                        id=f"c_{sdpa_idx}_{sdpa_op}",
                                        kind="GsCompute",
                                        op=sdpa_op,
                                        axis_roles=(
                                            AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_batch"),
                                            AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_heads"),
                                            AxisSpec(AxisRole.INDEPENDENT, reason="sdpa_seq_q"),
                                            AxisSpec(AxisRole.COUPLED, reason="sdpa_head_dim"),
                                        ),
                                        mode=FusionMode.MODE2_DUAL_STREAM,
                                    ),
                                ]

    # 6. ConsumerPipe (AllGather -> Matmul, #11 / #12 / dim=0) & ProducerPipe (Matmul -> ReduceScatter, #16)
    _PURE_GEMM_ALLOWED_OPS = _LAYOUT_ALLOC_OPS | {"mm", "matmul"}
    if (
        admitted_pipe == "PathBFallback"
        and len(dist_nodes) == 1
        and len(compute_nodes) == 1
        and output_arity == 1
        and _ops_subset(_PURE_GEMM_ALLOWED_OPS)
    ):
        d_idx, d_node, d_op = dist_nodes[0]
        c_idx, c_node, c_op = compute_nodes[0]
        if c_op in ("mm", "matmul"):
            in_shapes = _node_in_shapes(c_node)
            out_sh = _node_out_shape(c_node)
            if d_op in ("all_gather_into_tensor", "all_gather") and c_idx > d_idx:
                # Trace exact (a_ph, b_ph) from dist_node and mm operands
                pre_has_t = any(op in ("transpose", "t") for op in pre_dist_ops)
                post_ops = [op for idx, _, op in all_op_nodes if idx > d_idx]
                no_transpose_layout = frozenset({"clone", "contiguous", "detach", "alias", "copy_"})

                # Check #11_allgather_gemm_AT pattern: transpose(A) -> AG -> view(K,M) -> mm(B.T, A_global_t) -> transpose(0,1)
                def _is_2d_transpose_of(node: Any, src_node: Any, expected_shape: tuple[int, int]) -> bool:
                    if _node_out_shape(node) != expected_shape:
                        return False
                    cur = node
                    seen: set[int] = set()
                    while cur is not None and id(cur) not in seen and getattr(cur, "op", None) == "call_function" and _op_name_of(cur) in _IDENTITY_COPY_OPS:
                        seen.add(id(cur))
                        cur = cur.args[1] if (_op_name_of(cur) == "copy_" and len(cur.args) >= 2) else (cur.args[0] if cur.args else None)
                    if getattr(cur, "op", None) != "call_function":
                        return False
                    op = _op_name_of(cur)
                    if op == "t" and cur.args:
                        inner = cur.args[0]
                    elif op == "transpose" and len(cur.args) >= 3:
                        a1, a2 = cur.args[1], cur.args[2]
                        if not (isinstance(a1, int) and not isinstance(a1, bool) and isinstance(a2, int) and not isinstance(a2, bool)):
                            return False
                        if {_norm_dim(int(a1), 2), _norm_dim(int(a2), 2)} != {0, 1}:
                            return False
                        inner = cur.args[0]
                    else:
                        return False
                    return _is_exact_output_chain(inner, src_node, (expected_shape[1], expected_shape[0]))

                def _is_order_preserving_reshape_chain(node: Any, src_node: Any, expected_shape: tuple[int, ...]) -> bool:
                    if _node_out_shape(node) != expected_shape:
                        return False
                    exp_numel = math.prod(expected_shape)
                    cur = node
                    seen: set[int] = set()
                    while cur is not None and id(cur) not in seen:
                        if math.prod(_node_out_shape(cur)) != exp_numel:
                            return False
                        if cur is src_node:
                            return True
                        seen.add(id(cur))
                        if getattr(cur, "op", None) != "call_function":
                            return False
                        op = _op_name_of(cur)
                        if op in _IDENTITY_COPY_OPS:
                            cur = cur.args[1] if (op == "copy_" and len(cur.args) >= 2) else (cur.args[0] if cur.args else None)
                        elif op in _SHAPE_PRESERVING_VIEW_OPS:
                            cur = cur.args[0] if cur.args else None
                        else:
                            return False
                    return False

                a_ph_at = _walk_to_ph(d_node.args[0], frozenset({"transpose", "t", "clone", "contiguous", "detach"})) if d_node.args else None
                b_ph_at = _walk_to_ph(c_node.args[0], frozenset({"transpose", "t", "clone", "contiguous", "detach"})) if c_node.args else None
                is_at_pattern = False
                if (
                    d_op == "all_gather_into_tensor"
                    and pre_has_t
                    and a_ph_at is not None and b_ph_at is not None and a_ph_at is not b_ph_at
                    and a_ph_at in ph_to_slot and b_ph_at in ph_to_slot
                    and len(c_node.args) >= 2
                ):
                    a_at_t, b_at_t = _slot_val(ph_to_slot[a_ph_at]), _slot_val(ph_to_slot[b_ph_at])
                    if (
                        isinstance(a_at_t, torch.Tensor) and isinstance(b_at_t, torch.Tensor)
                        and a_at_t.dim() == 2 and b_at_t.dim() == 2
                        and int(a_at_t.shape[1]) * world_size == int(b_at_t.shape[0])
                        and post_ops.count("transpose") + post_ops.count("t") == 2
                    ):
                        m_at, kloc_at = int(a_at_t.shape[0]), int(a_at_t.shape[1])
                        k_at, n_at = int(b_at_t.shape[0]), int(b_at_t.shape[1])
                        if (
                            _is_2d_transpose_of(d_node.args[0], a_ph_at, (kloc_at, m_at))
                            and _is_2d_transpose_of(c_node.args[0], b_ph_at, (n_at, k_at))
                            and _is_order_preserving_reshape_chain(c_node.args[1], d_node, (k_at, m_at))
                            and _is_2d_transpose_of(output_items[0], c_node, (m_at, n_at))
                        ):
                            is_at_pattern = True

                # Direct (non-AT) pattern: A_local -> AG -> (cat?) -> mm(A_global, B) -> output
                a_ph_dir = _walk_to_ph(d_node.args[0], no_transpose_layout) if d_node.args else None
                b_ph_dir = _walk_to_ph(c_node.args[1], no_transpose_layout) if len(c_node.args) >= 2 else None
                out_is_c = bool(out_sh) and _is_exact_output_chain(output_items[0], c_node, out_sh)
                is_direct_pattern = (
                    not is_at_pattern
                    and out_is_c
                    and a_ph_dir is not None and b_ph_dir is not None and a_ph_dir is not b_ph_dir
                    and a_ph_dir in ph_to_slot and b_ph_dir in ph_to_slot
                    and len(c_node.args) >= 2
                    and d_node in _reachable_nodes(c_node.args[0])
                    and not any(op in ("transpose", "t", "permute") for op in all_op_names)
                )

                if is_at_pattern or is_direct_pattern:
                    a_slot = ph_to_slot[a_ph_at] if is_at_pattern else ph_to_slot[a_ph_dir]
                    b_slot = ph_to_slot[b_ph_at] if is_at_pattern else ph_to_slot[b_ph_dir]
                    a_t, b_t = _slot_val(a_slot), _slot_val(b_slot)
                    cat_dim = 0
                    for mid in nodes[d_idx + 1 : c_idx]:
                        if mid.op == "call_function" and _normalize_aten_name(mid.target) in ("cat", "concat"):
                            if len(mid.args) >= 2 and isinstance(mid.args[1], int):
                                cat_dim = int(mid.args[1])
                            elif "dim" in mid.kwargs and isinstance(mid.kwargs["dim"], int):
                                cat_dim = int(mid.kwargs["dim"])
                    if is_at_pattern:
                        cat_dim = 1

                    # P1-2: Strictly verify inter-stage chain from d_node -> c_node.args[0] (no slice/narrow/reversed cat!)
                    if cat_dim == 0 and is_direct_pattern and isinstance(a_t, torch.Tensor) and isinstance(b_t, torch.Tensor) and a_t.dim() == 2 and b_t.dim() == 2:
                        exp_ag0_sh = (world_size * int(a_t.shape[0]), int(a_t.shape[1]))
                        ag0_chain_ok = (
                            int(a_t.shape[1]) == int(b_t.shape[0])
                            and out_sh == (world_size * int(a_t.shape[0]), int(b_t.shape[1]))
                            and _is_exact_output_chain(d_node.args[0], a_ph_dir, (int(a_t.shape[0]), int(a_t.shape[1])))
                            and _is_exact_output_chain(c_node.args[1], b_ph_dir, (int(b_t.shape[0]), int(b_t.shape[1])))
                            and (
                                _is_exact_output_chain(c_node.args[0], d_node, exp_ag0_sh)
                                if d_op == "all_gather_into_tensor"
                                else _is_all_gather_cat_chain(c_node.args[0], d_node, exp_ag0_sh, expected_cat_dim=0)
                            )
                        )
                        if ag0_chain_ok:
                            dec = check_fusion_axis_soundness(
                                direction="consumer_pipe",
                                collective_op=d_op,
                                collective_dim=0,
                                compute_op=c_op,
                                input_shapes=in_shapes,
                                output_shape=out_sh,
                                input_index=0,
                            )
                            decisions.append(dec)
                            if dec.admitted:
                                admitted_mode = dec.mode
                                admitted_pipe = "FgsConsumerPipe"
                                plan_params.update(
                                    {
                                        "pattern": "allgather_dim0_gemm",
                                        "collective": d_op,
                                        "compute": c_op,
                                        "dim": 0,
                                        "arg_slots": {"a": a_slot, "b": b_slot},
                                    }
                                )
                                stages_override = [
                                    GenericFusionStage(
                                        id=f"d_{d_idx}_{d_op}",
                                        kind="GsCollective",
                                        op=d_op,
                                        fusion_dim=0,
                                        reduce_op="sum",
                                    ),
                                    GenericFusionStage(
                                        id=f"c_{c_idx}_{c_op}",
                                        kind="GsCompute",
                                        op=c_op,
                                        axis_roles=(
                                            AxisSpec(AxisRole.INDEPENDENT, reason="gemm_M"),
                                            AxisSpec(AxisRole.HOMOMORPHIC, reduce_op="sum", reason="gemm_K"),
                                        ),
                                        mode=FusionMode.MODE2_DUAL_STREAM,
                                    ),
                                ]
                    elif cat_dim == 1:
                        # Soundness check along K (cat_dim=1): MUST refuse ConsumerPipe on K!
                        dec_k = check_fusion_axis_soundness(
                            direction="consumer_pipe",
                            collective_op=d_op,
                            collective_dim=1,
                            compute_op=c_op,
                            input_shapes=in_shapes,
                            output_shape=out_sh,
                            input_index=0,
                        )
                        decisions.append(dec_k)
                        ag1_chain_ok = False
                        if isinstance(a_t, torch.Tensor) and isinstance(b_t, torch.Tensor) and a_t.dim() == 2 and b_t.dim() == 2:
                            if is_at_pattern:
                                ag1_chain_ok = True
                            elif is_direct_pattern and d_op == "all_gather":
                                exp_ag1_sh = (int(a_t.shape[0]), world_size * int(a_t.shape[1]))
                                ag1_chain_ok = (
                                    _is_exact_output_chain(d_node.args[0], a_ph_dir, (int(a_t.shape[0]), int(a_t.shape[1])))
                                    and _is_exact_output_chain(c_node.args[1], b_ph_dir, (int(b_t.shape[0]), int(b_t.shape[1])))
                                    and _is_all_gather_cat_chain(c_node.args[0], d_node, exp_ag1_sh, expected_cat_dim=1)
                                )
                        if (
                            ag1_chain_ok
                            and isinstance(a_t, torch.Tensor) and isinstance(b_t, torch.Tensor)
                            and a_t.dim() == 2 and b_t.dim() == 2
                            and int(a_t.shape[0]) >= 512
                            and int(a_t.shape[0]) % 2 == 0
                            and int(a_t.numel()) * int(a_t.element_size()) * world_size >= 512 * 1024
                            and int(a_t.shape[1]) * world_size == int(b_t.shape[0])
                        ):
                            dec_m = check_fusion_axis_soundness(
                                direction="consumer_pipe",
                                collective_op=d_op,
                                collective_dim=0,
                                compute_op="mm",
                                input_shapes=[(int(a_t.shape[0]), int(b_t.shape[0])), tuple(int(x) for x in b_t.shape)],
                                output_shape=(int(a_t.shape[0]), int(b_t.shape[1])),
                                input_index=0,
                            )
                            decisions.append(dec_m)
                            if dec_m.admitted:
                                admitted_mode = FusionMode.MODE2_DUAL_STREAM
                                admitted_pipe = "FgsConsumerPipe"
                                plan_params.update(
                                    {
                                        "pattern": "allgather_k_gemm",
                                        "collective": d_op,
                                        "compute": c_op,
                                        "dim": 0,
                                        "allgather_cat_dim": 1,
                                        "arg_slots": {"a": a_slot, "b": b_slot},
                                    }
                                )
                                stages_override = [
                                    GenericFusionStage(
                                        id=f"d_{d_idx}_{d_op}",
                                        kind="GsCollective",
                                        op=d_op,
                                        fusion_dim=0,
                                        reduce_op="sum",
                                    ),
                                    GenericFusionStage(
                                        id=f"c_{c_idx}_{c_op}",
                                        kind="GsCompute",
                                        op=c_op,
                                        axis_roles=(
                                            AxisSpec(AxisRole.INDEPENDENT, reason="gemm_M"),
                                            AxisSpec(AxisRole.HOMOMORPHIC, reduce_op="sum", reason="gemm_K"),
                                        ),
                                        mode=FusionMode.MODE2_DUAL_STREAM,
                                    ),
                                ]

            elif d_op in ("reduce_scatter_tensor", "reduce_scatter") and c_idx < d_idx:
                no_transpose_layout = frozenset({"clone", "contiguous", "detach", "alias", "copy_"})
                a_ph = _walk_to_ph(c_node.args[0], no_transpose_layout) if c_node.args else None
                b_ph = _walk_to_ph(c_node.args[1], no_transpose_layout) if len(c_node.args) >= 2 else None
                d_from_c = bool(d_node.args) and bool(out_sh) and _is_exact_output_chain(d_node.args[0], c_node, out_sh)
                rop = "sum"
                if len(d_node.args) >= 3 and isinstance(d_node.args[2], str):
                    rop = d_node.args[2].lower()
                if (
                    rop == "sum"
                    and a_ph is not None and b_ph is not None and a_ph is not b_ph
                    and a_ph in ph_to_slot and b_ph in ph_to_slot
                    and d_from_c
                    and not any(op in ("transpose", "t", "permute") for op in all_op_names)
                ):
                    a_slot, b_slot = ph_to_slot[a_ph], ph_to_slot[b_ph]
                    a_t, b_t = _slot_val(a_slot), _slot_val(b_slot)
                    if (
                        isinstance(a_t, torch.Tensor) and isinstance(b_t, torch.Tensor)
                        and a_t.dim() == 2 and b_t.dim() == 2
                        and int(a_t.shape[0]) % world_size == 0
                        and _is_exact_output_chain(
                            output_items[0],
                            d_node,
                            (int(a_t.shape[0]) // world_size, int(b_t.shape[1])),
                        )
                    ):
                        dec = check_fusion_axis_soundness(
                            direction="producer_pipe",
                            collective_op=d_op,
                            collective_dim=0,
                            compute_op=c_op,
                            input_shapes=in_shapes,
                            output_shape=out_sh,
                            reduce_op=rop,
                        )
                        decisions.append(dec)
                        if dec.admitted:
                            use_tf32_fused = False
                            if a_t.dtype == torch.float32 and b_t.dtype == torch.float32:
                                m_v, k_v = int(a_t.shape[0]), int(a_t.shape[1])
                                kb_v, n_v = int(b_t.shape[0]), int(b_t.shape[1])
                                if k_v == kb_v and world_size > 1 and m_v % (64 * world_size) == 0 and n_v % 64 == 0 and k_v % 32 == 0:
                                    use_tf32_fused = True
                            admitted_mode = FusionMode.MODE1_IN_KERNEL if use_tf32_fused else dec.mode
                            admitted_pipe = "FgsProducerPipe"
                            plan_params.update(
                                {
                                    "pattern": "gemm_reducescatter",
                                    "collective": d_op,
                                    "compute": c_op,
                                    "dim": 0,
                                    "reduce_op": rop,
                                    "use_tf32_fused": use_tf32_fused,
                                    "arg_slots": {"a": a_slot, "b": b_slot},
                                }
                            )
                            stages_override = [
                                GenericFusionStage(
                                    id=f"c_{c_idx}_{c_op}",
                                    kind="GsCompute",
                                    op=c_op,
                                    axis_roles=node_roles.get(
                                        c_node.name,
                                        (AxisSpec(AxisRole.INDEPENDENT), AxisSpec(AxisRole.INDEPENDENT)),
                                    ),
                                    mode=FusionMode.MODE2_DUAL_STREAM,
                                    params={"input_shapes": [list(s) for s in in_shapes], "output_shape": list(out_sh)},
                                ),
                                GenericFusionStage(
                                    id=f"d_{d_idx}_{d_op}",
                                    kind="GsCollective",
                                    op=d_op,
                                    fusion_dim=0,
                                    reduce_op=rop,
                                ),
                            ]

    # Build topological stage list (sorted strictly by FX node index!)
    if stages_override is not None:
        stages = list(stages_override)
    else:
        indexed_stages: list[tuple[int, GenericFusionStage]] = []
        for c_idx, c_node, c_op in compute_nodes:
            indexed_stages.append(
                (
                    c_idx,
                    GenericFusionStage(
                        id=f"c_{c_idx}_{c_op}",
                        kind="GsCompute",
                        op=c_op,
                        axis_roles=node_roles.get(c_node.name, ()),
                        params={
                            "input_shapes": [list(s) for s in _node_in_shapes(c_node)],
                            "output_shape": list(_node_out_shape(c_node)),
                        },
                    ),
                )
            )
        for d_idx, d_node, d_op in dist_nodes:
            indexed_stages.append(
                (
                    d_idx,
                    GenericFusionStage(
                        id=f"d_{d_idx}_{d_op}",
                        kind="GsCollective",
                        op=d_op,
                        fusion_dim=0,
                        reduce_op="sum",
                        params={"node_index": d_idx},
                    ),
                )
            )
        indexed_stages.sort(key=lambda kv: kv[0])
        stages = [st for _, st in indexed_stages]

    admitted = admitted_pipe != "PathBFallback"
    refusal_reason = "" if admitted else (
        "; ".join(d.reason for d in decisions if not d.admitted) or "no_admitted_fusion_pair"
    )
    tentative = GenericFusionPlan(
        fn_name=fn_name,
        world_size=world_size,
        admitted=admitted,
        mode=admitted_mode,
        pipe_kind=admitted_pipe,
        stages=tuple(stages),
        decisions=tuple(decisions),
        refusal_reason=refusal_reason,
        params=plan_params,
    )

    # Validate via multigpu_core fuse-generic-ir if available
    val_res = validate_generic_fusion_ir(
        tentative.to_ir_dict(),
        core_path=core_path,
        capabilities=capabilities,
        fail_closed=False,
    )
    final_ok = admitted and val_res.ok
    digest = _plan_digest63(
        {
            "fn_name": fn_name,
            "world_size": world_size,
            "admitted": final_ok,
            "mode": admitted_mode.value,
            "pipe_kind": admitted_pipe,
            "params": plan_params,
            "stages": [s.to_dict() for s in stages],
        }
    ) if final_ok else 0

    return GenericFusionPlan(
        fn_name=fn_name,
        world_size=world_size,
        admitted=final_ok,
        mode=admitted_mode if final_ok else FusionMode.UNFUSED,
        pipe_kind=admitted_pipe if final_ok else "PathBFallback",
        stages=val_res.stages if val_res.stages else tuple(stages),
        decisions=tuple(decisions),
        refusal_reason=refusal_reason,
        verified_by=val_res.verified_by,
        plan_digest63=digest,
        params=plan_params,
    )


def trace_and_plan_generic_fusion(
    fn: Callable[..., Any],
    sample_args: Sequence[Any],
    sample_kwargs: Mapping[str, Any] | None = None,
    *,
    world_size: int = 2,
    rank: int = 0,
    core_path: Path | None = None,
    capabilities: frozenset[str] | None = None,
) -> GenericFusionPlan:
    """Capture an FX fake-tensor graph of ``fn`` under strict soundness gates and return a plan."""
    fn_name = getattr(fn, "__name__", "<anonymous>")
    sample_kwargs = dict(sample_kwargs or {})

    if torch is None or make_fx is None:
        return GenericFusionPlan(
            fn_name=fn_name,
            world_size=world_size,
            admitted=False,
            mode=FusionMode.UNFUSED,
            pipe_kind="PathBFallback",
            stages=(),
            refusal_reason="torch_fx_unavailable",
        )

    # Soundness Gate 1: Recursive autograd refusal (preserve backward hooks!)
    if torch.is_grad_enabled() and _any_tensor_requires_grad(sample_args, sample_kwargs):
        return GenericFusionPlan(
            fn_name=fn_name,
            world_size=world_size,
            admitted=False,
            mode=FusionMode.UNFUSED,
            pipe_kind="PathBFallback",
            stages=(),
            refusal_reason="autograd_requires_grad",
        )

    # Soundness Gate 2: Static AST rank-dependence pre-scan
    if _check_source_rank_dependence(fn):
        return GenericFusionPlan(
            fn_name=fn_name,
            world_size=world_size,
            admitted=False,
            mode=FusionMode.UNFUSED,
            pipe_kind="PathBFallback",
            stages=(),
            refusal_reason="rank_dependent_control_flow_ast",
        )

    # Soundness Gate 3: Exception-safe FX fake-tensor tracing with dist.get_rank hook
    # P0-B: Wrap every input tensor in a fresh detached shallow view so make_fx
    # assigns distinct placeholders even when the caller repeats the same tensor
    # object across multiple argument slots (e.g. ulysses(q, q, q)).
    def _distinct_trace_input(obj: Any) -> Any:
        if torch is not None and isinstance(obj, torch.Tensor):
            return obj.detach().view_as(obj)
        if isinstance(obj, list):
            return [_distinct_trace_input(x) for x in obj]
        if isinstance(obj, tuple):
            if hasattr(obj, "_fields"):
                return type(obj)(*(_distinct_trace_input(x) for x in obj))
            return tuple(_distinct_trace_input(x) for x in obj)
        if isinstance(obj, dict):
            return {k: _distinct_trace_input(v) for k, v in obj.items()}
        return obj

    expected_group = sample_kwargs.get("group", None)
    state = _FxTraceState(rank=rank, world_size=world_size, expected_group=expected_group)
    pos_args = tuple(_distinct_trace_input(a) for a in sample_args)
    kw_keys = tuple(sample_kwargs.keys())
    kw_vals = tuple(_distinct_trace_input(sample_kwargs[k]) for k in kw_keys)

    def _flat_wrapper(*flat_in: Any) -> Any:
        p = flat_in[: len(pos_args)]
        k = dict(zip(kw_keys, flat_in[len(pos_args) :]))
        return fn(*p, **k)

    try:
        with _intercept_dist_for_fx_trace(state):
            gm = make_fx(_flat_wrapper, tracing_mode="fake")(*pos_args, *kw_vals)
    except Exception as exc:
        # Check AST/source-level certified intake for Triton FP8 dequant -> all_to_all_single (#20)
        triton_plan = _try_plan_triton_fp8_alltoall(
            fn,
            sample_args,
            sample_kwargs,
            world_size=world_size,
            core_path=core_path,
            capabilities=capabilities,
        )
        if triton_plan is not None:
            return triton_plan
        return GenericFusionPlan(
            fn_name=fn_name,
            world_size=world_size,
            admitted=False,
            mode=FusionMode.UNFUSED,
            pipe_kind="PathBFallback",
            stages=(),
            refusal_reason=f"fx_trace_failed:{type(exc).__name__}:{exc}",
        )

    if state.non_default_group:
        return GenericFusionPlan(
            fn_name=fn_name,
            world_size=world_size,
            admitted=False,
            mode=FusionMode.UNFUSED,
            pipe_kind="PathBFallback",
            stages=(),
            refusal_reason="non_default_process_group",
        )

    if state.rank_dependent:
        # Verify whether dist.get_rank() actually influenced the traced graph
        # (allows unused `rank = dist.get_rank()` as in PKB #16 while rejecting
        # any value or control-flow dependence such as `x + float(dist.get_rank())`).
        truly_rank_dependent = True
        if 1 < world_size <= 8:
            base_sig = _fx_graph_signature(gm)
            all_identical = True
            for alt_r in range(world_size):
                if alt_r == rank:
                    continue
                alt_state = _FxTraceState(rank=alt_r, world_size=world_size, expected_group=expected_group)
                try:
                    with _intercept_dist_for_fx_trace(alt_state):
                        alt_gm = make_fx(_flat_wrapper, tracing_mode="fake")(*pos_args, *kw_vals)
                    if alt_state.non_default_group or _fx_graph_signature(alt_gm) != base_sig:
                        all_identical = False
                        break
                except Exception:
                    all_identical = False
                    break
            truly_rank_dependent = not all_identical
        if truly_rank_dependent:
            return GenericFusionPlan(
                fn_name=fn_name,
                world_size=world_size,
                admitted=False,
                mode=FusionMode.UNFUSED,
                pipe_kind="PathBFallback",
                stages=(),
                refusal_reason="rank_dependent_control_flow_traced",
            )

    # Check if FX traced an opaque Triton kernel wrapper for FP8 dequant + all_to_all_single
    if any("triton_kernel_wrapper" in str(n.target) for n in gm.graph.nodes if n.op == "call_function"):
        triton_plan = _try_plan_triton_fp8_alltoall(
            fn,
            sample_args,
            sample_kwargs,
            world_size=world_size,
            core_path=core_path,
            capabilities=capabilities,
        )
        if triton_plan is not None:
            return triton_plan

    return _analyze_fx_graph_for_fusion(
        gm,
        fn_name=fn_name,
        world_size=world_size,
        fn=fn,
        sample_args=sample_args,
        sample_kwargs=sample_kwargs,
        core_path=core_path,
        capabilities=capabilities,
    )


# ---------------------------------------------------------------------------
# Mode 1 In-Kernel Region Executor
# ---------------------------------------------------------------------------

_MODE1_SUBCMD_BY_COLLECTIVE: dict[str, str] = {
    "all_gather_into_tensor": "fused_region_allgather",
    "all_gather": "fused_region_allgather",
    "all_to_all_single": "fused_region_alltoall",
    "all_to_all": "fused_region_alltoall",
    "all_reduce": "fused_region_allreduce",
}

_MODE1_ELEMWISE_REGIONS: dict[str, str] = {
    "id": "id",
    "identity": "id",
    "rcidentity": "id",
    "affine": "affine",
    "affine_scale_bias": "affine",
    "rcaffinescalebias": "affine",
    "relu": "relu",
    "rcunaryact(relu)": "relu",
    "square": "square",
    "rcunaryact(square)": "square",
    "abs": "abs",
    "rcunaryact(abs)": "abs",
}


def execute_mode1_fused_region(
    backend: Any,
    stage: GenericFusionStage,
    tensors: Sequence[Any],
    *,
    group: Any = None,
) -> Any | None:
    """Dispatch a certified Mode 1 fused kernel when exposed in ``backend._capabilities``.

    Returns the output tensor if a Mode 1 kernel executed, or ``None`` if the
    current ``multigpu_core`` binary does not expose the matching subcommand
    (allowing clean fallback to Mode 2 dual-stream overlap or Path B).
    """
    caps: frozenset[str] = getattr(backend, "_capabilities", frozenset())

    # Existing certified TF32 GEMM+ReduceScatter kernel
    if stage.op == "FsFusedGemmRS" and "tp_gemm_rs_tf32_bk32" in caps and len(tensors) >= 2:
        a, b = tensors[0], tensors[1]
        if (
            a.dtype == torch.float32
            and b.dtype == torch.float32
            and bool(torch.backends.cuda.matmul.allow_tf32)
            and a.dim() == 2
            and b.dim() == 2
        ):
            m, k = int(a.shape[0]), int(a.shape[1])
            n = int(b.shape[1])
            pg, _rk, ws, _key = backend._resolve_group(group)
            if ws > 1 and m % (ws * 64) == 0 and n % 64 == 0 and k % 32 == 0:
                return backend.gemm_reduce_scatter_tf32(a, b, group=pg)

    coll_name = str(stage.params.get("collective", stage.op))
    subcmd = _MODE1_SUBCMD_BY_COLLECTIVE.get(coll_name)
    if subcmd is None and coll_name in ("fused_region_allgather", "fused_region_alltoall", "fused_region_allreduce"):
        subcmd = coll_name
    if subcmd is None or subcmd not in caps or not tensors:
        return None

    # Route compound regions & allreduce directly through certified backend.fused_* helpers
    raw_region = (
        stage.region_kind.value
        if stage.region_kind is not None
        else str(stage.params.get("region", stage.params.get("region_op", "id")))
    )
    reg_l = raw_region.strip().lower()

    if subcmd == "fused_region_allreduce":
        pro_reg = str(stage.params.get("pro_reg", stage.params.get("pro_region", _MODE1_ELEMWISE_REGIONS.get(reg_l, "id"))))
        epi_reg = str(stage.params.get("epi_reg", stage.params.get("epi_region", "id")))
        rop = str(stage.reduce_op or stage.params.get("reduce_op", "sum")).lower()
        return backend.fused_allreduce_region(
            tensors[0],
            pro_reg=pro_reg,
            epi_reg=epi_reg,
            reduce_op=rop,
            scale=float(stage.params.get("scale", 1.0)),
            bias=float(stage.params.get("bias", 0.0)),
            group=group,
        )

    if reg_l in ("rope", "rope_pair", "rcropepair") and subcmd == "fused_region_allgather" and len(tensors) >= 4:
        return backend.fused_rope_allgather(tensors[0], tensors[1], tensors[2], tensors[3], group=group)

    if reg_l in ("adam", "fused_adam", "fused_adam_step", "rcfusedadamstep") and subcmd == "fused_region_allgather" and len(tensors) >= 4:
        return backend.fused_adam_allgather(
            tensors[0],
            tensors[1],
            tensors[2],
            tensors[3],
            float(stage.params.get("lr", 1e-3)),
            float(stage.params.get("beta1", 0.9)),
            float(stage.params.get("beta2", 0.999)),
            float(stage.params.get("eps", 1e-8)),
            int(stage.params.get("step", 1)),
            mutate_state=bool(stage.params.get("mutate_state", False)),
            group=group,
        )

    if reg_l in ("fp8_dequant", "block_fp8_dequant", "rcblockfp8dequant") and len(tensors) >= 2:
        bs = int(stage.params.get("block_size", 128))
        out_dt = _resolve_torch_dtype(stage.params.get("out_dtype", "float32" if subcmd == "fused_region_alltoall" else "bfloat16"))
        if subcmd == "fused_region_alltoall":
            return backend.fused_alltoall_fp8_dequant(tensors[0], tensors[1], bs, out_dtype=out_dt, group=group)
        if subcmd == "fused_region_allgather":
            return backend.fused_allgather_fp8_dequant(tensors[0], tensors[1], bs, out_dtype=out_dt, group=group)

    # Elemwise fused_region_allgather / fused_region_alltoall (9-arg ABI matching multigpu_cli.ml)
    elem_reg = _MODE1_ELEMWISE_REGIONS.get(reg_l)
    if elem_reg is None:
        return None
    in_t = tensors[0]
    if not in_t.is_cuda or not _is_float_mode1_dtype(in_t.dtype):
        return None
    pg, rk, ws, _key = backend._resolve_group(group)
    if ws <= 1 or ws > 8:
        return None
    dev = int(in_t.device.index)
    pool = backend._get_pool_resolved(pg, rk, ws, _key, dev)
    if not isinstance(pool, _SymmetricStagingPool):
        return None

    dt_tag = backend._float_dtype_tag(in_t.dtype)
    elem_size = int(in_t.element_size())
    n_elems = int(in_t.numel())
    if subcmd == "fused_region_alltoall":
        if n_elems % ws != 0 or in_t.dim() < 1 or int(in_t.shape[0]) % ws != 0:
            return None
        count_arg = n_elems // ws
        default_out_shape = tuple(in_t.shape)
        stg_bytes = max(n_elems * elem_size, 16)
    else:
        count_arg = n_elems
        default_out_shape = (ws * int(in_t.shape[0]), *in_t.shape[1:]) if in_t.dim() >= 1 else (ws,)
        stg_bytes = max(ws * n_elems * elem_size, 16)

    out_shape = tuple(stage.params.get("output_shape", default_out_shape))
    blocks = int(stage.params.get("blocks", 16))
    threads = int(stage.params.get("threads", 256))
    scale_f32 = float(stage.params.get("scale", 1.0))
    bias_f32 = float(stage.params.get("bias", 0.0))

    art, loaded, num_ch, req_ep = backend._get_hot_kernel(
        (dev, f"{subcmd}:{elem_reg}", ws, dt_tag, blocks, threads),
        lambda: ["compile", subcmd, str(ws), "16", str(blocks), str(threads), dt_tag, elem_reg],
        group=pg,
        pool=pool,
        default_max_ep=2,
    )
    out_t = torch.empty(out_shape, dtype=in_t.dtype, device=in_t.device)
    pair, bidx = pool.get_stg_bank_pair(stg_bytes)
    stg = pair.stg_allocs[bidx]
    sig_alloc, ep_mgr, ep_base = pool.acquire_signal_epoch(num_channels=num_ch, required_max_ep=req_ep)
    in_c = in_t if in_t.is_contiguous() else in_t.contiguous()
    kernel_args = [
        ("pointer", int(in_c.data_ptr())),
        ("pointer", stg.peer_table_ptr),
        ("pointer", sig_alloc.peer_table_ptr),
        ("pointer", int(out_t.data_ptr())),
        ("i32", rk),
        ("i32", ep_base),
        ("i64", int(count_arg)),
        ("f32", scale_f32),
        ("f32", bias_f32),
    ]
    backend._fast_launch_generic(pool, art, loaded, kernel_args, ep_mgr, bank_idx=bidx)
    backend._stats.record_certified(f"{subcmd}:{elem_reg}", fused=True)
    return out_t


# ---------------------------------------------------------------------------
# Mode 2 Dual-Stream Chunked Overlap Executors (DualStreamOverlap.v contract)
# ---------------------------------------------------------------------------


def execute_dual_stream_consumer_pipe(
    backend: Any,
    local_shard: Any,
    compute_fn: Callable[[Any], Any],
    *,
    collective: str = "all_gather",
    dim: int = 0,
    num_chunks: int | None = None,
    group: Any = None,
) -> Any:
    """Execute Mode 2 ``AllGather(dim=0) |> Compute`` with dual-stream compute-comm overlap.

    Precondition (enforced by ``check_fusion_axis_soundness``):
    ``compute_fn`` must be ``AxisIndependent`` along ``dim`` (e.g., ``GEMM(A, B)``
    where ``A`` is gathered along M-dim ``0``).

    Schedule (enforcing ``DualStreamOverlap.v`` 2-tier handoff + event discipline):
    - When ``num_chunks is None`` (or ``1``):
      1. Launch async ``all_gather_into_tensor(gathered, local_shard, async_op=True)``
         on high-priority ``pool.comm_stream`` (1 collective launch, non-cooperative).
      2. IMMEDIATELY compute ``local_out = compute_fn(local_shard)`` on ``caller_stream``
         for this rank's own shard while NVLink transfers remote shards!
      3. Wait for ``comm_work.wait()`` (pure GPU-side ``cuStreamWaitEvent``).
      4. Compute remote shard(s) on ``caller_stream`` and assemble in rank order ``0..ws-1``.
    - When ``num_chunks >= 2`` and ``local_shard.shape[dim] % num_chunks == 0``:
      Pipelines ``num_chunks`` micro-batches across ``comm_stream`` and ``caller_stream``:
      while ``caller_stream`` computes chunk ``c``, ``comm_stream`` gathers chunk ``c + 1``.
    """
    pg, rk, ws, _key = backend._resolve_group(group)
    if ws == 1:
        return compute_fn(local_shard)
    if collective not in ("all_gather", "all_gather_into_tensor"):
        raise ValueError(f"Unsupported consumer_pipe collective: {collective!r}")
    if dim != 0:
        raise ValueError(f"execute_dual_stream_consumer_pipe currently supports dim=0, got dim={dim}")

    shard_c = local_shard if local_shard.is_contiguous() else local_shard.contiguous()
    shard_rows = int(shard_c.shape[0])

    # Strategy B: K-chunk pipelined overlap (num_chunks >= 2)
    if num_chunks is not None and num_chunks >= 2 and shard_rows % num_chunks == 0:
        k = int(num_chunks)
        micro_shards = [t.contiguous() for t in shard_c.chunk(k, dim=0)]
        chunk_rows = shard_rows // k
        gathered_bufs = [
            torch.empty((ws, chunk_rows, *shard_c.shape[1:]), dtype=shard_c.dtype, device=shard_c.device)
            for _ in range(k)
        ]
        works: list[Any] = [None] * k
        # Kick off chunk 0 async gather on comm_stream
        works[0] = backend.all_gather_into_tensor(gathered_bufs[0], micro_shards[0], group=pg, async_op=True)

        out_grid: list[Any] = [None] * k
        for c in range(k):
            if c + 1 < k:
                works[c + 1] = backend.all_gather_into_tensor(
                    gathered_bufs[c + 1], micro_shards[c + 1], group=pg, async_op=True
                )
            works[c].wait()
            flat_in = gathered_bufs[c].reshape(ws * chunk_rows, *shard_c.shape[1:])
            out_c = compute_fn(flat_in)
            out_grid[c] = out_c.reshape(ws, -1, *out_c.shape[1:])

        # Reassemble [ws, k, out_chunk_rows, ...] -> [ws * out_shard_rows, ...]
        full_out = torch.cat(out_grid, dim=1)
        return full_out.reshape(ws * full_out.shape[1], *full_out.shape[2:])

    # Strategy A: Zero-extra-launch overlap (overlap local shard compute with single async AllGather!)
    gathered = torch.empty((ws, shard_rows, *shard_c.shape[1:]), dtype=shard_c.dtype, device=shard_c.device)
    work = backend.all_gather_into_tensor(gathered, shard_c, group=pg, async_op=True)
    # Overlap local shard compute on caller_stream while comm_stream gathers remote shards
    local_out = compute_fn(shard_c)
    work.wait()

    if ws == 2:
        remote_rk = 1 - rk
        remote_out = compute_fn(gathered[remote_rk])
        ordered = (local_out, remote_out) if rk == 0 else (remote_out, local_out)
        return torch.cat(ordered, dim=0)

    # ws > 2: compute all remote shards in one batched call and interleave local_out at rk
    remote_indices = [r for r in range(ws) if r != rk]
    remote_in = torch.cat([gathered[r] for r in remote_indices], dim=0)
    remote_out_all = compute_fn(remote_in)
    per_shard_out = int(local_out.shape[0])
    pieces: list[Any] = []
    rem_pos = 0
    for r in range(ws):
        if r == rk:
            pieces.append(local_out)
        else:
            pieces.append(remote_out_all[rem_pos * per_shard_out : (rem_pos + 1) * per_shard_out])
            rem_pos += 1
    return torch.cat(pieces, dim=0)


def execute_dual_stream_allgather_k_gemm(
    backend: Any,
    a_local: Any,
    b: Any,
    *,
    num_chunks: int | None = None,
    group: Any = None,
) -> Any:
    """Execute Mode 2 ``AllGather(dim=1) |> GEMM(A_global, B)`` with exact K-accumulation order.

    Because ``axis=0`` (``M``) is ``AxisIndependent`` in both ``AllGather(cat_dim=1)`` and
    ``matmul(A_global, B)``:
    - For large GEMMs (``M >= 2048`` and ``A_global >= 8 MiB``) or explicit ``num_chunks >= 2``:
      pipelines ``C`` row blocks along ``M`` (overlapping ``comm_stream`` ``async_allgather_bytes``
      of chunk ``c + 1`` with ``caller_stream`` ``cat + matmul`` of chunk ``c``).
    - For small/medium GEMMs below the chunking amortization threshold: runs a single
      non-cooperative ``async_allgather_bytes`` directly into a contiguous ``(ws, M, K_local)``
      buffer (eliminating list-gather D2D copies) followed by a single cuBLAS GEMM.
    """
    pg, _rk, ws, _key = backend._resolve_group(group)
    if ws == 1:
        return torch.matmul(a_local, b)
    m, k_local = int(a_local.shape[0]), int(a_local.shape[1])
    total_a_bytes = ws * m * k_local * int(a_local.element_size())

    if num_chunks is not None:
        k_chunks = max(1, int(num_chunks))
    elif m >= 2048 and total_a_bytes >= 8 * 1024 * 1024:
        k_chunks = 2
    else:
        k_chunks = 1

    while k_chunks > 1 and m % k_chunks != 0:
        k_chunks -= 1
    if k_chunks <= 1:
        gathered = torch.empty((ws, m, k_local), dtype=a_local.dtype, device=a_local.device)
        backend.all_gather_into_tensor(gathered, a_local.contiguous(), group=pg, async_op=False)
        a_global = torch.cat(gathered.unbind(0), dim=1)
        return torch.matmul(a_global, b)

    chunk_m = m // k_chunks
    a_chunks = [t.contiguous() for t in a_local.chunk(k_chunks, dim=0)]
    gathered_bufs = [
        torch.empty((ws, chunk_m, k_local), dtype=a_local.dtype, device=a_local.device)
        for _ in range(k_chunks)
    ]
    works: list[Any] = [None] * k_chunks
    works[0] = backend.all_gather_into_tensor(gathered_bufs[0], a_chunks[0], group=pg, async_op=True)
    out_chunks: list[Any] = [None] * k_chunks
    for c in range(k_chunks):
        if c + 1 < k_chunks:
            works[c + 1] = backend.all_gather_into_tensor(
                gathered_bufs[c + 1], a_chunks[c + 1], group=pg, async_op=True
            )
        works[c].wait()
        a_global_c = torch.cat(gathered_bufs[c].unbind(0), dim=1)
        out_chunks[c] = torch.matmul(a_global_c, b)
    return torch.cat(out_chunks, dim=0)


def execute_dual_stream_producer_pipe(
    backend: Any,
    chunk_compute_fn: Callable[[int, int], Any],
    *,
    collective: str = "reduce_scatter_tensor",
    op: Any = None,
    num_chunks: int = 2,
    group: Any = None,
) -> Any:
    """Execute Mode 2 ``Compute |> ReduceScatter / AllGather`` with dual-stream chunked overlap.

    ``chunk_compute_fn(c, num_chunks)`` executes on ``caller_stream`` and returns
    chunk ``c``'s tensor to communicate:
    - For ``reduce_scatter_tensor``: returns a tensor of shape ``[ws, chunk_shard, ...]``
      (or ``[ws * chunk_shard, ...]``), where slice ``r`` belongs to rank ``r``'s output
      chunk ``c``.
    - For ``all_gather_into_tensor``: returns a tensor of shape ``[chunk_shard, ...]``.

    Schedule:
    For each chunk ``c`` in ``0 .. K-1``:
      1. Compute ``chunk_in`` on ``caller_stream``.
      2. Immediately enqueue async collective on high-priority ``pool.comm_stream``
         (which records ``ready_ev`` on ``caller_stream``, waits ``ready_ev`` on
         ``comm_stream``, calls ``record_stream(comm_stream)``, and runs non-cooperatively)
         while ``caller_stream`` IMMEDIATELY begins computing chunk ``c + 1``!
    Finally join ``caller_stream`` via GPU-side ``work.wait()`` on all works.
    """
    pg, _rk, ws, _key = backend._resolve_group(group)
    k = max(1, int(num_chunks))

    if ws == 1:
        parts = [chunk_compute_fn(c, k) for c in range(k)]
        return parts[0] if k == 1 else torch.cat(parts, dim=0)

    if collective not in ("reduce_scatter_tensor", "all_gather_into_tensor"):
        raise ValueError(f"Unsupported producer_pipe collective: {collective!r}")

    out_chunks: list[Any] = []
    works: list[Any] = []
    in_keepalive: list[Any] = []

    for c in range(k):
        chunk_in = chunk_compute_fn(c, k)
        chunk_in_c = chunk_in if chunk_in.is_contiguous() else chunk_in.contiguous()
        in_keepalive.append(chunk_in_c)
        if collective == "reduce_scatter_tensor":
            if int(chunk_in_c.shape[0]) % ws != 0:
                raise ValueError(
                    f"producer_pipe reduce_scatter chunk dim0={chunk_in_c.shape[0]} not divisible by ws={ws}"
                )
            out_shape = (int(chunk_in_c.shape[0]) // ws, *chunk_in_c.shape[1:])
            out_c = torch.empty(out_shape, dtype=chunk_in_c.dtype, device=chunk_in_c.device)
            w = backend.reduce_scatter_tensor(out_c, chunk_in_c, op=op, group=pg, async_op=True)
        else:
            out_shape = (ws, *chunk_in_c.shape)
            out_c = torch.empty(out_shape, dtype=chunk_in_c.dtype, device=chunk_in_c.device)
            w = backend.all_gather_into_tensor(out_c, chunk_in_c, group=pg, async_op=True)
        out_chunks.append(out_c)
        works.append(w)

    for w in works:
        if w is not None:
            w.wait()

    if collective == "reduce_scatter_tensor":
        return out_chunks[0] if k == 1 else torch.cat(out_chunks, dim=0)
    # all_gather_into_tensor: each out_c is [ws, chunk_shard, ...] -> cat along dim 1 -> [ws * shard, ...]
    merged = torch.cat(out_chunks, dim=1)
    return merged.reshape(ws * merged.shape[1], *merged.shape[2:])


def execute_dual_stream_ulysses_sdpa(
    backend: Any,
    q: Any,
    k: Any,
    v: Any,
    *,
    num_chunks: int = 2,
    group: Any = None,
    is_causal: bool = False,
    scale: float | None = None,
) -> Any:
    """Execute Mode 2 Ulysses ``AllToAll |> Head-Chunked SDPA |> AllToAll`` with dual-stream overlap.

    Inputs ``q, k, v`` have shape ``[B, S_local, H_total, D]`` (sequence-sharded across ``ws``).
    Because ``SDPA`` is strictly ``AxisIndependent`` along the head axis ``H``, we split
    ``H_total`` into ``K = num_chunks`` head groups and pipeline:
      - Pre-AllToAll of head-chunk ``c + 1`` (packed QKV in a SINGLE ``all_to_all_single``!)
        on high-priority ``pool.comm_stream``
      - Head-chunk ``c`` ``F.scaled_dot_product_attention`` on ``caller_stream``
      - Post-AllToAll of head-chunk ``c`` (scatter seq -> gather heads) on ``pool.comm_stream``!
    """
    pg, _rk, ws, _key = backend._resolve_group(group)
    b, s_local, h_total, d = (int(q.shape[0]), int(q.shape[1]), int(q.shape[2]), int(q.shape[3]))
    if ws == 1:
        qt = q.transpose(1, 2)
        kt = k.transpose(1, 2)
        vt = v.transpose(1, 2)
        return F.scaled_dot_product_attention(qt, kt, vt, is_causal=is_causal, scale=scale).transpose(1, 2).contiguous()

    if h_total % ws != 0:
        raise ValueError(f"Ulysses SDPA requires H_total={h_total} divisible by world_size={ws}")

    eff_chunks = max(1, int(num_chunks))
    while eff_chunks > 1 and h_total % (ws * eff_chunks) != 0:
        eff_chunks -= 1

    h_chunk = h_total // eff_chunks
    h_local = h_chunk // ws
    s_full = s_local * ws

    # Pre-split Q, K, V along head dim=2 into eff_chunks slices
    q_chunks = q.split(h_chunk, dim=2)
    k_chunks = k.split(h_chunk, dim=2)
    v_chunks = v.split(h_chunk, dim=2)

    def _pack_qkv_for_a2a(qc: Any, kc: Any, vc: Any) -> Any:
        # Stack Q,K,V -> [3, B, S_local, ws, H_local, D] -> [ws, 3, B, S_local, H_local, D]
        qkv = torch.stack((qc, kc, vc), dim=0)
        return (
            qkv.reshape(3, b, s_local, ws, h_local, d)
            .permute(3, 0, 1, 2, 4, 5)
            .contiguous()
        )

    pre_recv: list[Any] = [None] * eff_chunks
    pre_works: list[Any] = [None] * eff_chunks
    post_recv: list[Any] = [None] * eff_chunks
    post_works: list[Any] = [None] * eff_chunks
    keepalive: list[Any] = []

    def _launch_pre(c: int) -> None:
        packed = _pack_qkv_for_a2a(q_chunks[c], k_chunks[c], v_chunks[c])
        recv = torch.empty_like(packed)
        keepalive.append(packed)
        pre_recv[c] = recv
        pre_works[c] = backend.all_to_all_single(recv, packed, group=pg, async_op=True)

    _launch_pre(0)

    for c in range(eff_chunks):
        if c + 1 < eff_chunks:
            _launch_pre(c + 1)

        pre_works[c].wait()
        # recv shape: [ws, 3, B, S_local, H_local, D] -> [3, B, H_local, ws * S_local, D]
        qkv_full = (
            pre_recv[c]
            .permute(1, 2, 4, 0, 3, 5)
            .reshape(3, b, h_local, s_full, d)
        )
        attn_out = F.scaled_dot_product_attention(
            qkv_full[0], qkv_full[1], qkv_full[2],
            is_causal=is_causal,
            scale=scale,
        )
        # attn_out: [B, H_local, ws * S_local, D] -> scatter seq -> [ws, B, S_local, H_local, D]
        post_send = (
            attn_out.reshape(b, h_local, ws, s_local, d)
            .permute(2, 0, 3, 1, 4)
            .contiguous()
        )
        post_buf = torch.empty_like(post_send)
        keepalive.append(post_send)
        post_recv[c] = post_buf
        post_works[c] = backend.all_to_all_single(post_buf, post_send, group=pg, async_op=True)

    out_chunks: list[Any] = []
    for c in range(eff_chunks):
        post_works[c].wait()
        # post_recv[c]: [ws, B, S_local, H_local, D] -> [B, S_local, ws * H_local, D]
        out_c = (
            post_recv[c]
            .permute(1, 2, 0, 3, 4)
            .reshape(b, s_local, h_chunk, d)
        )
        out_chunks.append(out_c)

    if eff_chunks == 1:
        return out_chunks[0].contiguous()
    return torch.cat(out_chunks, dim=2).contiguous()


# ---------------------------------------------------------------------------
# Public Transparent Wrapper: compile_sharded_function
# ---------------------------------------------------------------------------


def _cache_key_elem(v: Any, *, bucket_pos_int: bool = False) -> Any:
    """Recursively hashable cache-key element distinguishing types (bool vs int, containers, tensors)."""
    if torch is not None and isinstance(v, torch.Tensor):
        return ("T", tuple(v.shape), v.dtype, tuple(v.stride()), v.device.type)
    if isinstance(v, bool):
        return ("bool", v)
    if isinstance(v, int):
        if bucket_pos_int and v >= 1:
            return ("int_pos", True)
        return ("int", v)
    if isinstance(v, float):
        # P1-A: Keep exact float values in cache keys so changing scalar float
        # arguments (e.g. positional scale in ulysses_sdpa) never reuse stale plans.
        return ("float", float(v))
    if isinstance(v, str):
        return ("str", v)
    if v is None:
        return ("None",)
    if isinstance(v, list):
        return ("list", tuple(_cache_key_elem(x) for x in v))
    if isinstance(v, tuple):
        return ("tuple", tuple(_cache_key_elem(x) for x in v))
    if isinstance(v, dict):
        return ("dict", tuple((str(k), _cache_key_elem(val, bucket_pos_int=(k == "step"))) for k, val in sorted(v.items(), key=lambda kv: str(kv[0]))))
    if dist is not None and getattr(dist, "ProcessGroup", None) is not None and isinstance(v, dist.ProcessGroup):
        if dist.is_initialized() and getattr(dist, "group", None) is not None and v is dist.group.WORLD:
            return ("pg", "WORLD")
        return ("pg", id(v))
    return ("obj", type(v).__name__)


def _make_cache_key(
    fn_id: int,
    args: Sequence[Any],
    kwargs: Mapping[str, Any],
    world_size: int,
    *,
    step_pos_idx: int | None = None,
    can_bucket_step: bool = True,
) -> tuple[Any, ...]:
    a_sig = tuple(
        _cache_key_elem(a, bucket_pos_int=(can_bucket_step and step_pos_idx is not None and idx == step_pos_idx))
        for idx, a in enumerate(args)
    )
    if kwargs:
        kw_sig = tuple(
            (k, _cache_key_elem(kwargs[k], bucket_pos_int=(can_bucket_step and k == "step")))
            for k in sorted(kwargs.keys())
        )
    else:
        kw_sig = ()
    return (fn_id, a_sig, kw_sig, int(world_size))


_STRUCTURAL_PATH_B_REFUSALS = frozenset(
    {
        "rank_dependent_control_flow_ast",
    }
)


class CompiledShardedFunction:
    """Cached wrapper returned by :func:`compile_sharded_function`."""

    def __init__(
        self,
        fn: Callable[..., Any],
        *,
        backend: Any = None,
        world_size: int | None = None,
        num_chunks: int | None = None,
        enable_mode1: bool = True,
        enable_mode2: bool = True,
        max_cache_entries: int = 256,
    ) -> None:
        self._fn = fn
        self._fn_id = id(fn)
        self._backend = backend
        self._explicit_world_size = world_size
        self._cached_ws: int | None = int(world_size) if world_size is not None else None
        self._num_chunks = num_chunks
        self._enable_mode1 = bool(enable_mode1)
        self._enable_mode2 = bool(enable_mode2)
        self._max_cache_entries = max(1, int(max_cache_entries))
        self._plan_cache: dict[tuple[Any, ...], GenericFusionPlan | str] = {}
        self._fallback_keys: set[tuple[Any, ...]] = set()
        self._permanent_path_b: bool = False
        self._step_pos_idx, self._can_bucket_step = _inspect_step_param_info(fn)
        self.cache_hits: int = 0
        self.cache_misses: int = 0

    @property
    def plan_cache(self) -> dict[tuple[Any, ...], GenericFusionPlan | str]:
        return self._plan_cache

    def _resolve_ws_fast(self, group: Any = None) -> int:
        if group is None and self._cached_ws is not None:
            return self._cached_ws
        if self._explicit_world_size is not None:
            return int(self._explicit_world_size)
        if dist is not None and dist.is_initialized():
            ws = int(dist.get_world_size(group))
            if group is None:
                self._cached_ws = ws
            return ws
        return 1

    def _resolve_ws_and_rank(self, group: Any = None) -> tuple[int, int]:
        ws = self._resolve_ws_fast(group)
        rk = int(dist.get_rank(group)) if (dist is not None and dist.is_initialized()) else 0
        return ws, rk

    def _cache_put(self, key: tuple[Any, ...], value: GenericFusionPlan | str) -> None:
        if key not in self._plan_cache and len(self._plan_cache) >= self._max_cache_entries:
            evicted = next(iter(self._plan_cache))
            self._plan_cache.pop(evicted, None)
            self._fallback_keys.discard(evicted)
        self._plan_cache[key] = value

    def __call__(self, *args: Any, **kwargs: Any) -> Any:
        # Zero-overhead static passthrough (also preserves autograd identically since it calls self._fn directly!)
        if self._permanent_path_b:
            self.cache_hits += 1
            return self._fn(*args, **kwargs)

        # Soundness Gate (P0-4a): Autograd check FIRST before ANY cache lookup!
        if torch is not None and torch.is_grad_enabled() and _any_tensor_requires_grad(args, kwargs):
            return self._fn(*args, **kwargs)

        group = kwargs.get("group", None)
        ws = self._resolve_ws_fast(group)
        key = _make_cache_key(
            self._fn_id,
            args,
            kwargs,
            ws,
            step_pos_idx=self._step_pos_idx,
            can_bucket_step=self._can_bucket_step,
        )

        if key in self._fallback_keys:
            self.cache_hits += 1
            return self._fn(*args, **kwargs)

        cached = self._plan_cache.get(key)
        if cached is not None:
            self.cache_hits += 1
            if cached == "PATH_B_FALLBACK":
                self._fallback_keys.add(key)
                return self._fn(*args, **kwargs)
            handled, res = self._execute_plan(cached, args, kwargs, ws)
            if not handled:
                self._fallback_keys.add(key)
            return res

        # Cache miss: trace & verify rank-independence locally (no conditional orig_ar -> zero deadlock/crash!)
        self.cache_misses += 1
        rk = int(dist.get_rank(group)) if (dist is not None and dist.is_initialized()) else 0
        caps = getattr(self._backend, "_capabilities", None) if self._backend is not None else None
        core_path = getattr(self._backend, "core_path", None) if self._backend is not None else None
        plan = trace_and_plan_generic_fusion(
            self._fn,
            args,
            kwargs,
            world_size=ws,
            rank=rk,
            core_path=core_path,
            capabilities=caps,
        )

        if not plan.admitted:
            # P1-4: Only latch _permanent_path_b on genuinely function-level static AST
            # refusals (independent of argument shapes/dtypes/groups). Shape/dtype/trace
            # refusals are cached per-key in _fallback_keys so later fusible calls still fuse!
            if plan.refusal_reason in _STRUCTURAL_PATH_B_REFUSALS and not self._plan_cache:
                self._permanent_path_b = True
            self._cache_put(key, "PATH_B_FALLBACK")
            self._fallback_keys.add(key)
            return self._fn(*args, **kwargs)

        self._cache_put(key, plan)
        handled, res = self._execute_plan(plan, args, kwargs, ws)
        if not handled:
            self._fallback_keys.add(key)
        return res

    @staticmethod
    def _fetch_slot(slot: int | str, args: Sequence[Any], kwargs: Mapping[str, Any]) -> Any:
        return args[slot] if isinstance(slot, int) else kwargs[slot]

    def _execute_plan(
        self,
        plan: GenericFusionPlan,
        args: Sequence[Any],
        kwargs: Mapping[str, Any],
        ws: int,
    ) -> tuple[bool, Any]:
        backend = self._backend
        if backend is None:
            from kcert.dist.backend import get_default_backend

            backend = get_default_backend()
            self._backend = backend

        group = kwargs.get("group", None)
        caps: frozenset[str] = getattr(backend, "_capabilities", frozenset())
        pattern = str(plan.params.get("pattern", ""))
        arg_slots: Mapping[str, Any] = plan.params.get("arg_slots") or {}
        tensor_args = [a for a in (*args, *kwargs.values()) if torch is not None and isinstance(a, torch.Tensor)]
        is_ipc_cuda = (
            getattr(backend, "transport", "nvlink") != "ibgda"
            and bool(tensor_args)
            and all(t.is_cuda for t in tensor_args)
            and 1 < ws <= 8
        )

        # --- Certified Mode 1 In-Kernel Fused Region Dispatch ---
        if self._enable_mode1 and is_ipc_cuda:
            if pattern == "rope_allgather" and "fused_region_allgather" in caps:
                q_loc = self._fetch_slot(arg_slots.get("q", 0), args, kwargs)
                k_loc = self._fetch_slot(arg_slots.get("k", 1), args, kwargs)
                cos_loc = self._fetch_slot(arg_slots.get("cos", 2), args, kwargs)
                sin_loc = self._fetch_slot(arg_slots.get("sin", 3), args, kwargs)
                # In bf16, PyTorch's unfused (q*cos)+(rot*sin) double-rounds both products to bf16
                # (1-ULP = 0.0625 around |x|~8), whereas fused FP32 RoPE rounds once; enable bf16
                # automatically only when explicitly requested via KCERT_MODE1_BF16_ROPE=1.
                allow_bf16_rope = os.environ.get("KCERT_MODE1_BF16_ROPE", "0") == "1"
                rope_dt_ok = (
                    q_loc.dtype in (torch.float32, torch.float16)
                    or (allow_bf16_rope and q_loc.dtype == torch.bfloat16)
                )
                if rope_dt_ok and q_loc.dtype == k_loc.dtype:
                    return True, backend.fused_rope_allgather(q_loc, k_loc, cos_loc, sin_loc, group=group)

            if pattern == "adam_allgather" and "fused_region_allgather" in caps:
                g_sh = self._fetch_slot(arg_slots.get("grad", 0), args, kwargs)
                w_sh = self._fetch_slot(arg_slots.get("master", 1), args, kwargs)
                m_sh = self._fetch_slot(arg_slots.get("exp_avg", 2), args, kwargs)
                v_sh = self._fetch_slot(arg_slots.get("exp_avg_sq", 3), args, kwargs)
                if _is_float_mode1_dtype(w_sh.dtype):
                    lr = self._fetch_slot(arg_slots.get("lr", 4), args, kwargs)
                    beta1 = self._fetch_slot(arg_slots.get("beta1", 5), args, kwargs)
                    beta2 = self._fetch_slot(arg_slots.get("beta2", 6), args, kwargs)
                    eps = self._fetch_slot(arg_slots.get("eps", 7), args, kwargs)
                    step = self._fetch_slot(arg_slots.get("step", 8), args, kwargs)
                    return True, backend.fused_adam_allgather(
                        g_sh, w_sh, m_sh, v_sh,
                        float(lr), float(beta1), float(beta2), float(eps), int(step),
                        mutate_state=bool(plan.params.get("mutate_state", False)),
                        group=group,
                    )

            if pattern == "fp8_dequant_alltoall" and "fused_region_alltoall" in caps:
                local_y = self._fetch_slot(arg_slots.get("local_y", 0), args, kwargs)
                local_s = self._fetch_slot(arg_slots.get("local_s", 1), args, kwargs)
                bs_slot = arg_slots.get("block_size")
                if bs_slot is not None:
                    bs = int(self._fetch_slot(bs_slot, args, kwargs))
                else:
                    bs = int(kwargs.get("block_size", plan.params.get("block_size", 128)))
                out_dt = _resolve_torch_dtype(plan.params.get("out_dtype", "float32"))
                if out_dt is not None:
                    return True, backend.fused_alltoall_fp8_dequant(
                        local_y, local_s, bs, out_dtype=out_dt, group=group
                    )

            if pattern == "fp8_allgather_params" and "fused_region_allgather" in caps:
                flat_param_shard = self._fetch_slot(arg_slots.get("flat_param_shard", 0), args, kwargs)
                amax_history = self._fetch_slot(arg_slots.get("amax_history", 1), args, kwargs)
                if _is_float_mode1_dtype(flat_param_shard.dtype):
                    p = int(flat_param_shard.numel())
                    cur_abs_max = flat_param_shard.abs().max().to(torch.float32)
                    updated_hist = torch.roll(amax_history, shifts=-1, dims=0)
                    updated_hist[-1] = cur_abs_max.to(dtype=updated_hist.dtype)
                    scale = updated_hist.max().clamp(min=1e-12).to(torch.float32) / 448.0
                    q = (flat_param_shard.float() / scale).to(torch.float8_e4m3fn)
                    full = backend.fused_allgather_fp8_dequant(
                        q, scale.reshape(1), block_size=max(1, p),
                        out_dtype=flat_param_shard.dtype, group=group,
                    )
                    return True, (full, updated_hist)

            if pattern == "gemm_reducescatter" and "tp_gemm_rs_tf32_bk32" in caps:
                a_loc = self._fetch_slot(arg_slots.get("a", 0), args, kwargs)
                b_loc = self._fetch_slot(arg_slots.get("b", 1), args, kwargs)
                if (
                    a_loc.dtype == torch.float32
                    and b_loc.dtype == torch.float32
                    and bool(torch.backends.cuda.matmul.allow_tf32)
                    and a_loc.dim() == 2
                    and b_loc.dim() == 2
                ):
                    m_v, k_v = int(a_loc.shape[0]), int(a_loc.shape[1])
                    kb_v, n_v = int(b_loc.shape[0]), int(b_loc.shape[1])
                    if k_v == kb_v and m_v % (64 * ws) == 0 and n_v % 64 == 0 and k_v % 32 == 0:
                        return True, backend.gemm_reduce_scatter_tf32(a_loc, b_loc, group=group)

        # --- Certified Mode 2 Dual-Stream Overlap Dispatch ---
        if self._enable_mode2 and is_ipc_cuda:
            if pattern == "gemm_reducescatter":
                a_loc = self._fetch_slot(arg_slots.get("a", 0), args, kwargs)
                b_loc = self._fetch_slot(arg_slots.get("b", 1), args, kwargs)
                m_v, n_v = int(a_loc.shape[0]), int(b_loc.shape[1])
                k_ch = self._num_chunks or 2
                if (
                    m_v >= 2048
                    and m_v % (k_ch * ws) == 0
                    and m_v * n_v * int(a_loc.element_size()) >= 4 * 1024 * 1024
                ):
                    shard_rows = m_v // ws

                    def _chunk_gemm(c: int, k_chunks: int) -> Any:
                        cs = shard_rows // k_chunks
                        a_slices = [
                            a_loc[r * shard_rows + c * cs : r * shard_rows + (c + 1) * cs]
                            for r in range(ws)
                        ]
                        return torch.matmul(torch.cat(a_slices, dim=0), b_loc)

                    return True, execute_dual_stream_producer_pipe(
                        backend, _chunk_gemm,
                        collective="reduce_scatter_tensor",
                        op=dist.ReduceOp.SUM,
                        num_chunks=k_ch,
                        group=group,
                    )

            if pattern == "allgather_dim0_gemm":
                a_loc = self._fetch_slot(arg_slots.get("a", 0), args, kwargs)
                b_mat = self._fetch_slot(arg_slots.get("b", 1), args, kwargs)
                return True, execute_dual_stream_consumer_pipe(
                    backend, a_loc, lambda x: torch.matmul(x, b_mat),
                    num_chunks=self._num_chunks,
                    group=group,
                )

            if pattern == "allgather_k_gemm":
                a_loc = self._fetch_slot(arg_slots.get("a", 0), args, kwargs)
                b_mat = self._fetch_slot(arg_slots.get("b", 1), args, kwargs)
                return True, execute_dual_stream_allgather_k_gemm(
                    backend, a_loc, b_mat,
                    num_chunks=self._num_chunks,
                    group=group,
                )

            if plan.pipe_kind == "FgsUlyssesSDPA":
                q = self._fetch_slot(arg_slots.get("q", 0), args, kwargs)
                k = self._fetch_slot(arg_slots.get("k", 1), args, kwargs)
                v = self._fetch_slot(arg_slots.get("v", 2), args, kwargs)
                k_ch = self._num_chunks or 2
                if (
                    q.dim() == 4 and k.dim() == 4 and v.dim() == 4
                    and q.shape == k.shape == v.shape
                    and int(q.shape[2]) % ws == 0
                ):
                    is_causal = bool(
                        kwargs.get("is_causal", kwargs.get("causal", plan.params.get("is_causal", False)))
                    )
                    scale_slot = arg_slots.get("scale")
                    if scale_slot is not None:
                        scale = self._fetch_slot(scale_slot, args, kwargs)
                    else:
                        scale = kwargs.get("scale", kwargs.get("softmax_scale", plan.params.get("scale", None)))
                    return True, execute_dual_stream_ulysses_sdpa(
                        backend,
                        q,
                        k,
                        v,
                        num_chunks=k_ch,
                        group=group,
                        is_causal=is_causal,
                        scale=scale,
                    )

        # Safe default: execute original function under Path B (high-priority comm_stream active!)
        return False, self._fn(*args, **kwargs)


def compile_sharded_function(
    fn: Callable[..., Any],
    *,
    backend: Any = None,
    world_size: int | None = None,
    num_chunks: int | None = None,
    enable_mode1: bool = True,
    enable_mode2: bool = True,
) -> CompiledShardedFunction:
    """Wrap any PyTorch distributed ``solution(*args)`` with generic FX fusion + Path B safety."""
    return CompiledShardedFunction(
        fn,
        backend=backend,
        world_size=world_size,
        num_chunks=num_chunks,
        enable_mode1=enable_mode1,
        enable_mode2=enable_mode2,
    )


__all__ = [
    "AxisRole",
    "AxisSpec",
    "CompiledShardedFunction",
    "FusionMode",
    "FusionSoundnessDecision",
    "GENERIC_IR_SCHEMA",
    "GenericFusionPlan",
    "GenericFusionStage",
    "GenericFusionValidationResult",
    "RegionComputeKind",
    "check_fusion_axis_soundness",
    "compile_sharded_function",
    "detect_mode1_region_kind",
    "execute_dual_stream_allgather_k_gemm",
    "execute_dual_stream_consumer_pipe",
    "execute_dual_stream_producer_pipe",
    "execute_dual_stream_ulysses_sdpa",
    "execute_mode1_fused_region",
    "join_axis_specs",
    "propagate_aten_axis_roles",
    "propagate_op_axis_roles",
    "trace_and_plan_generic_fusion",
    "validate_generic_fusion_ir",
]
