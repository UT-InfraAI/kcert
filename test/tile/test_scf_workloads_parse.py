#!/usr/bin/env python3
"""Parse, binder-shape, API, and source_core admission tests for generic Tile workloads.

Verifies:
1. ``kcert.tile`` generic API: ``VALID_TILE_POLICIES`` (``"exact"``, ``"bounded"``),
   rejection of legacy ``trn1-*`` / ``trn2-*`` / ``tpu-*`` policies, ``TileSchedule``
   validation & JSON serialization matching ``TileSchedulePasses.tile_schedule_spec``,
   and ``lower_tile`` routing to ``Session.lower_subgraph(..., family="tile.compile")``.
2. Every single-stage and multi-stage ``scf.for`` workload builder in
   ``test/tile/scf_workloads.py`` parses cleanly through both
   ``kcert.program.parse_program_mlir`` (multi-stage ``@pipeline``) and
   ``kcert._mlir_parser.normalize_source`` (canonical single-stage generic MLIR),
   and matches the exact normalized ``scf.for`` loop nests, ``iter_args`` folds,
   affine ops, ``kcert.arithmetic`` attributes, and producer-consumer edges
   expected by ``src/analyses/tile/TileSliceCompiler.v``.
3. When ``mlir-opt`` and ``source_core`` are available, every generated workload
   passes real ``Session(mlir, contract, target=...)`` admission across
   ``trn1@v0``, ``trn2@v0``, ``tpu_v5e@v0``, and ``tpu_v6e@v0`` (with FP8 E4M3FN
   admitted exclusively on ``trn2@v0``).
"""
from __future__ import annotations

from dataclasses import FrozenInstanceError, fields
import json
import os
from pathlib import Path
import re
import sys
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "test" / "tile"))

from kcert import Session  # noqa: E402
from kcert._mlir_parser import normalize_source  # noqa: E402
from kcert.contract import normalize_program_contract  # noqa: E402
from kcert.diagnostics import Rejected  # noqa: E402
from kcert.program import parse_program_mlir  # noqa: E402
from kcert.session import DEFAULT_CORE  # noqa: E402
from kcert.tile import (  # noqa: E402
    TILE_SUBGRAPH_FAMILY,
    VALID_TILE_POLICIES,
    TileSchedule,
    lower_tile,
    validate_tile_policy,
)
from runtime import toolchain  # noqa: E402
import scf_workloads as sw  # noqa: E402

TILE_TARGETS = ("trn1@v0", "trn2@v0", "tpu_v5e@v0", "tpu_v6e@v0")


def _has_mlir_opt() -> bool:
    try:
        pins = json.loads(toolchain.PINS.read_text(encoding="utf-8"))
        toolchain.tool_path("mlir_opt", pins)
        return True
    except Exception:
        return False


def _resolve_source_core() -> Path | None:
    env = os.environ.get("KCERT_SOURCE_CORE")
    if env:
        p = Path(env).resolve()
        return p if p.is_file() else None
    return DEFAULT_CORE if DEFAULT_CORE.is_file() else None


HAS_MLIR_OPT = _has_mlir_opt()
SOURCE_CORE = _resolve_source_core()


# ---------------------------------------------------------------------------
# AST Inspection Helpers (verifying exact TileSliceCompiler.v loop/op forms)
# ---------------------------------------------------------------------------

def _iter_ops(region: dict[str, Any]):
    for op in region.get("operations", []):
        yield op
        for sub in op.get("regions", []):
            yield from _iter_ops(sub)


def _max_for_depth(region: dict[str, Any]) -> int:
    best = 0
    for op in region.get("operations", []):
        if op["name"] == "scf.for":
            best = max(best, 1 + _max_for_depth(op["regions"][0]))
        else:
            for sub in op.get("regions", []):
                best = max(best, _max_for_depth(sub))
    return best


def _f32_fold_count(region: dict[str, Any]) -> int:
    count = 0
    for op in _iter_ops(region):
        if op["name"] == "scf.for" and [r[1] for r in op.get("results", [])] == ["f32"]:
            count += 1
    return count


def _store_count(region: dict[str, Any]) -> int:
    return sum(1 for op in _iter_ops(region) if op["name"] == "memref.store")


def _stage_op_names(stage_norm: dict[str, Any]) -> set[str]:
    return {op["name"] for op in _iter_ops(stage_norm["body"])}


def _extract_stage_as_gpu_mlir(program_mlir: str, callee: str) -> bytes:
    """Convert one ``func.func @callee(...)`` from a ``@pipeline`` module into a
    single-stage ``gpu.module`` for independent ``kcert._mlir_parser.normalize_source`` checking."""
    marker = f"  func.func @{callee}("
    start = program_mlir.find(marker)
    assert start != -1, f"Could not locate {marker!r}"
    brace_open = program_mlir.find("{", start)
    assert brace_open != -1
    depth = 0
    end = brace_open
    for idx in range(brace_open, len(program_mlir)):
        ch = program_mlir[idx]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                end = idx + 1
                break
    fn_text = program_mlir[start:end]
    header, body = fn_text.split("{", 1)
    gpu_header = re.sub(r"^\s*func\.func\s+@", "    gpu.func @", header).rstrip() + " kernel {"
    gpu_body = re.sub(r"\breturn\b", "gpu.return", body)
    return (
        "module attributes {gpu.container_module} {\n"
        "  gpu.module @device {\n"
        f"{gpu_header}{gpu_body}\n"
        "  }\n"
        "}\n"
    ).encode("ascii")


def _internal_edges(program_ir: dict[str, Any]) -> list[tuple[str, str]]:
    """Return ``(producer_stage_id, consumer_stage_id)`` edges over internal allocs."""
    bufs = program_ir["buffers"]
    writers: dict[int, str] = {}
    edges: list[tuple[str, str]] = []
    for st in program_ir["stages"]:
        for p in st["reads"]:
            arg = st["args"][p]
            if arg["kind"] == "buffer":
                bid = int(arg["buf"])
                if bufs[bid]["kind"] == "internal" and bid in writers:
                    edges.append((writers[bid], st["id"]))
        for p in st["writes"]:
            arg = st["args"][p]
            if arg["kind"] == "buffer":
                bid = int(arg["buf"])
                if bufs[bid]["kind"] == "internal":
                    writers[bid] = st["id"]
    return edges


# ---------------------------------------------------------------------------
# 1. kcert/tile.py Unit Tests
# ---------------------------------------------------------------------------

def test_tile_policy_validation_accepts_two_state_and_rejects_legacy() -> None:
    assert VALID_TILE_POLICIES == ("exact", "bounded")
    assert TILE_SUBGRAPH_FAMILY == "tile.compile"
    assert validate_tile_policy("exact") == "exact"
    assert validate_tile_policy("bounded") == "bounded"

    for bad_policy in (
        "trn1-bf16-matmul/v1",
        "trn1-rmsnorm-lut/v1",
        "trn2-lnc2-bf16-matmul/v1",
        "trn2-fp8-double-row/v1",
        "tpu-bf16-matmul/v1",
        "tpu-fused-sdpa/v1",
        "tf32-rne/v1",
        "",
        "approx",
    ):
        with pytest.raises(ValueError):
            validate_tile_policy(bad_policy)

    with pytest.raises(ValueError):
        validate_tile_policy(None)  # type: ignore[arg-type]


def test_tile_schedule_fields_immutability_and_serialization() -> None:
    expected_fields = (
        "superblock_m",
        "superblock_n",
        "double_buffer",
        "psum_banks",
        "hoist_readonly",
        "dual_engine_split",
        "offload_ve_to_se",
        "pack_128",
        "fuse_exp_scale",
        "spmd_lnc2",
        "fp8_double_row",
        "sbuf_ssa_unpin",
    )
    assert tuple(f.name for f in fields(TileSchedule)) == expected_fields

    default_sched = TileSchedule()
    params = default_sched.to_params()
    assert "dual_engine_split" not in params
    assert "symbol" not in params
    assert params["superblock_m"] == 1
    assert params["superblock_n"] == 1
    assert params["psum_banks"] == 1
    assert params["double_buffer"] is False
    assert json.loads(json.dumps(params)) == params

    rich_sched = TileSchedule(
        superblock_m=2,
        superblock_n=4,
        double_buffer=True,
        psum_banks=8,
        hoist_readonly=True,
        dual_engine_split=4,
        offload_ve_to_se=True,
        pack_128=True,
        fuse_exp_scale=True,
        spmd_lnc2=True,
        fp8_double_row=True,
        sbuf_ssa_unpin=True,
    )
    rich_params = rich_sched.to_params(symbol="fused_tile_kernel")
    assert rich_params["dual_engine_split"] == 4
    assert rich_params["symbol"] == "fused_tile_kernel"
    assert json.loads(json.dumps(rich_params)) == rich_params

    with pytest.raises(FrozenInstanceError):
        rich_sched.psum_banks = 4  # type: ignore[misc]


@pytest.mark.parametrize(
    "kwargs",
    [
        {"superblock_m": 0},
        {"superblock_m": -1},
        {"superblock_m": True},
        {"superblock_n": 0},
        {"psum_banks": 0},
        {"psum_banks": 9},
        {"psum_banks": False},
        {"dual_engine_split": -1},
        {"dual_engine_split": 9},
        {"dual_engine_split": True},
        {"double_buffer": 1},
        {"spmd_lnc2": "yes"},
    ],
)
def test_tile_schedule_rejects_invalid_values(kwargs: dict[str, Any]) -> None:
    with pytest.raises(ValueError):
        TileSchedule(**kwargs)


def test_tile_schedule_to_params_rejects_empty_symbol() -> None:
    sched = TileSchedule()
    with pytest.raises(ValueError):
        sched.to_params(symbol="")
    with pytest.raises(ValueError):
        sched.to_params(symbol="   ")


def test_lower_tile_routes_single_and_multistage_to_tile_compile() -> None:
    recorded: list[dict[str, Any]] = []

    class _SpySession:
        def lower_subgraph(self, family_or_stages, family=None, *, policy=None, **params):
            recorded.append(
                {
                    "stages": family_or_stages,
                    "family": family,
                    "policy": policy,
                    "params": params,
                }
            )
            return self

    spy = _SpySession()
    sched = TileSchedule(superblock_m=2, psum_banks=8, double_buffer=True)

    # Single-stage string
    res1 = lower_tile(spy, "gemm", schedule=sched, policy="bounded", symbol="k_gemm")  # type: ignore[arg-type]
    assert res1 is spy
    assert recorded[-1] == {
        "stages": "gemm",
        "family": "tile.compile",
        "policy": "bounded",
        "params": sched.to_params(symbol="k_gemm"),
    }

    # Multi-stage sequence
    res2 = lower_tile(spy, ["rmsnorm", "gemm"], policy="exact")  # type: ignore[arg-type]
    assert res2 is spy
    assert recorded[-1] == {
        "stages": ["rmsnorm", "gemm"],
        "family": "tile.compile",
        "policy": "exact",
        "params": TileSchedule().to_params(),
    }

    # Fail-closed API checks before hitting Session
    with pytest.raises(ValueError):
        lower_tile(spy, "gemm", policy="trn1-bf16-matmul/v1")  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        lower_tile(spy, [])  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        lower_tile(spy, "")  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        lower_tile(spy, "gemm", schedule={"psum_banks": 4})  # type: ignore[arg-type]


# ---------------------------------------------------------------------------
# 2. Comprehensive Workload Catalog (30 cases covering all 16 builders)
# ---------------------------------------------------------------------------

WORKLOAD_CASES: list[dict[str, Any]] = [
    # --- Single-stage contractions ---
    {
        "name": "gemm_bf16_f32",
        "build": lambda: sw.make_gemm_program(16, 32, 16, in_dtype="bf16", out_dtype="f32"),
        "stages": ["gemm"],
        "edges": [],
        "checks": {"gemm": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.extf", "arith.mulf", "arith.addf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "gemm_bf16_bf16_fma",
        "build": lambda: sw.make_gemm_program(16, 16, 16, in_dtype="bf16", out_dtype="bf16", use_fma=True),
        "stages": ["gemm"],
        "edges": [],
        "checks": {"gemm": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.extf", "math.fma", "arith.truncf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "gemm_transpose_lhs",
        "build": lambda: sw.make_gemm_program(16, 32, 16, in_dtype="bf16", out_dtype="f32", lhs_transposed=True),
        "stages": ["gemm"],
        "edges": [],
        "checks": {"gemm": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.extf", "arith.mulf", "arith.addf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "gemm_transpose_rhs",
        "build": lambda: sw.make_gemm_program(16, 32, 16, in_dtype="bf16", out_dtype="f32", rhs_transposed=True),
        "stages": ["gemm"],
        "edges": [],
        "checks": {"gemm": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.extf", "arith.mulf", "arith.addf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "gemm_fp8_e4m3fn",
        "build": lambda: sw.make_gemm_program(16, 32, 16, in_dtype="f8E4M3FN", out_dtype="f32"),
        "stages": ["gemm"],
        "edges": [],
        "checks": {"gemm": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.extf", "arith.mulf", "arith.addf"}}},
        "targets": ("trn2@v0",),
        "rejected_targets": ("trn1@v0", "tpu_v5e@v0", "tpu_v6e@v0"),
    },
    {
        "name": "gemm_f32_f32",
        "build": lambda: sw.make_gemm_program(16, 32, 16, in_dtype="f32", out_dtype="f32"),
        "stages": ["gemm"],
        "edges": [],
        "checks": {"gemm": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "bmm_bf16",
        "build": lambda: sw.make_bmm_program(2, 16, 32, 16, in_dtype="bf16", out_dtype="f32"),
        "stages": ["bmm"],
        "edges": [],
        "checks": {"bmm": {"depth": 4, "f32_folds": 1, "stores": 1, "ops": {"arith.extf", "arith.mulf", "arith.addf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "gemm_epilogue_relu",
        "build": lambda: sw.make_gemm_epilogue_program(16, 32, 16, has_bias=True, activation="relu"),
        "stages": ["gemm_epilogue"],
        "edges": [],
        "checks": {"gemm_epilogue": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.cmpf", "arith.select"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "gemm_epilogue_silu",
        "build": lambda: sw.make_gemm_epilogue_program(16, 32, 16, has_bias=True, activation="silu"),
        "stages": ["gemm_epilogue"],
        "edges": [],
        "checks": {"gemm_epilogue": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"math.exp", "arith.divf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "gemm_epilogue_tanh",
        "build": lambda: sw.make_gemm_epilogue_program(16, 32, 16, has_bias=False, activation="tanh"),
        "stages": ["gemm_epilogue"],
        "edges": [],
        "checks": {"gemm_epilogue": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"math.exp", "arith.divf"}}},
        "targets": TILE_TARGETS,
    },
    # --- Single-stage row reductions ---
    {
        "name": "rmsnorm_plain",
        "build": lambda: sw.make_rmsnorm_program(16, 32, eps=1e-6, in_dtype="f32", out_dtype="f32"),
        "stages": ["rmsnorm"],
        "edges": [],
        "checks": {"rmsnorm": {"depth": 2, "f32_folds": 1, "stores": 1, "ops": {"math.sqrt", "arith.divf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "rmsnorm_residual_bf16",
        "build": lambda: sw.make_rmsnorm_program(16, 32, eps=1e-6, in_dtype="bf16", out_dtype="bf16", has_residual=True),
        "stages": ["rmsnorm"],
        "edges": [],
        "checks": {"rmsnorm": {"depth": 2, "f32_folds": 1, "stores": 1, "ops": {"math.sqrt", "arith.divf", "arith.extf", "arith.truncf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "softmax_plain",
        "build": lambda: sw.make_softmax_program(16, 32, scale=1.0),
        "stages": ["softmax"],
        "edges": [],
        "checks": {"softmax": {"depth": 2, "f32_folds": 2, "stores": 1, "ops": {"arith.cmpf", "arith.select", "math.exp", "arith.divf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "softmax_scaled",
        "build": lambda: sw.make_softmax_program(16, 32, scale=0.125),
        "stages": ["softmax"],
        "edges": [],
        "checks": {"softmax": {"depth": 2, "f32_folds": 2, "stores": 1, "ops": {"arith.mulf", "arith.cmpf", "arith.select", "math.exp", "arith.divf"}}},
        "targets": TILE_TARGETS,
    },
    # --- Single-stage elementwise / multi-store DAGs ---
    {
        "name": "silu_bf16",
        "build": lambda: sw.make_silu_program(16, 32, dtype="bf16"),
        "stages": ["silu"],
        "edges": [],
        "checks": {"silu": {"depth": 2, "f32_folds": 0, "stores": 1, "ops": {"math.exp", "arith.divf", "arith.extf", "arith.truncf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "rope_bf16",
        "build": lambda: sw.make_rope_program(16, 32, dtype="bf16"),
        "stages": ["rope"],
        "edges": [],
        "checks": {"rope": {"depth": 2, "f32_folds": 0, "stores": 2, "ops": {"arith.mulf", "arith.subf", "arith.addf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "adamw_f32",
        "build": lambda: sw.make_adamw_program(16, 32),
        "stages": ["adamw"],
        "edges": [],
        "checks": {"adamw": {"depth": 2, "f32_folds": 0, "stores": 3, "ops": {"math.sqrt", "arith.divf", "arith.subf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "generic_elemwise_tanh",
        "build": lambda: sw.make_generic_elementwise_program(16, 32, variant="tanh_affine"),
        "stages": ["elemwise"],
        "edges": [],
        "checks": {"elemwise": {"depth": 2, "f32_folds": 0, "stores": 1, "ops": {"arith.mulf", "arith.addf", "math.exp", "arith.divf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "generic_elemwise_affine_exact",
        "build": lambda: sw.make_generic_elementwise_program(16, 32, variant="affine_exact"),
        "stages": ["elemwise"],
        "edges": [],
        "checks": {
            "elemwise": {
                "depth": 2,
                "f32_folds": 0,
                "stores": 1,
                "ops": {"arith.mulf", "arith.addf"},
                "forbidden_ops": {"math.exp", "math.sqrt", "arith.divf"},
            }
        },
        "targets": TILE_TARGETS,
    },
    # --- Single-stage 1D affine scan ---
    {
        "name": "mamba_scan_multistate",
        "build": lambda: sw.make_mamba_scan_program(8, 16, state_dim=4),
        "stages": ["mamba_scan"],
        "edges": [],
        "checks": {"mamba_scan": {"depth": 3, "f32_folds": 1, "stores": 2, "ops": {"math.exp", "arith.mulf", "arith.addf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "mamba_scan_multistate_accum",
        "build": lambda: sw.make_mamba_scan_program(8, 16, state_dim=4, zero_init=False),
        "stages": ["mamba_scan"],
        "edges": [],
        "checks": {"mamba_scan": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"math.exp", "arith.mulf", "arith.addf"}}},
        "targets": TILE_TARGETS,
    },
    {
        "name": "mamba_scan_single_state",
        "build": lambda: sw.make_mamba_scan_program(8, 16, state_dim=1),
        "stages": ["mamba_scan"],
        "edges": [],
        "checks": {"mamba_scan": {"depth": 2, "f32_folds": 1, "stores": 1, "ops": {"math.exp", "arith.mulf", "arith.addf"}}},
        "targets": TILE_TARGETS,
    },
    # --- Multi-stage @pipeline programs ---
    {
        "name": "pipe_rmsnorm_matmul_2stage",
        "build": lambda: sw.make_rmsnorm_matmul_pipeline(16, 32, 16, has_residual_add=False),
        "stages": ["rmsnorm", "gemm"],
        "edges": [("rmsnorm", "gemm")],
        "checks": {
            "rmsnorm": {"depth": 2, "f32_folds": 1, "stores": 1, "ops": {"math.sqrt", "arith.divf"}},
            "gemm": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
        },
        "targets": TILE_TARGETS,
    },
    {
        "name": "pipe_add_rmsnorm_matmul_3stage",
        "build": lambda: sw.make_rmsnorm_matmul_pipeline(16, 32, 16, has_residual_add=True),
        "stages": ["add", "rmsnorm", "gemm"],
        "edges": [("add", "rmsnorm"), ("rmsnorm", "gemm")],
        "checks": {
            "add": {"depth": 2, "f32_folds": 0, "stores": 1, "ops": {"arith.addf"}},
            "rmsnorm": {"depth": 2, "f32_folds": 1, "stores": 1, "ops": {"math.sqrt", "arith.divf"}},
            "gemm": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
        },
        "targets": TILE_TARGETS,
    },
    {
        "name": "pipe_matmul_add_rmsnorm_3stage",
        "build": lambda: sw.make_matmul_add_rmsnorm_pipeline(16, 16, 32),
        "stages": ["gemm", "add", "rmsnorm"],
        "edges": [("gemm", "add"), ("add", "rmsnorm")],
        "checks": {
            "gemm": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
            "add": {"depth": 2, "f32_folds": 0, "stores": 1, "ops": {"arith.addf"}},
            "rmsnorm": {"depth": 2, "f32_folds": 1, "stores": 1, "ops": {"math.sqrt", "arith.divf"}},
        },
        "targets": TILE_TARGETS,
    },
    {
        "name": "pipe_bmm_softmax_2stage",
        "build": lambda: sw.make_bmm_softmax_pipeline(2, 8, 16, 16, scale=0.25),
        "stages": ["bmm", "softmax"],
        "edges": [("bmm", "softmax")],
        "checks": {
            "bmm": {"depth": 4, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
            "softmax": {"depth": 2, "f32_folds": 2, "stores": 1, "ops": {"arith.cmpf", "math.exp", "arith.divf"}},
        },
        "targets": TILE_TARGETS,
    },
    {
        "name": "pipe_swiglu_3stage",
        "build": lambda: sw.make_swiglu_pipeline(16, 16, 32, with_down_proj=False),
        "stages": ["gemm_gate", "gemm_up", "silu_mul"],
        "edges": [("gemm_gate", "silu_mul"), ("gemm_up", "silu_mul")],
        "checks": {
            "gemm_gate": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
            "gemm_up": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
            "silu_mul": {"depth": 2, "f32_folds": 0, "stores": 1, "ops": {"math.exp", "arith.divf", "arith.mulf"}},
        },
        "targets": TILE_TARGETS,
    },
    {
        "name": "pipe_swiglu_4stage",
        "build": lambda: sw.make_swiglu_pipeline(16, 16, 32, with_down_proj=True),
        "stages": ["gemm_gate", "gemm_up", "silu_mul", "gemm_down"],
        "edges": [("gemm_gate", "silu_mul"), ("gemm_up", "silu_mul"), ("silu_mul", "gemm_down")],
        "checks": {
            "gemm_gate": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
            "gemm_up": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
            "silu_mul": {"depth": 2, "f32_folds": 0, "stores": 1, "ops": {"math.exp", "arith.divf", "arith.mulf"}},
            "gemm_down": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
        },
        "targets": TILE_TARGETS,
    },
    {
        "name": "pipe_lora_3stage",
        "build": lambda: sw.make_lora_pipeline(16, 32, 16, rank=8),
        "stages": ["gemm_w", "gemm_a", "gemm_b_add"],
        "edges": [("gemm_a", "gemm_b_add"), ("gemm_w", "gemm_b_add")],
        "checks": {
            "gemm_w": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
            "gemm_a": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
            "gemm_b_add": {"depth": 3, "f32_folds": 1, "stores": 1, "ops": {"arith.mulf", "arith.addf"}},
        },
        "targets": TILE_TARGETS,
    },
    {
        "name": "pipe_sdpa_anchor_3stage",
        "build": lambda: sw.make_sdpa_pipeline(1, 1, 1, 16, 16, 16, causal=False),
        "stages": ["bmm_qk", "softmax", "bmm_pv"],
        "edges": [("bmm_qk", "softmax"), ("softmax", "bmm_pv")],
        "checks": {
            "bmm_qk": {"depth": 4, "f32_folds": 1, "stores": 1, "ops": {"math.fma", "arith.mulf"}},
            "softmax": {"depth": 2, "f32_folds": 2, "stores": 1, "ops": {"arith.cmpf", "math.exp", "arith.divf"}},
            "bmm_pv": {"depth": 4, "f32_folds": 1, "stores": 1, "ops": {"math.fma"}},
        },
        "targets": TILE_TARGETS,
    },
    {
        "name": "pipe_gqa_causal_sdpa_3stage",
        "build": lambda: sw.make_sdpa_pipeline(1, 4, 2, 8, 16, 16, causal=True),
        "stages": ["bmm_qk", "softmax", "bmm_pv"],
        "edges": [("bmm_qk", "softmax"), ("softmax", "bmm_pv")],
        "checks": {
            "bmm_qk": {"depth": 5, "f32_folds": 1, "stores": 1, "ops": {"arith.divui", "math.fma", "arith.cmpi", "arith.select"}},
            "softmax": {"depth": 2, "f32_folds": 2, "stores": 1, "ops": {"arith.cmpf", "math.exp", "arith.divf"}},
            "bmm_pv": {"depth": 5, "f32_folds": 1, "stores": 1, "ops": {"arith.divui", "math.fma"}},
        },
        "targets": TILE_TARGETS,
    },
]


@pytest.mark.skipif(not HAS_MLIR_OPT, reason="mlir-opt 22.x not found on host")
@pytest.mark.parametrize("case", WORKLOAD_CASES, ids=[c["name"] for c in WORKLOAD_CASES])
def test_scf_workload_parses_and_matches_binder_ast(case: dict[str, Any]) -> None:
    mlir, contract = case["build"]()
    assert 'kcert.schema = "kcert.program/v1"' in mlir

    # 1. Parse multi-stage @pipeline through kcert.program.parse_program_mlir
    prog_ir, _receipt = parse_program_mlir(mlir)
    norm_contract = normalize_program_contract(contract, prog_ir["public_params"])
    assert norm_contract["schema"] == "kcert.program-contract/v1"

    stage_ids = [st["id"] for st in prog_ir["stages"]]
    assert stage_ids == case["stages"]
    assert _internal_edges(prog_ir) == case["edges"]

    # 2. Independently verify EVERY stage through kcert._mlir_parser.normalize_source
    #    and inspect normalized loop depth, iter_args folds, stores, and op sets.
    for st in prog_ir["stages"]:
        sid = st["id"]
        callee = st["symbol"]
        stage_norm = prog_ir["symbols"][callee]

        gpu_mlir = _extract_stage_as_gpu_mlir(mlir, callee)
        parsed_single, single_receipt = normalize_source(gpu_mlir)
        assert parsed_single["kernel_symbol"] == callee
        assert single_receipt["schema"] == "kcert.mlir-normalization/v1"

        spec = case["checks"][sid]
        assert _max_for_depth(stage_norm["body"]) == spec["depth"]
        assert _f32_fold_count(stage_norm["body"]) == spec["f32_folds"]
        assert _store_count(stage_norm["body"]) == spec["stores"]
        ops = _stage_op_names(stage_norm)
        for req_op in spec["ops"]:
            assert req_op in ops, f"Stage {sid!r} missing expected op {req_op!r} (got {sorted(ops)})"
        for bad_op in spec.get("forbidden_ops", ()):
            assert bad_op not in ops, f"Stage {sid!r} contains forbidden op {bad_op!r}"


@pytest.mark.skipif(
    not (HAS_MLIR_OPT and SOURCE_CORE is not None),
    reason="mlir-opt 22.x and source_core binary required for admission checks",
)
@pytest.mark.parametrize("case", WORKLOAD_CASES, ids=[c["name"] for c in WORKLOAD_CASES])
def test_scf_workload_admitted_by_source_core(case: dict[str, Any]) -> None:
    assert SOURCE_CORE is not None
    mlir, contract = case["build"]()

    for target in case["targets"]:
        sess = Session(
            mlir,
            contract,
            target=target,
            allowed_policies=("exact", "bounded"),
            executable=SOURCE_CORE,
        )
        assert sess.target == target
        assert [st.id for st in sess.stages()] == case["stages"]

    for bad_target in case.get("rejected_targets", ()):
        with pytest.raises(Rejected):
            Session(
                mlir,
                contract,
                target=bad_target,
                allowed_policies=("exact", "bounded"),
                executable=SOURCE_CORE,
            )


def test_workload_builder_input_validation() -> None:
    with pytest.raises(ValueError):
        sw.make_gemm_program(0, 16, 16)
    with pytest.raises(ValueError):
        sw.make_gemm_program(16, 16, 16, in_dtype="f64")
    with pytest.raises(ValueError):
        sw.make_rope_program(16, 63)
    with pytest.raises(ValueError):
        sw.make_sdpa_pipeline(1, 5, 2, 16, 16, 16)
    with pytest.raises(ValueError):
        sw.make_gemm_epilogue_program(16, 16, 16, activation="gelu")
    with pytest.raises(ValueError):
        sw.make_generic_elementwise_program(16, 16, variant="affine_exact", dtype="bf16")
    with pytest.raises(ValueError):
        sw.make_rmsnorm_program(16, 16, eps=0.0)
    with pytest.raises(ValueError):
        sw.make_softmax_program(16, 16, scale=-1.0)
