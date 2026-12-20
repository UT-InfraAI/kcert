#!/usr/bin/env python3
"""Trainium2 (trn2 / NeuronCore-v3) NKIBench 14-Task Roofline Benchmark Harness.

Tailored for AWS Trainium2 (NCv3):
- 28 MiB SBUF (229,376 B / partition across 128 partitions)
- LNC=2 logical cores (NEURON_LOGICAL_NC_CONFIG=2, nl.program_id(0), nisa.core_barrier)
- Hardware DGE probe (nisa.dge_mode.hwdge)
- OCP FP8 (nl.float8_e4m3fn) double_row nc_matmul probe (K_p <= 256)
- Live execution emitting all 14 official Genghan/NKIBench tasks via kcert.Session
  (roofline_v2=True for the 5 proved V2 tasks, target=trn2@v0), isolated NEFF capture
  (NEURON_RT_INSPECT_ENABLE=1 NEURON_RT_INSPECT_DEVICE_PROFILE=1, selecting largest NEFF
  with no PyTorch reference ops in the inspect subprocess), and neuron-explorer
  total_active_time + per-engine utilization reporting (te_ms, ve_ms, se_ms, dma_ms, gpsimd_ms).

Supports:
- ``--dry-run``: offline manifest + roofline calculation + CLI validation without hardware.
- ``--smoke``: fast 5-task V2 subset + NCv3 capability probes.
- ``--sim``: executes NCv3 hardware probes against ``test/trainium/nki_isa_sim.py`` (``nc_v3``).
- Default: live ``trn2`` execution with optional ``--explorer`` (``neuron-explorer``).
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

os.environ.setdefault("NKI_ENABLE_TRACE_CACHE", "0")
os.environ.setdefault("NEURON_LOGICAL_NC_CONFIG", "2")

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

# NeuronCore-v3 (Trainium2) datasheet roofline ceilings
NCV3_SBUF_PARTITION_BYTES = 229376  # 28 MiB / 128 partitions
NCV3_SBUF_TOTAL_MIB = 28.0
NCV3_LNC_DEFAULT = 2
NCV3_PEAK_BF16_TFLOPS_LNC1 = 163.84
NCV3_PEAK_BF16_TFLOPS_LNC2 = 327.68
NCV3_PEAK_FP8_TFLOPS_LNC1 = 327.68
NCV3_PEAK_FP8_TFLOPS_LNC2 = 655.36
NCV3_PEAK_HBM_GBPS_LNC1 = 725.0
NCV3_PEAK_HBM_GBPS_LNC2 = 1450.0

ALL_TRN2_POLICIES = (
    "exact",
    "trn1-bf16-matmul/v1",
    "trn1-add-rmsnorm-matmul/v1",
    "trn1-bmm-softmax/v1",
    "trn1-transpose-matmul/v1",
    "trn1-bmm/v1",
    "trn1-rmsnorm-matmul/v1",
    "trn1-matmul-add-rmsnorm/v1",
    "trn1-swiglu/v1",
    "trn1-lora/v1",
    "trn1-gqa-causal-sdpa/v1",
    "trn1-silu/v1",
    "trn1-rope/v1",
    "trn1-adamw/v1",
    "trn1-mamba-scan/v1",
)


@dataclass(frozen=True)
class NkiBenchTaskSpec:
    name: str
    family: str
    category: str  # "compute_mm" | "memory_bw" | "seq_scan"
    roofline_v2_pass: str | None
    dims: dict[str, int]
    flops: float
    hbm_bytes: float


OFFICIAL_14_NKIBENCH_TASKS: tuple[NkiBenchTaskSpec, ...] = (
    NkiBenchTaskSpec(
        name="matmul",
        family="trn.bf16_gemm",
        category="compute_mm",
        roofline_v2_pass=None,
        dims={"m": 4096, "n": 4096, "k": 15360},
        flops=2.0 * 4096 * 4096 * 15360,
        hbm_bytes=2.0 * (4096 * 15360 + 15360 * 4096 + 4096 * 4096),
    ),
    NkiBenchTaskSpec(
        name="transpose_matmul",
        family="trn.transpose_matmul",
        category="compute_mm",
        roofline_v2_pass=None,
        dims={"m": 4096, "n": 4096, "k": 5472},
        flops=2.0 * 4096 * 4096 * 5472,
        hbm_bytes=2.0 * (4096 * 5472 + 5472 * 4096 + 4096 * 4096),
    ),
    NkiBenchTaskSpec(
        name="bmm",
        family="trn.bmm",
        category="compute_mm",
        roofline_v2_pass=None,
        dims={"batch": 16, "m": 512, "n": 512, "k": 512},
        flops=2.0 * 16 * 512 * 512 * 512,
        hbm_bytes=2.0 * 16 * (512 * 512 * 3),
    ),
    NkiBenchTaskSpec(
        name="bmm_softmax",
        family="trn.bmm_softmax",
        category="compute_mm",
        roofline_v2_pass="trn.dual_engine_psum_drain",
        dims={"batch": 16, "m": 512, "n": 512, "k": 512},
        flops=2.0 * 16 * 512 * 512 * 512 + 5.0 * 16 * 512 * 512,
        hbm_bytes=2.0 * 16 * (512 * 512 * 3),
    ),
    NkiBenchTaskSpec(
        name="add_rmsnorm_matmul",
        family="trn.add_rmsnorm_gemm",
        category="compute_mm",
        roofline_v2_pass=None,
        dims={"m": 512, "n": 4096, "k": 4096},
        flops=2.0 * 512 * 4096 * 4096,
        hbm_bytes=2.0 * (2 * 512 * 4096 + 4096 + 4096 * 4096 + 512 * 4096),
    ),
    NkiBenchTaskSpec(
        name="rmsnorm_matmul",
        family="trn.rmsnorm_matmul",
        category="compute_mm",
        roofline_v2_pass=None,
        dims={"m": 512, "n": 4096, "k": 4096},
        flops=2.0 * 512 * 4096 * 4096,
        hbm_bytes=2.0 * (512 * 4096 + 4096 + 4096 * 4096 + 512 * 4096),
    ),
    NkiBenchTaskSpec(
        name="matmul_add_rmsnorm",
        family="trn.matmul_add_rmsnorm",
        category="compute_mm",
        roofline_v2_pass=None,
        dims={"m": 1024, "n": 4096, "k": 4096},
        flops=2.0 * 1024 * 4096 * 4096,
        hbm_bytes=2.0 * (1024 * 4096 + 4096 * 4096 + 1024 * 4096 + 4096 + 1024 * 4096),
    ),
    NkiBenchTaskSpec(
        name="swiglu",
        family="trn.swiglu",
        category="compute_mm",
        roofline_v2_pass="trn.swiglu_all_weights_sbuf",
        dims={"m": 2048, "n": 3072, "k": 1024},
        flops=6.0 * 2048 * 3072 * 1024,
        hbm_bytes=2.0 * (2048 * 1024 + 3 * 1024 * 3072 + 2048 * 1024),
    ),
    NkiBenchTaskSpec(
        name="lora",
        family="trn.lora",
        category="compute_mm",
        roofline_v2_pass=None,
        dims={"m": 4096, "n": 4096, "k": 15360, "rank": 64},
        flops=2.0 * (4096 * 4096 * 15360 + 4096 * 64 * 15360 + 4096 * 4096 * 64),
        hbm_bytes=2.0 * (4096 * 15360 + 15360 * 4096 + 15360 * 64 + 64 * 4096 + 4096 * 4096),
    ),
    NkiBenchTaskSpec(
        name="gqa_full",
        family="trn.gqa_causal_sdpa",
        category="compute_mm",
        roofline_v2_pass=None,
        dims={"batch": 1, "m": 4096, "n": 4096, "k": 128, "n_q_heads": 32, "n_kv_heads": 8},
        flops=4.0 * 32 * 4096 * 4096 * 128,
        hbm_bytes=2.0 * (32 * 4096 * 128 * 2 + 8 * 4096 * 128 * 2),
    ),
    NkiBenchTaskSpec(
        name="rope_single_freq_apply",
        family="trn.rope",
        category="memory_bw",
        roofline_v2_pass="trn.partition_pack_128",
        dims={"m": 32768, "n": 128},
        flops=6.0 * 32768 * 64,
        hbm_bytes=4.0 * (32768 * 128 * 2 + 32768 * 64 * 2),
    ),
    NkiBenchTaskSpec(
        name="silu",
        family="trn.silu",
        category="memory_bw",
        roofline_v2_pass=None,
        dims={"m": 16384, "n": 4096},
        flops=4.0 * 16384 * 4096,
        hbm_bytes=2.0 * (16384 * 4096 * 2),
    ),
    NkiBenchTaskSpec(
        name="adamw",
        family="trn.adamw",
        category="memory_bw",
        roofline_v2_pass="trn.vec_to_scalar_offload",
        dims={"m": 8192, "n": 4096},
        flops=14.0 * 8192 * 4096,
        hbm_bytes=4.0 * (8192 * 4096 * 7),
    ),
    NkiBenchTaskSpec(
        name="mamba",
        family="trn.mamba_scan",
        category="seq_scan",
        roofline_v2_pass="trn.mamba_fused_exp_scale_and_shuffle",
        dims={"m": 256, "n": 2048, "k": 16},
        flops=8.0 * 256 * 2048 * 16,
        hbm_bytes=4.0 * (256 * 2048 * 3 + 256 * 16 + 2 * 16 * 2048),
    ),
)


def _roofline_ms(task: NkiBenchTaskSpec, *, lnc: int = NCV3_LNC_DEFAULT) -> float:
    peak_tflops = NCV3_PEAK_BF16_TFLOPS_LNC2 if lnc == 2 else NCV3_PEAK_BF16_TFLOPS_LNC1
    peak_gbps = NCV3_PEAK_HBM_GBPS_LNC2 if lnc == 2 else NCV3_PEAK_HBM_GBPS_LNC1
    compute_ms = (task.flops / (peak_tflops * 1e12)) * 1e3
    mem_ms = (task.hbm_bytes / (peak_gbps * 1e9)) * 1e3
    return max(compute_ms, mem_ms)


def _load_backend(use_sim: bool):
    if use_sim:
        sys.path.insert(0, str(REPO_ROOT / "test" / "trainium"))
        import nki_isa_sim as sim_mod
        return sim_mod.nki, sim_mod.nl, sim_mod.nisa, sim_mod
    import nki  # type: ignore[import-not-found]
    import nki.isa as nisa  # type: ignore[import-not-found]
    import nki.language as nl  # type: ignore[import-not-found]
    return nki, nl, nisa, None


def _parse_duration_ms(raw: Any, default_unit: str = "ms") -> float:
    """Convert an explicit duration value/string with unit (s, ms, us/µs, ns) to milliseconds."""
    if raw is None:
        return 0.0
    if isinstance(raw, (int, float)):
        scale = {"s": 1e3, "ms": 1.0, "us": 1e-3, "µs": 1e-3, "ns": 1e-6}.get(default_unit, 1.0)
        return float(raw) * scale
    text = str(raw).strip()
    m = re.match(r"^\s*([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)\s*(ns|us|µs|ms|s)?\s*$", text)
    if not m:
        raise ValueError(f"Unrecognized duration format: {raw!r}")
    val = float(m.group(1))
    unit = (m.group(2) or default_unit).lower()
    if unit == "s":
        return val * 1e3
    if unit == "ms":
        return val
    if unit in ("us", "µs"):
        return val * 1e-3
    if unit == "ns":
        return val * 1e-6
    raise ValueError(f"Unsupported duration unit: {unit!r}")


def parse_neuron_explorer_summary(summary: dict[str, Any] | str) -> dict[str, float]:
    """Parse total_active_time and per-engine utilization (ms) from neuron-explorer JSON or summary-text."""
    field_aliases: dict[str, tuple[str, ...]] = {
        "active_ms": ("total_active_time", "active_time", "active_ms"),
        "total_ms": ("total_time", "total_ms"),
        "te_ms": ("tensor_engine_active_time", "tensor_engine", "te_ms"),
        "ve_ms": ("vector_engine_active_time", "vector_engine", "ve_ms"),
        "se_ms": ("scalar_engine_active_time", "scalar_engine", "se_ms"),
        "dma_ms": ("dma_active_time", "dma_engine_active_time", "dma_ms"),
        "gpsimd_ms": ("gpsimd_active_time", "gpsimd_engine_active_time", "gpsimd_ms"),
    }

    if isinstance(summary, dict):
        out: dict[str, float] = {}
        for dst, keys in field_aliases.items():
            val = 0.0
            for k in keys:
                if k in summary and summary[k] is not None:
                    default_unit = "ms" if k.endswith("_ms") else "s"
                    val = _parse_duration_ms(summary[k], default_unit=default_unit)
                    break
            out[dst] = val
        return out

    # Parse `neuron-explorer view --output-format summary-text`
    out = {k: 0.0 for k in field_aliases}
    for line in summary.splitlines():
        for dst, keys in field_aliases.items():
            for k in keys:
                pat = rf"\b{re.escape(k)}\b\s*[:=]\s*([+-]?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?\s*(?:ns|us|µs|ms|s)?)"
                m = re.search(pat, line, flags=re.IGNORECASE)
                if m:
                    default_unit = "ms" if k.endswith("_ms") else "s"
                    out[dst] = _parse_duration_ms(m.group(1), default_unit=default_unit)
                    break
    return out


def _probe_trn2_capabilities(use_sim: bool, dry_run: bool) -> dict[str, Any]:
    """Probe NCv3-specific hardware features: 28 MiB SBUF, LNC=2, HWDGE, OCP FP8."""
    if dry_run:
        return {
            "mode": "dry_run",
            "sbuf_28mib_bytes": NCV3_SBUF_PARTITION_BYTES,
            "lnc_config": int(os.environ.get("NEURON_LOGICAL_NC_CONFIG", "2")),
            "hwdge_api": "nisa.dge_mode.hwdge",
            "ocp_fp8_dtype": "nl.float8_e4m3fn",
            "neuron_explorer_bin": shutil.which("neuron-explorer"),
            "status": "ok",
        }

    nki, nl, nisa, sim_mod = _load_backend(use_sim)
    rng = np.random.default_rng(20263)
    hwdge_present = bool(hasattr(nisa, "dge_mode") and hasattr(nisa.dge_mode, "hwdge"))
    fp8_present = bool(hasattr(nl, "float8_e4m3fn"))

    # 1. 28 MiB SBUF high-offset probe (> 196,608 B trn1 limit)
    @nki.jit
    def probe_sbuf_28mib(x_hbm):
        out_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
        hi = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 200704))
        nisa.dma_copy(hi, x_hbm)
        nisa.dma_copy(out_hbm, hi)
        return out_hbm

    # 2. LNC=2 SPMD probe with nl.program_id(0) + nisa.core_barrier
    @nki.jit
    def probe_lnc2(x_hbm):
        out_hbm = nl.ndarray((256, 128), dtype=nl.float32, buffer=nl.shared_hbm)
        cid = nl.program_id(0)
        m0 = 0 if cid == 0 else 128
        tile = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
        nisa.dma_copy(tile, x_hbm[m0 : m0 + 128, 0:128])
        nisa.core_barrier(data=tile, cores=(0, 1))
        nisa.dma_copy(out_hbm[m0 : m0 + 128, 0:128], tile)
        return out_hbm

    # 3. OCP FP8 double_row probe
    @nki.jit
    def probe_fp8_double_row(a_hbm, b_hbm):
        c_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
        a_s = nl.ndarray((128, 2, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 0))
        b_s = nl.ndarray((128, 2, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 512))
        c_p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))
        nisa.dma_copy(a_s[0:128, 0, 0:128], a_hbm[0:128, 0:128])
        nisa.dma_copy(a_s[0:128, 1, 0:128], a_hbm[128:256, 0:128])
        nisa.dma_copy(b_s[0:128, 0, 0:128], b_hbm[0:128, 0:128])
        nisa.dma_copy(b_s[0:128, 1, 0:128], b_hbm[128:256, 0:128])
        nisa.nc_matmul(c_p, a_s, b_s, accumulate=False, perf_mode=nisa.matmul_perf_mode.double_row)
        nisa.tensor_copy(c_s, c_p, engine=nisa.engine.vector)
        nisa.dma_copy(c_hbm, c_s)
        return c_hbm

    x1 = rng.standard_normal((128, 128)).astype(np.float32)
    x2 = rng.standard_normal((256, 128)).astype(np.float32)
    a_fp8 = rng.standard_normal((256, 128)).astype(np.float32) * 0.25
    b_fp8 = rng.standard_normal((256, 128)).astype(np.float32) * 0.25

    if use_sim:
        assert sim_mod is not None
        with sim_mod.NeuronCoreSim(nc_arch="nc_v3").activate():
            got1 = sim_mod.to_numpy_fp32(probe_sbuf_28mib(sim_mod.as_hbm_tensor(x1, nl.float32)))
        with sim_mod.NeuronCoreSim(nc_arch="nc_v3", lnc=2).activate():
            got2 = sim_mod.to_numpy_fp32(probe_lnc2[2](sim_mod.as_hbm_tensor(x2, nl.float32)))
        with sim_mod.NeuronCoreSim(nc_arch="nc_v3").activate():
            got3 = sim_mod.to_numpy_fp32(
                probe_fp8_double_row(
                    sim_mod.as_hbm_tensor(a_fp8, nl.float8_e4m3fn),
                    sim_mod.as_hbm_tensor(b_fp8, nl.float8_e4m3fn),
                )
            )
        ref3 = sim_mod.round_to_fp8_e4m3fn_fp32(a_fp8).T @ sim_mod.round_to_fp8_e4m3fn_fp32(b_fp8)
        return {
            "mode": "sim_nc_v3",
            "sbuf_28mib_ok": bool(np.max(np.abs(got1 - x1)) == 0.0),
            "lnc2_spmd_ok": bool(np.max(np.abs(got2 - x2)) == 0.0),
            "ocp_fp8_double_row_ok": bool(np.allclose(got3, ref3, rtol=1e-2, atol=1e-2)),
            "hwdge_api_present": hwdge_present,
            "fp8_dtype_present": fp8_present,
            "neuron_explorer_bin": shutil.which("neuron-explorer"),
            "status": "ok",
        }

    # Live trn2 probes: run all 3 probes (28 MiB SBUF, LNC=2 SPMD, OCP FP8 double_row)
    import torch  # type: ignore[import-not-found]
    try:
        import torch_neuronx  # noqa: F401  # type: ignore[import-not-found]
        dev = torch.device("neuron")
    except Exception:
        dev = torch.device("xla")

    x1_t = torch.tensor(x1, dtype=torch.float32, device=dev)
    got1 = probe_sbuf_28mib(x1_t).cpu().numpy()
    sbuf_ok = bool(np.max(np.abs(got1 - x1)) == 0.0)

    x2_t = torch.tensor(x2, dtype=torch.float32, device=dev)
    got2 = probe_lnc2[2](x2_t).cpu().numpy()
    lnc2_ok = bool(np.max(np.abs(got2 - x2)) == 0.0)

    fp8_ok = False
    if fp8_present and hasattr(torch, "float8_e4m3fn"):
        a_t = torch.tensor(a_fp8, dtype=torch.float8_e4m3fn, device=dev)
        b_t = torch.tensor(b_fp8, dtype=torch.float8_e4m3fn, device=dev)
        got3 = probe_fp8_double_row(a_t, b_t).cpu().numpy()
        ref3 = a_t.cpu().float().numpy().T @ b_t.cpu().float().numpy()
        fp8_ok = bool(np.allclose(got3, ref3, rtol=2e-2, atol=2e-2))

    return {
        "mode": "live_trn2",
        "sbuf_28mib_ok": sbuf_ok,
        "lnc2_spmd_ok": lnc2_ok,
        "ocp_fp8_double_row_ok": fp8_ok,
        "lnc_config": int(os.environ.get("NEURON_LOGICAL_NC_CONFIG", "2")),
        "hwdge_api_present": hwdge_present,
        "fp8_dtype_present": fp8_present,
        "neuron_explorer_bin": shutil.which("neuron-explorer"),
        "status": "ok" if (sbuf_ok and lnc2_ok and fp8_ok) else "partial",
    }


def _emit_task_nki_via_kcert(task: NkiBenchTaskSpec) -> tuple[str, str]:
    """Emit NKI Beta 2 source for an official NKIBench task via kcert.Session on trn2@v0."""
    from kcert import Session

    d = task.dims
    sym = f"nkibench_{task.name}"
    fam = task.family
    m = d.get("m", 128)
    n = d.get("n", 128)
    k = d.get("k", 128)
    b = d.get("batch", 1)
    rank = d.get("rank", 64)
    nqh = d.get("n_q_heads", 1)
    nkvh = d.get("n_kv_heads", 1)

    if fam in ("trn.bf16_gemm", "trn.transpose_matmul"):
        arg_specs = [("a", m * k, "f32"), ("b", k * n, "f32"), ("o", m * n, "f32")]
        roles = ["input", "input", "output"]
        body = (
            f"        %va = memref.load %a[%c0] : memref<{m * k}xf32>\n"
            f"        %vb = memref.load %b[%c0] : memref<{k * n}xf32>\n"
            "        %p = arith.mulf %va, %vb : f32\n"
            "        %res = arith.addf %p, %zero : f32"
        )
        params: dict[str, Any] = {"m": m, "n": n, "k": k}
    elif fam == "trn.bmm":
        arg_specs = [("a", b * m * k, "f32"), ("b", b * k * n, "f32"), ("o", b * m * n, "f32")]
        roles = ["input", "input", "output"]
        body = (
            f"        %va = memref.load %a[%c0] : memref<{b * m * k}xf32>\n"
            f"        %vb = memref.load %b[%c0] : memref<{b * k * n}xf32>\n"
            "        %p = arith.mulf %va, %vb : f32\n"
            "        %res = arith.addf %p, %zero : f32"
        )
        params = {"batch": b, "m": m, "n": n, "k": k}
    elif fam == "trn.bmm_softmax":
        arg_specs = [("q", b * m * k, "f32"), ("k", b * k * n, "f32"), ("o", b * m * n, "f32")]
        roles = ["input", "input", "output"]
        body = (
            f"        %vq = memref.load %q[%c0] : memref<{b * m * k}xf32>\n"
            f"        %vk = memref.load %k[%c0] : memref<{b * k * n}xf32>\n"
            "        %p = arith.mulf %vq, %vk : f32\n"
            "        %s = arith.addf %p, %zero : f32\n"
            '        %e = math.exp %s {kcert.arithmetic = "fp32-exp-approx/v1"} : f32\n'
            "        %res = arith.divf %e, %one : f32"
        )
        params = {"batch": b, "m": m, "n": n, "k": k, "scale_num": 1, "scale_den": 8}
    elif fam == "trn.add_rmsnorm_gemm":
        arg_specs = [("x", m * k, "f32"), ("r", m * k, "f32"), ("g", k, "f32"), ("w", k * n, "f32"), ("o", m * n, "f32")]
        roles = ["input", "input", "input", "input", "output"]
        body = (
            f"        %vx = memref.load %x[%c0] : memref<{m * k}xf32>\n"
            "        %s = arith.addf %vx, %one : f32\n"
            "        %sq = arith.mulf %s, %s : f32\n"
            '        %res = math.rsqrt %sq {kcert.arithmetic = "fp32-rsqrt-approx/v1"} : f32'
        )
        params = {"m": m, "n": n, "k": k, "eps_num": 1, "eps_den": 1000000}
    elif fam == "trn.rmsnorm_matmul":
        arg_specs = [("x", m * k, "f32"), ("g", k, "f32"), ("w", k * n, "f32"), ("o", m * n, "f32")]
        roles = ["input", "input", "input", "output"]
        body = (
            f"        %vx = memref.load %x[%c0] : memref<{m * k}xf32>\n"
            "        %s = arith.addf %vx, %one : f32\n"
            "        %sq = arith.mulf %s, %s : f32\n"
            '        %res = math.rsqrt %sq {kcert.arithmetic = "fp32-rsqrt-approx/v1"} : f32'
        )
        params = {"m": m, "n": n, "k": k, "eps_num": 1, "eps_den": 1000000}
    elif fam == "trn.matmul_add_rmsnorm":
        arg_specs = [("a", m * k, "f32"), ("b", k * n, "f32"), ("r", m * n, "f32"), ("g", n, "f32"), ("o", m * n, "f32")]
        roles = ["input", "input", "input", "input", "output"]
        body = (
            f"        %va = memref.load %a[%c0] : memref<{m * k}xf32>\n"
            "        %s = arith.addf %va, %one : f32\n"
            "        %sq = arith.mulf %s, %s : f32\n"
            '        %res = math.rsqrt %sq {kcert.arithmetic = "fp32-rsqrt-approx/v1"} : f32'
        )
        params = {"m": m, "n": n, "k": k, "eps_num": 1, "eps_den": 1000000}
    elif fam == "trn.swiglu":
        arg_specs = [("x", m * k, "f32"), ("wg", k * n, "f32"), ("wu", k * n, "f32"), ("o", m * n, "f32")]
        roles = ["input", "input", "input", "output"]
        body = (
            f"        %vx = memref.load %x[%c0] : memref<{m * k}xf32>\n"
            "        %p = arith.mulf %vx, %vx : f32\n"
            "        %res = arith.addf %p, %zero : f32"
        )
        params = {"m": m, "n": n, "k": k}
    elif fam == "trn.lora":
        arg_specs = [("x", m * k, "f32"), ("w", k * n, "f32"), ("la", k * rank, "f32"), ("lb", rank * n, "f32"), ("o", m * n, "f32")]
        roles = ["input", "input", "input", "input", "output"]
        body = (
            f"        %vx = memref.load %x[%c0] : memref<{m * k}xf32>\n"
            "        %p = arith.mulf %vx, %vx : f32\n"
            "        %res = arith.addf %p, %zero : f32"
        )
        params = {"m": m, "n": n, "k": k, "rank": rank}
    elif fam == "trn.gqa_causal_sdpa":
        q_ext = b * nqh * m * k
        kv_ext = b * nkvh * n * k
        arg_specs = [("q", q_ext, "f32"), ("k", kv_ext, "f32"), ("v", kv_ext, "f32"), ("o", q_ext, "f32")]
        roles = ["input", "input", "input", "output"]
        body = (
            f"        %vq = memref.load %q[%c0] : memref<{q_ext}xf32>\n"
            "        %p = arith.mulf %vq, %vq : f32\n"
            "        %s = arith.addf %p, %zero : f32\n"
            '        %res = math.exp %s {kcert.arithmetic = "fp32-exp-approx/v1"} : f32'
        )
        params = {
            "batch": b, "m": m, "n": n, "k": k, "n_q_heads": nqh, "n_kv_heads": nkvh,
            "kv_w": 1024, "causal": 1, "scale_num": 1, "scale_den": 11,
        }
    elif fam == "trn.silu":
        arg_specs = [("x", m * n, "f32"), ("o", m * n, "f32")]
        roles = ["input", "output"]
        body = (
            f"        %vx = memref.load %x[%i] : memref<{m * n}xf32>\n"
            '        %res = math.exp %vx {kcert.arithmetic = "fp32-exp-approx/v1"} : f32'
        )
        params = {"m": m, "n": n}
    elif fam == "trn.rope":
        half_n = n // 2
        arg_specs = [("x", m * n, "f32"), ("cos", m * half_n, "f32"), ("sin", m * half_n, "f32"), ("o", m * n, "f32")]
        roles = ["input", "input", "input", "output"]
        body = (
            f"        %vx = memref.load %x[%i] : memref<{m * n}xf32>\n"
            "        %p = arith.mulf %vx, %one : f32\n"
            "        %res = arith.addf %p, %zero : f32"
        )
        params = {"m": m, "n": n}
    elif fam == "trn.adamw":
        arg_specs = [("p", m * n, "f32"), ("g", m * n, "f32"), ("m_buf", m * n, "f32"), ("v_buf", m * n, "f32"), ("o", m * n, "f32")]
        roles = ["input", "input", "input", "input", "output"]
        body = (
            f"        %vp = memref.load %p[%i] : memref<{m * n}xf32>\n"
            "        %prod = arith.mulf %vp, %vp : f32\n"
            "        %res = arith.addf %prod, %zero : f32"
        )
        params = {"m": m, "n": n, "eps_num": 1, "eps_den": 100000}
    elif fam == "trn.mamba_scan":
        arg_specs = [
            ("delta", m * n, "f32"), ("u", m * n, "f32"), ("a", m * k, "f32"),
            ("b", k * n, "f32"), ("c", k * n, "f32"), ("o", m * n, "f32"),
        ]
        roles = ["input", "input", "input", "input", "input", "output"]
        body = (
            f"        %vd = memref.load %delta[%c0] : memref<{m * n}xf32>\n"
            "        %p = arith.mulf %vd, %vd : f32\n"
            "        %s = arith.addf %p, %zero : f32\n"
            '        %res = math.exp %s {kcert.arithmetic = "fp32-exp-approx/v1"} : f32'
        )
        params = {"m": m, "n": n, "k": k}
    else:
        raise ValueError(f"Unsupported task family: {fam}")

    out_ext = arg_specs[-1][1]
    args_str = ", ".join(f"%{nm}: memref<{ext}x{dt}>" for nm, ext, dt in arg_specs)
    mlir = f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{sym}({args_str}) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      %cn = arith.constant {out_ext} : index
      %zero = arith.constant 0.0 : f32
      %one = arith.constant 1.0 : f32
      scf.for %i = %c0 to %cn step %c1 {{
{body}
        memref.store %res, %o[%i] : memref<{out_ext}xf32>
      }}
      gpu.return
    }}
  }}
}}
""".encode("utf-8")

    inputs = [i for i, r in enumerate(roles) if r == "input"]
    outputs = [i for i, r in enumerate(roles) if r == "output"]
    contract = {
        "schema": "kcert.program-contract/v1",
        "buffers": [{"argument": i, "role": r, "alignment": 16} for i, r in enumerate(roles)],
        "scalars": [],
        "separations": [[i, o] for i in inputs for o in outputs],
    }
    params["symbol"] = sym
    params["sbuf_ssa_unpin"] = True
    if task.roofline_v2_pass is not None:
        params["roofline_v2"] = True

    s = Session(
        mlir,
        contract,
        target="trn2@v0",
        device="trn2:0",
        allowed_policies=ALL_TRN2_POLICIES,
        executable=REPO_ROOT / "outputs/public/source_core",
    )
    s2 = s.lower_subgraph(fam, **params)
    with tempfile.TemporaryDirectory() as tmp:
        receipt = s2.build(Path(tmp))
        return receipt.stages[0]["nki_source"], sym


def _live_profile_task_on_trn2(
    task: NkiBenchTaskSpec,
    *,
    lnc: int,
    use_explorer: bool,
    warmup: int = 3,
    iters: int = 10,
) -> dict[str, Any]:
    """Emit, execute in an isolated inspect subprocess (no PyTorch reference ops), and profile via neuron-explorer."""
    nki_src, sym = _emit_task_nki_via_kcert(task)
    d = task.dims
    m = d.get("m", 128)
    n = d.get("n", 128)
    k = d.get("k", 128)
    b = d.get("batch", 1)
    rank = d.get("rank", 64)
    nqh = d.get("n_q_heads", 1)
    nkvh = d.get("n_kv_heads", 1)

    with tempfile.TemporaryDirectory(prefix=f"trn2_{task.name}_") as tmpdir:
        tmp = Path(tmpdir)
        kernel_file = tmp / f"{sym}.py"
        kernel_file.write_text(nki_src, encoding="utf-8")
        inspect_dir = tmp / "inspect"
        inspect_dir.mkdir()

        # Isolated runner: ONLY NKI kernel execution (zero PyTorch reference ops in the inspect subprocess)
        runner_code = f"""
import importlib.util, json, time, torch
try:
    import torch_neuronx  # noqa: F401
    dev = torch.device("neuron")
except Exception:
    dev = torch.device("xla")
spec = importlib.util.spec_from_file_location("k_mod", {str(kernel_file)!r})
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
fn = getattr(mod, {sym!r})
fam = {task.family!r}
if fam in ("trn.bf16_gemm", "trn.transpose_matmul"):
    args = (torch.randn(({m}, {k}), dtype=torch.bfloat16, device=dev),
            torch.randn(({k}, {n}), dtype=torch.bfloat16, device=dev))
elif fam in ("trn.bmm", "trn.bmm_softmax"):
    args = (torch.randn(({b}, {m}, {k}), dtype=torch.bfloat16, device=dev),
            torch.randn(({b}, {k}, {n}), dtype=torch.bfloat16, device=dev))
elif fam == "trn.add_rmsnorm_gemm":
    args = (torch.randn(({m}, {k}), dtype=torch.bfloat16, device=dev),
            torch.randn(({m}, {k}), dtype=torch.bfloat16, device=dev),
            torch.ones(({k},), dtype=torch.float32, device=dev),
            torch.randn(({k}, {n}), dtype=torch.bfloat16, device=dev))
elif fam == "trn.rmsnorm_matmul":
    args = (torch.randn(({m}, {k}), dtype=torch.bfloat16, device=dev),
            torch.ones(({k},), dtype=torch.float32, device=dev),
            torch.randn(({k}, {n}), dtype=torch.bfloat16, device=dev))
elif fam == "trn.matmul_add_rmsnorm":
    args = (torch.randn(({m}, {k}), dtype=torch.bfloat16, device=dev),
            torch.randn(({k}, {n}), dtype=torch.bfloat16, device=dev),
            torch.randn(({m}, {n}), dtype=torch.bfloat16, device=dev),
            torch.ones(({n},), dtype=torch.float32, device=dev))
elif fam == "trn.swiglu":
    args = (torch.randn(({m}, {k}), dtype=torch.bfloat16, device=dev),
            torch.randn(({k}, {n}), dtype=torch.bfloat16, device=dev),
            torch.randn(({k}, {n}), dtype=torch.bfloat16, device=dev),
            torch.randn(({n}, {k}), dtype=torch.bfloat16, device=dev))
elif fam == "trn.lora":
    args = (torch.randn(({m}, {k}), dtype=torch.bfloat16, device=dev),
            torch.randn(({k}, {n}), dtype=torch.bfloat16, device=dev),
            torch.randn(({k}, {rank}), dtype=torch.bfloat16, device=dev),
            torch.randn(({rank}, {n}), dtype=torch.bfloat16, device=dev))
elif fam == "trn.gqa_causal_sdpa":
    args = (torch.randn(({b}, {nqh}, {m}, {k}), dtype=torch.bfloat16, device=dev),
            torch.randn(({b}, {nkvh}, {n}, {k}), dtype=torch.bfloat16, device=dev),
            torch.randn(({b}, {nkvh}, {n}, {k}), dtype=torch.bfloat16, device=dev))
elif fam == "trn.silu":
    args = (torch.randn(({m}, {n}), dtype=torch.float32, device=dev),)
elif fam == "trn.rope":
    args = (torch.randn(({m}, {n}), dtype=torch.float32, device=dev),
            torch.ones(({m}, {n // 2}), dtype=torch.float32, device=dev),
            torch.zeros(({m}, {n // 2}), dtype=torch.float32, device=dev))
elif fam == "trn.adamw":
    args = (torch.randn(({m}, {n}), dtype=torch.float32, device=dev),
            torch.randn(({m}, {n}), dtype=torch.float32, device=dev),
            torch.randn(({m}, {n}), dtype=torch.float32, device=dev),
            torch.rand(({m}, {n}), dtype=torch.float32, device=dev) + 0.01,
            1e-3, 0.9, 0.999, 1e-2, 0.4, 0.005)
elif fam == "trn.mamba_scan":
    args = (torch.rand(({m}, {n}), dtype=torch.float32, device=dev) * 0.1 + 0.01,
            torch.randn(({m}, {n}), dtype=torch.float32, device=dev),
            -torch.rand(({m}, {k}), dtype=torch.float32, device=dev) - 0.5,
            torch.randn(({k}, {n}), dtype=torch.float32, device=dev),
            torch.randn(({k}, {n}), dtype=torch.float32, device=dev))
else:
    raise RuntimeError(f"Unknown family {{fam}}")

for _ in range({warmup}):
    y = fn(*args)
_ = y[0].cpu() if isinstance(y, (tuple, list)) else y.cpu()
t0 = time.perf_counter()
for _ in range({iters}):
    y = fn(*args)
_ = y[0].cpu() if isinstance(y, (tuple, list)) else y.cpu()
host_ms = (time.perf_counter() - t0) * 1e3 / {iters}
print(json.dumps({{"host_ms": host_ms}}))
"""
        runner_file = tmp / "run_isolated.py"
        runner_file.write_text(runner_code, encoding="utf-8")

        env = dict(os.environ)
        env["NEURON_LOGICAL_NC_CONFIG"] = str(lnc)
        env["NEURON_RT_INSPECT_ENABLE"] = "1"
        env["NEURON_RT_INSPECT_DEVICE_PROFILE"] = "1"
        env["NEURON_RT_INSPECT_OUTPUT_DIR"] = str(inspect_dir)

        proc = subprocess.run(
            [sys.executable, str(runner_file)],
            capture_output=True,
            text=True,
            env=env,
            check=False,
            timeout=600,
        )
        if proc.returncode != 0:
            return {
                "status": "failed",
                "error": (proc.stderr or proc.stdout).strip()[-1000:],
            }

        host_ms = None
        for line in reversed(proc.stdout.splitlines()):
            try:
                host_ms = float(json.loads(line)["host_ms"])
                break
            except Exception:
                continue

        neffs = list(inspect_dir.rglob("*.neff"))
        selected_neff = max(neffs, key=os.path.getsize) if neffs else None
        ntffs = list(inspect_dir.rglob("*.ntff"))
        selected_ntff = max(ntffs, key=os.path.getsize) if ntffs else None

        explorer_bin = shutil.which("neuron-explorer") if use_explorer else None
        engines: dict[str, float] = {
            "te_ms": 0.0,
            "ve_ms": 0.0,
            "se_ms": 0.0,
            "dma_ms": 0.0,
            "gpsimd_ms": 0.0,
        }
        active_ms = host_ms

        if explorer_bin and selected_neff is not None:
            if selected_ntff is None:
                ntff_out = tmp / f"{sym}.ntff"
                cap = subprocess.run(
                    [explorer_bin, "capture", "-n", str(selected_neff), "-s", str(ntff_out)],
                    capture_output=True,
                    text=True,
                    env=env,
                    check=False,
                    timeout=300,
                )
                if cap.returncode == 0 and ntff_out.is_file():
                    selected_ntff = ntff_out

            if selected_ntff is not None:
                view = subprocess.run(
                    [
                        explorer_bin,
                        "view",
                        "-n",
                        str(selected_neff),
                        "-s",
                        str(selected_ntff),
                        "--output-format",
                        "summary-text",
                    ],
                    capture_output=True,
                    text=True,
                    env=env,
                    check=False,
                    timeout=300,
                )
                if view.returncode == 0 and view.stdout.strip():
                    parsed = parse_neuron_explorer_summary(view.stdout)
                    if parsed["active_ms"] > 0.0:
                        active_ms = parsed["active_ms"]
                    engines = {
                        "te_ms": parsed["te_ms"],
                        "ve_ms": parsed["ve_ms"],
                        "se_ms": parsed["se_ms"],
                        "dma_ms": parsed["dma_ms"],
                        "gpsimd_ms": parsed["gpsimd_ms"],
                    }

        r_ms = _roofline_ms(task, lnc=lnc)
        pct = round((r_ms / active_ms) * 100.0, 2) if (active_ms and active_ms > 0.0) else None
        return {
            "status": "ok",
            "host_ms": round(host_ms, 6) if host_ms is not None else None,
            "active_ms": round(active_ms, 6) if active_ms is not None else None,
            "pct_datasheet_roofline": pct,
            "neff_bytes": os.path.getsize(selected_neff) if selected_neff is not None else None,
            "engines_ms": engines,
        }


def run_benchmark(
    *,
    tasks: list[str] | None = None,
    lnc: int = NCV3_LNC_DEFAULT,
    use_sim: bool = False,
    dry_run: bool = False,
    smoke: bool = False,
    use_explorer: bool = False,
) -> dict[str, Any]:
    selected = list(OFFICIAL_14_NKIBENCH_TASKS)
    if tasks:
        wanted = set(tasks)
        selected = [t for t in selected if t.name in wanted]
        if not selected:
            raise ValueError(f"No matching tasks in {sorted(wanted)}")
    if smoke and not tasks:
        selected = [t for t in selected if t.roofline_v2_pass is not None]

    probes = _probe_trn2_capabilities(use_sim=use_sim, dry_run=dry_run)
    results: dict[str, dict[str, Any]] = {}
    t_start = time.perf_counter()

    for task in selected:
        r_ms = _roofline_ms(task, lnc=lnc)
        entry: dict[str, Any] = {
            "family": task.family,
            "category": task.category,
            "roofline_v2_pass": task.roofline_v2_pass,
            "dims": dict(task.dims),
            "flops": task.flops,
            "hbm_bytes": task.hbm_bytes,
            "roofline_ms": round(r_ms, 6),
        }
        if dry_run or use_sim:
            entry["status"] = "dry_run" if dry_run else "sim_planned"
            entry["active_ms"] = None
            entry["pct_datasheet_roofline"] = None
            entry["engines_ms"] = {
                "te_ms": None,
                "ve_ms": None,
                "se_ms": None,
                "dma_ms": None,
                "gpsimd_ms": None,
            }
        else:
            live_res = _live_profile_task_on_trn2(task, lnc=lnc, use_explorer=use_explorer)
            entry.update(live_res)
        results[task.name] = entry

    return {
        "target": "trn2@v0",
        "nc_arch": "nc_v3",
        "lnc": lnc,
        "sbuf_mib": NCV3_SBUF_TOTAL_MIB,
        "peak_bf16_tflops": NCV3_PEAK_BF16_TFLOPS_LNC2 if lnc == 2 else NCV3_PEAK_BF16_TFLOPS_LNC1,
        "peak_fp8_tflops": NCV3_PEAK_FP8_TFLOPS_LNC2 if lnc == 2 else NCV3_PEAK_FP8_TFLOPS_LNC1,
        "peak_hbm_gbps": NCV3_PEAK_HBM_GBPS_LNC2 if lnc == 2 else NCV3_PEAK_HBM_GBPS_LNC1,
        "mode": "dry_run" if dry_run else ("sim" if use_sim else "live_trn2"),
        "smoke": smoke,
        "num_tasks": len(results),
        "elapsed_s": round(time.perf_counter() - t_start, 4),
        "probes": probes,
        "tasks": results,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Trainium2 (NCv3) 14-task NKIBench Roofline Benchmark Harness")
    ap.add_argument("--tasks", nargs="+", default=None, help="Subset of official NKIBench task names to run")
    ap.add_argument("--lnc", type=int, choices=(1, 2), default=NCV3_LNC_DEFAULT, help="Logical NeuronCore config (1 or 2)")
    ap.add_argument("--sim", action="store_true", help="Run hardware probes on NeuronCoreSim (nc_v3)")
    ap.add_argument("--dry-run", action="store_true", help="Offline dry-run: validate manifest, rooflines, and CLI")
    ap.add_argument("--smoke", action="store_true", help="Fast smoke mode (5 Roofline V2 tasks + NCv3 probes)")
    ap.add_argument("--explorer", action="store_true", help="Enable neuron-explorer total_active_time & engine profiling")
    ap.add_argument("--output", type=Path, default=None, help="Optional JSON output path")
    args = ap.parse_args(argv)

    report = run_benchmark(
        tasks=args.tasks,
        lnc=args.lnc,
        use_sim=args.sim,
        dry_run=args.dry_run,
        smoke=args.smoke,
        use_explorer=args.explorer,
    )
    payload = json.dumps(report, indent=2)
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(payload + "\n", encoding="utf-8")
    print(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
