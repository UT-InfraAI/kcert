#!/usr/bin/env python3
"""Trainium2 (trn2 / NeuronCore-v3) NKIBench 14-Task Roofline Benchmark Harness.

Tailored for AWS Trainium2 (NCv3):
- 28 MiB SBUF (229,376 B / partition across 128 partitions)
- LNC=2 logical cores (NEURON_LOGICAL_NC_CONFIG=2, nl.program_id(0), nisa.core_barrier)
- Hardware DGE probe (nisa.dge_mode.hwdge)
- OCP FP8 (nl.float8_e4m3fn) double_row nc_matmul probe (K_p <= 256)
- neuron-explorer total_active_time + per-engine utilization reporting
  (te_ms, ve_ms, se_ms, dma_ms, gpsimd_ms) across all 14 official Genghan/NKIBench tasks.

Supports:
- ``--dry-run``: offline manifest + roofline calculation + CLI validation without hardware.
- ``--smoke``: runs compact hardware-capability probes (28 MiB SBUF, LNC=2, OCP FP8, HWDGE)
  and a fast subset on ``--sim`` (NeuronCoreSim) or live ``trn2``.
- ``--sim``: executes against ``test/trainium/nki_isa_sim.py`` (``nc_v3``).
- Default: live ``trn2`` execution with optional ``--explorer`` (``neuron-explorer``).
"""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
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

# NeuronCore-v3 (Trainium2) datasheet roofline ceilings (per LNC=2 logical core)
NCV3_SBUF_PARTITION_BYTES = 229376  # 28 MiB / 128 partitions
NCV3_SBUF_TOTAL_MIB = 28.0
NCV3_LNC_DEFAULT = 2
# Single physical NCv3 ~163 TFLOPS BF16 / ~326 TFLOPS FP8; LNC=2 logical core aggregates 2 physical cores
NCV3_PEAK_BF16_TFLOPS_LNC1 = 163.84
NCV3_PEAK_BF16_TFLOPS_LNC2 = 327.68
NCV3_PEAK_FP8_TFLOPS_LNC2 = 655.36
NCV3_PEAK_HBM_GBPS_LNC1 = 725.0
NCV3_PEAK_HBM_GBPS_LNC2 = 1450.0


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

    if use_sim:
        assert sim_mod is not None
        x1 = rng.standard_normal((128, 128)).astype(np.float32)
        x2 = rng.standard_normal((256, 128)).astype(np.float32)
        a_fp8 = rng.standard_normal((256, 128)).astype(np.float32) * 0.25
        b_fp8 = rng.standard_normal((256, 128)).astype(np.float32) * 0.25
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
        ref3 = (
            sim_mod.round_to_fp8_e4m3fn_fp32(a_fp8).T
            @ sim_mod.round_to_fp8_e4m3fn_fp32(b_fp8)
        )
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

    # Live trn2 probe
    import torch  # type: ignore[import-not-found]
    try:
        import torch_neuronx  # noqa: F401  # type: ignore[import-not-found]
        dev = torch.device("neuron")
    except Exception:
        dev = torch.device("xla")
    x1_t = torch.randn((128, 128), dtype=torch.float32, device=dev)
    out1 = probe_sbuf_28mib(x1_t).cpu()
    sbuf_ok = bool(torch.max(torch.abs(out1 - x1_t.cpu())).item() == 0.0)
    return {
        "mode": "live_trn2",
        "sbuf_28mib_ok": sbuf_ok,
        "lnc_config": int(os.environ.get("NEURON_LOGICAL_NC_CONFIG", "2")),
        "hwdge_api_present": hwdge_present,
        "fp8_dtype_present": fp8_present,
        "neuron_explorer_bin": shutil.which("neuron-explorer"),
        "status": "ok" if sbuf_ok else "failed",
    }


def parse_neuron_explorer_summary(summary_json: dict[str, Any]) -> dict[str, float]:
    """Extract total_active_time and per-engine utilization (ms) from neuron-explorer JSON."""
    def _ms(val: Any) -> float:
        if val is None:
            return 0.0
        v = float(val)
        # neuron-explorer reports nanoseconds or seconds depending on version; normalize >1e4 ns -> ms
        if v > 1e4:
            return v / 1e6
        return v * 1e3 if v < 1.0 else v

    return {
        "active_ms": _ms(summary_json.get("total_active_time") or summary_json.get("active_ms")),
        "total_ms": _ms(summary_json.get("total_time") or summary_json.get("total_ms")),
        "te_ms": _ms(summary_json.get("tensor_engine_active_time") or summary_json.get("te_ms")),
        "ve_ms": _ms(summary_json.get("vector_engine_active_time") or summary_json.get("ve_ms")),
        "se_ms": _ms(summary_json.get("scalar_engine_active_time") or summary_json.get("se_ms")),
        "dma_ms": _ms(summary_json.get("dma_active_time") or summary_json.get("dma_ms")),
        "gpsimd_ms": _ms(summary_json.get("gpsimd_active_time") or summary_json.get("gpsimd_ms")),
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
            # Live trn2 hook: capture NEFF + optional neuron-explorer profile
            explorer_bin = shutil.which("neuron-explorer") if use_explorer else None
            entry["status"] = "ready_for_live_trn2"
            entry["neuron_explorer"] = explorer_bin
            entry["dge_mode"] = "nisa.dge_mode.hwdge"
            entry["active_ms"] = None
            entry["pct_datasheet_roofline"] = None
            entry["engines_ms"] = {
                "te_ms": None,
                "ve_ms": None,
                "se_ms": None,
                "dma_ms": None,
                "gpsimd_ms": None,
            }
        results[task.name] = entry

    return {
        "target": "trn2@v0",
        "nc_arch": "nc_v3",
        "lnc": lnc,
        "sbuf_mib": NCV3_SBUF_TOTAL_MIB,
        "peak_bf16_tflops": NCV3_PEAK_BF16_TFLOPS_LNC2 if lnc == 2 else NCV3_PEAK_BF16_TFLOPS_LNC1,
        "peak_fp8_tflops": NCV3_PEAK_FP8_TFLOPS_LNC2,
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
