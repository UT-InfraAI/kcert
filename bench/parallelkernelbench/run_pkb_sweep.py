#!/usr/bin/env python3
"""Official ParallelKernelBench (87-problem) end-to-end sweep driver for KCert.

Runs the unmodified ``run_local.py --mode eval --solution cuda --solutions-dir <tmp>``
evaluator from ``togethercomputer/ParallelKernelBench`` against generated KCert
wrappers backed by ``kcert.distributed.KCertDistributedBackend`` (and certified
Path A fused kernels where applicable) across all 87 reference problems.

Produces:
- Structured JSON ledger with exact official ``PKB_EVAL_JSON`` status, per-problem
  intake classification, live provenance counts (``kcert_certified_calls``,
  ``kcert_fused_calls``, ``local_noop_calls``, ``nccl_fallback_calls``,
  ``fallback_reasons``, ``compiled_kernels`` with ``sync_verified``), and optional
  reference vs. KCert timing.
- Honest Markdown report breaking down every outcome bucket with zero hidden
  fallbacks or failures.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from kcert.multigpu_intake import analyze_file  # noqa: E402


_WRAPPER_TEMPLATE = '''"""Auto-generated KCert ParallelKernelBench wrapper for {stem}."""
from __future__ import annotations

import atexit
import importlib.util
import json
import os
from pathlib import Path
import sys

_REPO_ROOT = {repo_root!r}
if _REPO_ROOT not in sys.path:
    sys.path.insert(0, _REPO_ROOT)

import torch
import torch.distributed as dist
from kcert.distributed import GenericFusionPlan, KCertDistributedBackend, compile_sharded_function

_REF_PATH = {ref_path!r}
_PROBLEM_STEM = {stem!r}
_INTAKE_PATH = {intake_path!r}

_spec = importlib.util.spec_from_file_location("_pkb_ref_{safe_stem}", _REF_PATH)
assert _spec is not None and _spec.loader is not None
_ref_mod = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_ref_mod)

_BACKEND = KCertDistributedBackend(
    disassemble=bool(os.environ.get("KCERT_PKB_DISASSEMBLE", "1") != "0"),
)
_USE_GENERIC_FUSION = os.environ.get("KCERT_PKB_GENERIC_FUSION", "1") != "0"
_COMPILED_SOLUTION = (
    compile_sharded_function(_ref_mod.solution, backend=_BACKEND)
    if _USE_GENERIC_FUSION
    else None
)
_PATCH_CM = None
_PROVENANCE_WRITTEN = False


def _ensure_patched() -> None:
    global _PATCH_CM
    if _PATCH_CM is None:
        _PATCH_CM = _BACKEND.patch_torch_distributed()
        _PATCH_CM.__enter__()


def _cleanup_backend() -> None:
    global _PATCH_CM
    try:
        if _PATCH_CM is not None:
            _PATCH_CM.__exit__(None, None, None)
            _PATCH_CM = None
    except Exception:
        pass
    try:
        _BACKEND.close(barrier=False)
    except Exception:
        pass


atexit.register(_cleanup_backend)


def _dump_provenance_once() -> None:
    global _PROVENANCE_WRITTEN
    if _PROVENANCE_WRITTEN:
        return
    prov_path = os.environ.get("KCERT_PKB_PROVENANCE_PATH")
    if not prov_path:
        return
    try:
        rk = dist.get_rank() if dist.is_initialized() else 0
    except Exception:
        rk = 0
    if rk != 0:
        _PROVENANCE_WRITTEN = True
        return
    plans_meta = []
    if _COMPILED_SOLUTION is not None:
        for _entry in _COMPILED_SOLUTION.plan_cache.values():
            if isinstance(_entry, GenericFusionPlan):
                plans_meta.append({{
                    "admitted": bool(_entry.admitted),
                    "pipe_kind": str(_entry.pipe_kind),
                    "mode": _entry.mode.value,
                    "verified_by": str(_entry.verified_by),
                    "pattern": str(_entry.params.get("pattern", "")),
                }})
            else:
                plans_meta.append({{
                    "admitted": False,
                    "pipe_kind": "PathBFallback",
                    "mode": "ModeUnfused",
                    "verified_by": "path_b_fallback",
                    "pattern": "",
                }})
    payload = {{
        "problem": _PROBLEM_STEM,
        "intake_path": _INTAKE_PATH,
        "generic_fusion_plans": plans_meta,
        "stats": _BACKEND.stats(),
    }}
    p = Path(prov_path)
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_suffix(".tmp")
    tmp.write_text(json.dumps(payload, indent=2) + "\\n", encoding="utf-8")
    os.replace(tmp, p)
    _PROVENANCE_WRITTEN = True


def solution(*args, **kwargs):
    _ensure_patched()
    if _COMPILED_SOLUTION is not None:
        out = _COMPILED_SOLUTION(*args, **kwargs)
    else:
        out = _ref_mod.solution(*args, **kwargs)
    _dump_provenance_once()
    return out
'''


def _problem_num(path: Path) -> int:
    m = re.match(r"^(\d+)_", path.stem)
    return int(m.group(1)) if m else 999999


def _parse_problem_filter(spec: str, all_ids: list[int]) -> set[int]:
    if not spec or spec.strip().lower() == "all":
        return set(all_ids)
    selected: set[int] = set()
    for part in spec.split(","):
        part = part.strip()
        if not part:
            continue
        if "-" in part:
            lo_s, hi_s = part.split("-", 1)
            for idx in range(int(lo_s), int(hi_s) + 1):
                selected.add(idx)
        else:
            selected.add(int(part))
    return selected


def _detect_cuda_arch() -> str:
    env = os.environ.get("TORCH_CUDA_ARCH_LIST")
    if env:
        return env
    try:
        import torch

        if torch.cuda.is_available():
            major, minor = torch.cuda.get_device_capability(0)
            return f"{major}.{minor}"
    except Exception:
        pass
    return "8.0"


def _gpu_summary() -> dict[str, Any]:
    info: dict[str, Any] = {"arch": _detect_cuda_arch()}
    try:
        import torch

        info["torch_version"] = torch.__version__
        info["cuda_version"] = torch.version.cuda
        info["gpu_count"] = torch.cuda.device_count()
        info["gpu_names"] = [torch.cuda.get_device_name(i) for i in range(info["gpu_count"])]
    except Exception as exc:
        info["error"] = str(exc)
    return info


def _parse_eval_json(stdout: str) -> dict[str, Any] | None:
    for line in reversed(stdout.splitlines()):
        if line.startswith("PKB_EVAL_JSON:"):
            try:
                return json.loads(line[len("PKB_EVAL_JSON:") :])
            except json.JSONDecodeError:
                return None
    return None


def _extract_perf_ms(trial: dict[str, Any], key_prefix: str) -> float | None:
    """Extract mean wall-clock latency (ms) from PKB trial report if present."""
    perf = trial.get(f"{key_prefix}_perf") or trial.get("perf", {}).get(key_prefix)
    keys = ("wall_time_ms", "mean_ms", "median_ms", "avg_ms", "latency_ms", "time_ms")
    if isinstance(perf, dict):
        for k in keys:
            if isinstance(perf.get(k), (int, float)):
                return float(perf[k])
        vals: list[float] = []
        for v in perf.values():
            if isinstance(v, dict):
                for k in keys:
                    if isinstance(v.get(k), (int, float)):
                        vals.append(float(v[k]))
                        break
        if vals:
            return sum(vals) / len(vals)
    return None


def _read_downloaded_perf_ms(logs_dir: Path, stem: str, backend: str) -> float | None:
    bdir = logs_dir / f"problem_{stem}" / backend
    if not bdir.is_dir():
        return None
    keys = ("wall_time_ms", "mean_ms", "median_ms", "avg_ms", "latency_ms", "time_ms")
    vals: list[float] = []
    for pf in sorted(bdir.rglob("rank_*_perf.json")):
        try:
            d = json.loads(pf.read_text(encoding="utf-8"))
            for k in keys:
                if isinstance(d.get(k), (int, float)):
                    vals.append(float(d[k]))
                    break
        except Exception:
            continue
    # Match PKB's official wall_time_ms_max (slowest/bottleneck rank across GPUs)
    return max(vals) if vals else None


def _classify_outcome(
    *,
    all_ok: bool,
    timed_out: bool,
    timed_out_in_reference: bool,
    ref_rc: int | None,
    sol_rc: int | None,
    stats: dict[str, Any] | None,
) -> str:
    if ref_rc is not None and ref_rc != 0:
        return "reference_failed_on_gpu"
    if timed_out:
        return "reference_failed_on_gpu" if timed_out_in_reference else "kcert_timeout"
    if not all_ok or (sol_rc is not None and sol_rc != 0):
        return "kcert_failed"
    if not stats:
        return "passed_no_provenance"
    fused = int(stats.get("kcert_fused_calls", 0))
    cert = int(stats.get("kcert_certified_calls", 0))
    fb = int(stats.get("nccl_fallback_calls", 0))
    if fused > 0 and fb == 0:
        return "passed_kcert_fused"
    if cert > 0 and fb == 0:
        return "passed_kcert_certified"
    if (cert > 0 or fused > 0) and fb > 0:
        return "passed_kcert_mixed_fallback"
    if fb > 0:
        return "passed_nccl_fallback_only"
    return "passed_kcert_noop_only"


def _write_markdown_report(out_md: Path, report: dict[str, Any]) -> None:
    summary = report["summary"]
    cfg = report["config"]
    gpu = report["hardware"]
    val_scope = cfg.get("sync_validation_scope") or summary.get("sync_validation_scope") or "PTX-only"
    disasm_flag = "1" if cfg.get("disassemble") else "0"
    total_instances = summary.get("total_compiled_kernel_instances", summary.get("total_compiled_kernels", 0))
    distinct_cubins = summary.get("distinct_cubin_sha256_count", 0)
    distinct_verified = summary.get("distinct_sync_verified_cubin_sha256_count", 0)
    lines: list[str] = [
        "# ParallelKernelBench Full Sweep Report (KCert Phase 9 Certified Multi-GPU Compiler)",
        "",
        "## Testbed & Configuration",
        "",
        f"- **GPUs:** `{gpu.get('gpu_count', '?')}x {', '.join(gpu.get('gpu_names', ['unknown']))}` (`sm_{gpu.get('arch', '?').replace('.', '')}`)",
        f"- **PyTorch / CUDA:** `torch {gpu.get('torch_version', '?')}` / `CUDA {gpu.get('cuda_version', '?')}`",
        f"- **Evaluator:** Unmodified `togethercomputer/ParallelKernelBench` `run_local.py --mode eval --solution cuda`",
        f"- **Parameters:** `nproc={cfg['nproc']}`, `dtype={cfg['dtype']}`, `shape=({cfg['m']}, {cfg['n']})`, `trials={cfg['trials']}`, `atol={cfg['atol']}`, `rtol={cfg['rtol']}`, `measure_perf={cfg['measure_perf']}`",
        f"- **Sync Validation Scope:** `{val_scope}` (`KCERT_PKB_DISASSEMBLE={disasm_flag}`)",
        "",
        "## Executive Summary",
        "",
        "| Metric | Count |",
        "|---|---:|",
        f"| Total ParallelKernelBench problems evaluated | **{summary['total_problems']}** |",
        f"| Reference runnable on this GPU (`ref_rc == 0`) | **{summary['reference_runnable']}** |",
        f"| Reference failed on this GPU (e.g., Hopper-only FP8/Triton on `sm_80`) | {summary['counts_by_bucket'].get('reference_failed_on_gpu', 0)} |",
        f"| **Official PKB Eval Passed (`all_ok == True`)** | **{summary['total_passed']} / {summary['reference_runnable']}** ({summary['pass_rate_of_runnable_pct']:.1f}%) |",
        f"| Passed — 100% KCert Certified Fused (0 NCCL fallbacks) | {summary['counts_by_bucket'].get('passed_kcert_fused', 0)} |",
        f"| Passed — 100% KCert Certified Collectives (0 NCCL fallbacks) | {summary['counts_by_bucket'].get('passed_kcert_certified', 0)} |",
        f"| Passed — KCert Certified + Honest NCCL Fallback (mixed) | {summary['counts_by_bucket'].get('passed_kcert_mixed_fallback', 0)} |",
        f"| Passed — Honest Host-Object / Unsupported NCCL Fallback only | {summary['counts_by_bucket'].get('passed_nccl_fallback_only', 0)} |",
        f"| Passed — Local / No-op only (0 collective calls executed) | {summary['counts_by_bucket'].get('passed_kcert_noop_only', 0)} |",
        f"| KCert Failed (mismatch / runtime error) | {summary['counts_by_bucket'].get('kcert_failed', 0)} |",
        f"| KCert Timed Out | {summary['counts_by_bucket'].get('kcert_timeout', 0)} |",
        f"| Total Certified KCert Collective Invocations (trial 0 rank 0) | {summary['total_kcert_certified_calls']} |",
        f"| Total NCCL Fallback Invocations (trial 0 rank 0) | {summary['total_nccl_fallback_calls']} |",
        f"| Distinct Compiled CUBINs (`cubin_sha256`) Sync-Verified ({val_scope}) | {distinct_verified} / {distinct_cubins} |",
        f"| Total Compiled Kernel Instances Sync-Verified ({val_scope}) | {summary['total_sync_verified_kernels']} / {total_instances} |",
        "",
    ]

    if summary.get("fallback_reasons"):
        lines.extend(
            [
                "## Honest Fallback Reasons (Complete Accounting)",
                "",
                "| Fallback Reason | Call Count |",
                "|---|---:|",
            ]
        )
        for reason, cnt in sorted(summary["fallback_reasons"].items(), key=lambda kv: (-kv[1], kv[0])):
            lines.append(f"| `{reason}` | {cnt} |")
        lines.append("")

    if summary.get("perf_summary"):
        ps = summary["perf_summary"]
        lines.extend(
            [
                "## Performance Summary (`--measure-perf`)",
                "",
                f"- **Measured Problems:** {ps['measured_count']}",
                f"- **Geometric Mean Speedup (KCert vs. PyTorch+NCCL):** `{ps['geomean_speedup']:.3f}x`",
                f"- **Median Speedup:** `{ps['median_speedup']:.3f}x`",
                f"- **Max Speedup:** `{ps['max_speedup']:.3f}x` (`{ps['max_speedup_problem']}`)",
                "",
            ]
        )

    lines.extend(
        [
            "## Per-Problem Results",
            "",
            "| # | Problem | Intake Path | Outcome | KCert Calls | NCCL Fallbacks | Sync Verified | Ref ms | KCert ms | Speedup | Notes |",
            "|---:|---|---|---|---:|---:|---|---:|---:|---:|---|",
        ]
    )

    for row in report["problems"]:
        stats = row.get("provenance_stats") or {}
        kc = int(stats.get("kcert_certified_calls", 0)) + int(stats.get("kcert_fused_calls", 0))
        fb = int(stats.get("nccl_fallback_calls", 0))
        cks = stats.get("compiled_kernels") or []
        sv = f"{sum(1 for k in cks if k.get('sync_verified') is True)}/{len(cks)}" if cks else "-"
        ref_ms = f"{row['ref_ms']:.3f}" if isinstance(row.get("ref_ms"), (int, float)) else "-"
        sol_ms = f"{row['sol_ms']:.3f}" if isinstance(row.get("sol_ms"), (int, float)) else "-"
        spd = f"{row['speedup']:.2f}x" if isinstance(row.get("speedup"), (int, float)) else "-"
        note = row.get("note", "").replace("|", "/").replace("\n", " ")[:120]
        lines.append(
            f"| {row['id']} | `{row['stem']}` | `{row['intake_path']}` | `{row['bucket']}` | "
            f"{kc} | {fb} | {sv} | {ref_ms} | {sol_ms} | {spd} | {note} |"
        )

    out_md.parent.mkdir(parents=True, exist_ok=True)
    out_md.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description="Run KCert across ParallelKernelBench via official run_local.py.")
    parser.add_argument(
        "--pkb-dir",
        "--pkb-root",
        dest="pkb_dir",
        type=Path,
        default=Path(os.environ["KCERT_PKB_DIR"]) if "KCERT_PKB_DIR" in os.environ else None,
        required="KCERT_PKB_DIR" not in os.environ,
        help="Path to cloned togethercomputer/ParallelKernelBench repository.",
    )
    parser.add_argument("--nproc", type=int, default=2, help="Number of GPUs (default: 2).")
    parser.add_argument("--dtype", default="bfloat16", choices=["bfloat16", "float32", "float16", "float64"])
    parser.add_argument("--m", type=int, default=1024)
    parser.add_argument("--n", type=int, default=1024)
    parser.add_argument("--trials", type=int, default=1)
    parser.add_argument("--atol", type=float, default=1e-2)
    parser.add_argument("--rtol", type=float, default=1e-2)
    parser.add_argument("--measure-perf", action="store_true")
    parser.add_argument("--problems", default="all", help="Comma-separated IDs/ranges (e.g. '1-10,16') or 'all'.")
    parser.add_argument("--timeout-sec", type=int, default=180, help="Per-problem subprocess timeout.")
    parser.add_argument(
        "--resume-json",
        type=Path,
        default=None,
        help="Optional existing sweep JSON to merge updated problem rows into.",
    )
    parser.add_argument(
        "--out-json",
        type=Path,
        default=REPO_ROOT / "bench" / "parallelkernelbench" / "results_pkb_87_2xa100.json",
    )
    parser.add_argument(
        "--out-md",
        type=Path,
        default=REPO_ROOT / "bench" / "parallelkernelbench" / "FULL_SWEEP_REPORT.md",
    )
    args = parser.parse_args()

    pkb_dir = args.pkb_dir.expanduser().resolve()
    ref_dir = pkb_dir / "reference"
    run_local = pkb_dir / "run_local.py"
    if not ref_dir.is_dir() or not run_local.is_file():
        print(f"Error: {pkb_dir} does not look like a ParallelKernelBench checkout", file=sys.stderr)
        return 2

    ref_files = sorted(ref_dir.glob("*.py"), key=_problem_num)
    all_ids = [_problem_num(p) for p in ref_files]
    selected_ids = _parse_problem_filter(args.problems, all_ids)
    targets = [p for p in ref_files if _problem_num(p) in selected_ids]

    arch = _detect_cuda_arch()
    hw_info = _gpu_summary()
    print(f"KCert ParallelKernelBench Sweep: {len(targets)} problem(s), nproc={args.nproc}, dtype={args.dtype}, arch=sm_{arch.replace('.', '')}")

    work_root = Path(tempfile.mkdtemp(prefix="kcert_pkb_sweep_"))
    solutions_dir = work_root / "solutions_cuda"
    prov_dir = work_root / "provenance"
    logs_dir = work_root / "pkb_logs"
    cache_dir = Path(os.environ.get("KCERT_MULTIGPU_CACHE_DIR", str(work_root / "cubin_cache")))
    solutions_dir.mkdir(parents=True, exist_ok=True)
    prov_dir.mkdir(parents=True, exist_ok=True)
    logs_dir.mkdir(parents=True, exist_ok=True)
    cache_dir.mkdir(parents=True, exist_ok=True)

    results: list[dict[str, Any]] = []
    t_sweep_start = time.monotonic()

    try:
        for idx, ref_file in enumerate(targets, start=1):
            pid = _problem_num(ref_file)
            stem = ref_file.stem
            intake = analyze_file(ref_file)
            intake_path = intake.classification
            intake_ops = sorted({c.api for c in intake.collectives})

            safe_stem = re.sub(r"[^A-Za-z0-9_]", "_", stem)
            sol_file = solutions_dir / f"{stem}_cuda.py"
            sol_file.write_text(
                _WRAPPER_TEMPLATE.format(
                    stem=stem,
                    safe_stem=safe_stem,
                    repo_root=str(REPO_ROOT),
                    ref_path=str(ref_file),
                    intake_path=intake_path,
                ),
                encoding="utf-8",
            )

            prov_path = prov_dir / f"{stem}.json"
            if prov_path.exists():
                prov_path.unlink()

            cmd = [
                sys.executable,
                str(run_local),
                "--mode",
                "eval",
                "--problem",
                stem,
                "--solution",
                "cuda",
                "--solutions-dir",
                str(solutions_dir),
                "--nproc-per-node",
                str(args.nproc),
                "--dtype",
                args.dtype,
                "--m",
                str(args.m),
                "--n",
                str(args.n),
                "--trials",
                str(args.trials),
                "--atol",
                str(args.atol),
                "--rtol",
                str(args.rtol),
                "--logs-dir",
                str(logs_dir),
            ]
            if args.measure_perf:
                cmd.extend(["--measure-perf", "--download"])

            env = {
                **os.environ,
                "PYTHONUNBUFFERED": "1",
                "TORCH_CUDA_ARCH_LIST": arch,
                "PYTHONPATH": f"{REPO_ROOT}:{os.environ.get('PYTHONPATH', '')}".rstrip(":"),
                "KCERT_MULTIGPU_CACHE_DIR": str(cache_dir),
                "KCERT_PKB_PROVENANCE_PATH": str(prov_path),
            }

            def _run_pkb_subprocess(run_cmd: list[str]) -> tuple[bool, str, str, int, float]:
                t_start = time.monotonic()
                is_to = False
                out_s = ""
                err_s = ""
                ret_c = -1
                proc = subprocess.Popen(
                    run_cmd,
                    cwd=str(pkb_dir),
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                    start_new_session=True,
                )
                try:
                    out_s, err_s = proc.communicate(timeout=args.timeout_sec)
                    ret_c = proc.returncode if proc.returncode is not None else 1
                except subprocess.TimeoutExpired:
                    is_to = True
                    # Send SIGINT first so run_local.py cleanly kills its torchrun process group
                    try:
                        proc.send_signal(signal.SIGINT)
                    except OSError:
                        pass
                    try:
                        out_s, err_s = proc.communicate(timeout=25)
                    except subprocess.TimeoutExpired:
                        try:
                            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
                        except OSError:
                            proc.kill()
                        out_s, err_s = proc.communicate()
                    # Also reap any detached torchrun/worker children for this problem stem
                    try:
                        ps_out = subprocess.check_output(
                            ["ps", "-u", str(os.getuid()), "-o", "pid=,args="],
                            text=True,
                        )
                        for ln in ps_out.splitlines():
                            parts = ln.strip().split(None, 1)
                            if len(parts) == 2 and f"pkb_{stem}_" in parts[1] and "worker.py" in parts[1]:
                                try:
                                    os.kill(int(parts[0]), signal.SIGKILL)
                                except OSError:
                                    pass
                    except Exception:
                        pass
                    ret_c = 124
                return is_to, out_s, err_s, ret_c, round(time.monotonic() - t_start, 2)

            def _is_timed_out_in_ref(is_to: bool, out_s: str, err_s: str, r_rc: Any) -> bool:
                if not is_to:
                    return False
                if "Submitting solution" not in out_s:
                    return True
                ref_part = out_s.split("Submitting solution", 1)[0]
                if "Job completed." not in ref_part:
                    return True
                return (
                    "Ctrl+C during reference" in (out_s + "\n" + err_s)
                    or r_rc == 130
                )

            timed_out, stdout, stderr, rc, elapsed_s = _run_pkb_subprocess(cmd)

            eval_json = _parse_eval_json(stdout)
            all_ok = bool(eval_json.get("all_ok")) if eval_json else False
            trials_data = (eval_json or {}).get("trials") or []
            ref_rc = trials_data[0].get("reference_returncode") if trials_data else None
            sol_rc = trials_data[0].get("solution_returncode") if trials_data else None
            trial_res = trials_data[0].get("result") if trials_data else ("timeout" if timed_out else "unknown")

            timed_out_in_ref = _is_timed_out_in_ref(timed_out, stdout, stderr, ref_rc)
            perf_ref_timeout_fallback = False
            if args.measure_perf and timed_out_in_ref:
                # Re-run once in official --mode eval (without --measure-perf) when the
                # unmodified NCCL reference itself hung during 600-iter perf timing
                # (e.g. #48_fsdp_and_tp leaking 3x dist.new_group()/iter in reference).
                if prov_path.exists():
                    prov_path.unlink()
                prob_log_dir_pre = logs_dir / f"problem_{stem}"
                if prob_log_dir_pre.is_dir():
                    shutil.rmtree(prob_log_dir_pre, ignore_errors=True)
                eval_only_cmd = [c for c in cmd if c not in ("--measure-perf", "--download")]
                timed_out, stdout, stderr, rc, elapsed_eval_s = _run_pkb_subprocess(eval_only_cmd)
                elapsed_s = round(elapsed_s + elapsed_eval_s, 2)
                eval_json = _parse_eval_json(stdout)
                all_ok = bool(eval_json.get("all_ok")) if eval_json else False
                trials_data = (eval_json or {}).get("trials") or []
                ref_rc = trials_data[0].get("reference_returncode") if trials_data else None
                sol_rc = trials_data[0].get("solution_returncode") if trials_data else None
                trial_res = trials_data[0].get("result") if trials_data else ("timeout" if timed_out else "unknown")
                timed_out_in_ref = _is_timed_out_in_ref(timed_out, stdout, stderr, ref_rc)
                perf_ref_timeout_fallback = True

            prov_stats: dict[str, Any] | None = None
            prov_plans: list[dict[str, Any]] = []
            if prov_path.is_file():
                try:
                    prov_doc = json.loads(prov_path.read_text(encoding="utf-8"))
                    prov_stats = prov_doc.get("stats")
                    raw_plans = prov_doc.get("generic_fusion_plans")
                    if isinstance(raw_plans, list):
                        prov_plans = raw_plans
                except Exception:
                    prov_stats = None
                    prov_plans = []

            bucket = _classify_outcome(
                all_ok=all_ok,
                timed_out=timed_out,
                timed_out_in_reference=timed_out_in_ref,
                ref_rc=ref_rc,
                sol_rc=sol_rc,
                stats=prov_stats,
            )

            ref_ms: float | None = None
            sol_ms: float | None = None
            speedup: float | None = None
            if args.measure_perf and all_ok and not perf_ref_timeout_fallback:
                ref_ms = _read_downloaded_perf_ms(logs_dir, stem, "reference")
                sol_ms = _read_downloaded_perf_ms(logs_dir, stem, "cuda")
                if ref_ms is None and trials_data:
                    ref_ms = _extract_perf_ms(trials_data[0], "reference")
                if sol_ms is None and trials_data:
                    sol_ms = _extract_perf_ms(trials_data[0], "solution")
                if ref_ms and sol_ms and sol_ms > 0:
                    speedup = round(ref_ms / sol_ms, 3)

            # Concise diagnostic note (sanitized of temp paths)
            note = ""
            if perf_ref_timeout_fallback and all_ok:
                note = "eval PASS; --measure-perf omitted: unmodified NCCL reference hangs leaking 3x new_group/iter across 600 perf iters"
                if prov_stats and prov_stats.get("fallback_reasons"):
                    note += " | fallbacks: " + ", ".join(
                        f"{k}={v}" for k, v in sorted(prov_stats["fallback_reasons"].items())
                    )
            elif bucket == "reference_failed_on_gpu":
                err_txt = (trials_data[0].get("reference_stderr") or stderr or stdout) if trials_data else stderr
                last_lines = [ln.strip() for ln in str(err_txt).splitlines() if ln.strip()]
                note = last_lines[-1][:140] if last_lines else f"reference_rc={ref_rc}"
            elif bucket in ("kcert_failed", "kcert_timeout"):
                if trials_data and trials_data[0].get("compare"):
                    errs = trials_data[0]["compare"].get("errors")
                    if errs:
                        note = str(errs[0])[:140]
                if not note:
                    err_txt = (trials_data[0].get("solution_stderr") or stderr or stdout) if trials_data else stderr
                    last_lines = [ln.strip() for ln in str(err_txt).splitlines() if ln.strip()]
                    note = last_lines[-1][:140] if last_lines else f"result={trial_res}, sol_rc={sol_rc}"
            elif prov_stats and prov_stats.get("fallback_reasons"):
                note = "fallbacks: " + ", ".join(f"{k}={v}" for k, v in sorted(prov_stats["fallback_reasons"].items()))

            row = {
                "id": pid,
                "stem": stem,
                "intake_path": intake_path,
                "intake_ops": intake_ops,
                "bucket": bucket,
                "all_ok": all_ok,
                "trial_result": trial_res,
                "reference_returncode": ref_rc,
                "solution_returncode": sol_rc,
                "returncode": rc,
                "elapsed_sec": elapsed_s,
                "generic_fusion_plans": prov_plans,
                "provenance_stats": prov_stats,
                "ref_ms": ref_ms,
                "sol_ms": sol_ms,
                "speedup": speedup,
                "note": note,
            }
            results.append(row)

            kc_calls = (
                int((prov_stats or {}).get("kcert_certified_calls", 0))
                + int((prov_stats or {}).get("kcert_fused_calls", 0))
            )
            fb_calls = int((prov_stats or {}).get("nccl_fallback_calls", 0))
            perf_str = (
                f", ref={ref_ms:.3f}ms sol={sol_ms:.3f}ms ({speedup:.2f}x)"
                if isinstance(ref_ms, (int, float)) and isinstance(sol_ms, (int, float)) and isinstance(speedup, (int, float))
                else ""
            )
            print(
                f"[{idx:02d}/{len(targets):02d}] #{pid:02d} {stem:<42s} -> {bucket:<28s} "
                f"(kcert={kc_calls}, fb={fb_calls}, {elapsed_s:.1f}s{perf_str})"
                + (f"  | {note[:80]}" if note else ""),
                flush=True,
            )

            # Remove downloaded rank .pt tensors per problem to save disk space
            prob_log_dir = logs_dir / f"problem_{stem}"
            if prob_log_dir.is_dir():
                shutil.rmtree(prob_log_dir, ignore_errors=True)

        # Optional merge with prior sweep JSON (keeps prior rows for problems not re-run)
        if args.resume_json is not None and args.resume_json.is_file():
            prev = json.loads(args.resume_json.read_text(encoding="utf-8"))
            by_id: dict[int, dict[str, Any]] = {
                int(r["id"]): r for r in prev.get("problems", [])
            }
            for r in results:
                by_id[int(r["id"])] = r
            results = [by_id[k] for k in sorted(by_id)]

        # Aggregate honest summary
        disassemble_enabled = os.environ.get("KCERT_PKB_DISASSEMBLE", "1") != "0"
        sync_validation_scope = "PTX+SASS" if disassemble_enabled else "PTX-only"
        counts_by_bucket: dict[str, int] = {}
        fallback_reasons: dict[str, int] = {}
        total_cert = 0
        total_fused = 0
        total_fb = 0
        total_compiled = 0
        total_sync_verified = 0
        distinct_cubins: set[str] = set()
        distinct_sync_verified_cubins: set[str] = set()
        speedups: list[tuple[str, float]] = []

        for r in results:
            b = r["bucket"]
            counts_by_bucket[b] = counts_by_bucket.get(b, 0) + 1
            st = r.get("provenance_stats") or {}
            total_cert += int(st.get("kcert_certified_calls", 0))
            total_fused += int(st.get("kcert_fused_calls", 0))
            total_fb += int(st.get("nccl_fallback_calls", 0))
            for k, v in (st.get("fallback_reasons") or {}).items():
                fallback_reasons[k] = fallback_reasons.get(k, 0) + int(v)
            for ck in st.get("compiled_kernels") or []:
                total_compiled += 1
                sha = ck.get("cubin_sha256")
                if isinstance(sha, str) and sha:
                    distinct_cubins.add(sha)
                if ck.get("sync_verified") is True:
                    total_sync_verified += 1
                    if isinstance(sha, str) and sha:
                        distinct_sync_verified_cubins.add(sha)
            if isinstance(r.get("speedup"), (int, float)) and r["speedup"] > 0:
                speedups.append((r["stem"], float(r["speedup"])))

        ref_failed = counts_by_bucket.get("reference_failed_on_gpu", 0)
        ref_runnable = len(results) - ref_failed
        total_passed = sum(1 for r in results if r["all_ok"])

        perf_summary: dict[str, Any] | None = None
        if speedups:
            import math

            vals = sorted(s for _, s in speedups)
            gm = math.exp(sum(math.log(s) for s in vals) / len(vals))
            med = vals[len(vals) // 2]
            best_stem, best_s = max(speedups, key=lambda kv: kv[1])
            perf_summary = {
                "measured_count": len(speedups),
                "geomean_speedup": round(gm, 3),
                "median_speedup": round(med, 3),
                "max_speedup": round(best_s, 3),
                "max_speedup_problem": best_stem,
            }

        report = {
            "schema": "kcert.parallelkernelbench-sweep/v1",
            "hardware": hw_info,
            "config": {
                "nproc": args.nproc,
                "dtype": args.dtype,
                "m": args.m,
                "n": args.n,
                "trials": args.trials,
                "atol": args.atol,
                "rtol": args.rtol,
                "measure_perf": args.measure_perf,
                "disassemble": disassemble_enabled,
                "sync_validation_scope": sync_validation_scope,
                "elapsed_total_sec": round(time.monotonic() - t_sweep_start, 2),
            },
            "summary": {
                "total_problems": len(results),
                "reference_runnable": ref_runnable,
                "total_passed": total_passed,
                "pass_rate_of_runnable_pct": round(100.0 * total_passed / max(1, ref_runnable), 2),
                "counts_by_bucket": counts_by_bucket,
                "total_kcert_certified_calls": total_cert + total_fused,
                "total_kcert_fused_calls": total_fused,
                "total_nccl_fallback_calls": total_fb,
                "fallback_reasons": fallback_reasons,
                "total_compiled_kernel_instances": total_compiled,
                "total_compiled_kernels": total_compiled,
                "total_sync_verified_kernels": total_sync_verified,
                "distinct_cubin_sha256_count": len(distinct_cubins),
                "distinct_sync_verified_cubin_sha256_count": len(distinct_sync_verified_cubins),
                "sync_validation_scope": sync_validation_scope,
                "perf_summary": perf_summary,
            },
            "problems": results,
        }

        args.out_json.parent.mkdir(parents=True, exist_ok=True)
        args.out_json.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        _write_markdown_report(args.out_md, report)

        print("\n=== ParallelKernelBench Sweep Complete ===")
        print(json.dumps(report["summary"], indent=2))
        return 0
    finally:
        shutil.rmtree(work_root, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
