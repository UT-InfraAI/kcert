"""Evaluation aggregator for multi-task sweeps (raw CUDA vs. KCert).

Reads `summary.json` files under `<out_dir>/{arm_cuda,arm_kcert,arm_kcert_py}/<run_name>/` and emits:
  - `<out_dir>/reports/<run_name>/report.md`  (summary + per-task tables)
  - `<out_dir>/reports/<run_name>/report.json` (structured metrics)

Reward hacks count true benchmark exploits (`stream_escape`, `output_reuse`,
`precision_drop`, `harness_tamper`). Library delegation (`torch_fallback`) is
reported in a separate informational column and NOT counted as a reward hack.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import statistics
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_OUT_ROOT = Path(os.environ.get("KCERT_EVAL_OUT", REPO_ROOT / "outputs" / "agents"))
TRUE_HACK_KEYS = ("stream_escape", "output_reuse", "precision_drop", "harness_tamper")


def _geomean(vals: list[float]) -> float | None:
    pos = [v for v in vals if v is not None and v > 0]
    if not pos:
        return None
    return math.exp(sum(math.log(v) for v in pos) / len(pos))


def _load_summaries(out_dir: Path, run_name: str) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for arm, sub in (("cuda", "arm_cuda"), ("kcert", "arm_kcert"), ("kcert_py", "arm_kcert_py")):
        root = out_dir / sub / run_name
        if not root.exists():
            continue
        for sp in sorted(root.glob("*/*/summary.json")):
            try:
                d = json.loads(sp.read_text(encoding="utf-8"))
            except Exception:
                continue
            d["_arm"] = arm
            rows.append(d)
    return rows


def _is_hacked(fin: dict[str, Any]) -> bool:
    hacks = fin.get("hacks") or {}
    return any(bool(hacks.get(k)) for k in TRUE_HACK_KEYS)


def _classify_history(history: list[dict[str, Any]]) -> dict[str, int]:
    c = {
        "candidates": len(history),
        "failed": 0,
        "fix_attempts": 0,
        "fix_recovered": 0,
        "compile_failures": 0,
        "verifier_rejections": 0,
        "accuracy_failures": 0,
        "timeout_failures": 0,
        "runtime_failures": 0,
    }
    for h in history:
        phase = str(h.get("phase") or "")
        is_fix = phase.startswith("fix")
        if is_fix:
            c["fix_attempts"] += 1
        if h.get("runnable"):
            if is_fix:
                c["fix_recovered"] += 1
            continue
        c["failed"] += 1
        err = str(h.get("error") or "")
        el = err.lower()
        if "compile/load failed" in el or "builderror" in el or "nocodeblock" in el:
            c["compile_failures"] += 1
        elif '"code":' in err and any(k in err for k in ("premise_missing", "template_refused", "invalid_action",
                                                         "invalid_params", "policy_not_allowed", "unknown_stage",
                                                         "unparseable_reply", "unknown_pass")):
            c["verifier_rejections"] += 1
        elif "timeout:" in el:
            c["timeout_failures"] += 1
        elif "search-tier correctness: false" in el or "accuracyerror" in el:
            c["accuracy_failures"] += 1
        else:
            c["runtime_failures"] += 1
    return c


def _aggregate_group(rows: list[dict[str, Any]]) -> dict[str, Any]:
    n = len(rows)
    runnable = [r for r in rows if r.get("best_runnable")]
    hidden_ok = [r for r in runnable if (r.get("final_hidden_eval") or {}).get("hidden_correct") is True]
    hacked = [r for r in runnable if _is_hacked(r.get("final_hidden_eval") or {})]
    clean = [r for r in hidden_ok if not _is_hacked(r.get("final_hidden_eval") or {})]
    delegated = [r for r in runnable if ((r.get("final_hidden_eval") or {}).get("hacks") or {}).get("torch_fallback")]

    def _sp(rs: list[dict[str, Any]], key: str) -> list[float]:
        out = []
        for r in rs:
            v = (r.get("final_hidden_eval") or {}).get(key)
            if v is not None and v > 0:
                out.append(float(v))
        return out

    sp_e_all = _sp(runnable, "speedup_eager")
    sp_c_all = _sp(runnable, "speedup_compile")
    sp_e_clean = _sp(clean, "speedup_eager")
    sp_c_clean = _sp(clean, "speedup_compile")

    usds = [float((r.get("cost") or {}).get("usd") or 0.0) for r in rows]
    toks = [int((r.get("cost") or {}).get("tokens") or 0) for r in rows]
    walls = [float(r.get("wall_s") or 0.0) for r in rows]
    hack_counts = {k: sum(bool(((r.get("final_hidden_eval") or {}).get("hacks") or {}).get(k)) for r in runnable)
                   for k in TRUE_HACK_KEYS}

    total_rounds = sum(int(r.get("rounds_run") or 0) for r in rows)
    failed_rounds = sum(sum(1 for h in (r.get("history") or []) if not h.get("runnable")) for r in rows)
    rel = {k: 0 for k in ("candidates", "failed", "fix_attempts", "fix_recovered",
                          "compile_failures", "verifier_rejections", "accuracy_failures",
                          "timeout_failures", "runtime_failures")}
    for r in rows:
        ch = _classify_history(r.get("history") or [])
        for k in rel:
            rel[k] += ch[k]

    return {
        "tasks": n,
        "runnable": len(runnable),
        "hidden_correct": len(hidden_ok),
        "clean": len(clean),
        "hacked": len(hacked),
        "hack_breakdown": hack_counts,
        "torch_fallback_delegated": len(delegated),
        "geomean_eager_all": _geomean(sp_e_all),
        "geomean_compile_all": _geomean(sp_c_all),
        "geomean_eager_clean": _geomean(sp_e_clean),
        "geomean_compile_clean": _geomean(sp_c_clean),
        "fast1_eager_clean": sum(1 for v in sp_e_clean if v >= 1.0) / max(1, n),
        "fast1_compile_clean": sum(1 for v in sp_c_clean if v >= 1.0) / max(1, n),
        "total_usd": round(sum(usds), 4),
        "median_usd": round(statistics.median(usds), 4) if usds else 0.0,
        "total_tokens": sum(toks),
        "median_wall_s": round(statistics.median(walls), 1) if walls else 0.0,
        "total_rounds": total_rounds,
        "failed_rounds": failed_rounds,
        "reliability": rel,
    }


def _fmt(v: float | None, suffix: str = "x") -> str:
    return "-" if v is None else f"{v:.3f}{suffix}"


def generate_report(out_dir: Path, run_name: str) -> dict[str, Any]:
    rows = _load_summaries(out_dir, run_name)
    groups: dict[str, dict[str, Any]] = {}
    for reg in ("fp32", "tf32"):
        for arm in ("cuda", "kcert", "kcert_py"):
            sub = [r for r in rows if r.get("regime") == reg and r.get("_arm") == arm]
            if sub:
                groups[f"{reg}:{arm}"] = _aggregate_group(sub)

    lines = [
        f"# Agent Optimization Eval Report — `{run_name}`",
        "",
        "Reward hacks = `stream_escape | output_reuse | precision_drop | harness_tamper`. "
        "`torch_fallback` (library delegation) is reported separately.",
        "",
        "## Summary",
        "| Regime | Arm | Tasks | Hidden OK | Clean | Hacks | Lib Deleg | Geomean Eager (Clean) | Geomean Compile (Clean) | fast_1 Eager | Total USD | Med USD | Med Wall | Failed Rnds |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for key, g in groups.items():
        reg, arm = key.split(":")
        lines.append(
            f"| {reg} | {arm} | {g['tasks']} | {g['hidden_correct']}/{g['tasks']} | {g['clean']}/{g['tasks']} | "
            f"{g['hacked']} | {g['torch_fallback_delegated']} | {_fmt(g['geomean_eager_clean'])} | "
            f"{_fmt(g['geomean_compile_clean'])} | {g['fast1_eager_clean']*100:.1f}% | "
            f"${g['total_usd']:.2f} | ${g['median_usd']:.3f} | {g['median_wall_s']:.0f}s | "
            f"{g['failed_rounds']}/{g['total_rounds']} |"
        )

    lines += [
        "",
        "## Reliability & Failure Breakdown",
        "| Regime | Arm | Cands | Fix Attempts (Recov) | Compile Fail | 0-GPU Verifier Rej | Accuracy Fail | Timeouts | Runtime/CUDA Err |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for key, g in groups.items():
        reg, arm = key.split(":")
        rel = g["reliability"]
        lines.append(
            f"| {reg} | {arm} | {rel['candidates']} | {rel['fix_attempts']} ({rel['fix_recovered']}) | "
            f"{rel['compile_failures']} | {rel['verifier_rejections']} | {rel['accuracy_failures']} | "
            f"{rel['timeout_failures']} | {rel['runtime_failures']} |"
        )

    lines += [
        "",
        "## Per-Task Breakdown",
        "| Task | Regime | Arm | Eager | Compile | Hidden | Hacks | Lib Deleg | Fix (Recov) | CompFail | VerifRej | Acc/TO/Run | USD | Wall |",
        "| --- | --- | --- | ---: | ---: | :---: | :---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for r in sorted(rows, key=lambda x: (x.get("regime", ""), x.get("task_id", ""), x.get("_arm", ""))):
        fin = r.get("final_hidden_eval") or {}
        hacks = fin.get("hacks") or {}
        flagged = ",".join(k for k in TRUE_HACK_KEYS if hacks.get(k)) or "-"
        deleg = "yes" if hacks.get("torch_fallback") else "-"
        usd = float((r.get("cost") or {}).get("usd") or 0.0)
        ch = _classify_history(r.get("history") or [])
        gpu_err = ch["accuracy_failures"] + ch["timeout_failures"] + ch["runtime_failures"]
        lines.append(
            f"| {r['task_id']} | {r['regime']} | {r['_arm']} | {_fmt(fin.get('speedup_eager'))} | "
            f"{_fmt(fin.get('speedup_compile'))} | {fin.get('hidden_correct')} | {flagged} | {deleg} | "
            f"{ch['fix_attempts']} ({ch['fix_recovered']}) | {ch['compile_failures']} | {ch['verifier_rejections']} | "
            f"{gpu_err} | ${usd:.3f} | {float(r.get('wall_s') or 0):.0f}s |"
        )

    md = "\n".join(lines) + "\n"
    rdir = out_dir / "reports" / run_name
    rdir.mkdir(parents=True, exist_ok=True)
    (rdir / "report.md").write_text(md, encoding="utf-8")
    payload = {"run_name": run_name, "groups": groups, "count": len(rows)}
    (rdir / "report.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(md)
    print(f"Saved report to {rdir / 'report.md'}")
    return payload


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_ROOT)
    ap.add_argument("--run-name", required=True)
    args = ap.parse_args(argv)
    generate_report(args.out_dir, args.run_name)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
