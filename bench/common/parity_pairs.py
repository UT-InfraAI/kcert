"""Paired legacy/proved timing with allocation control: one process of the parity rule (docs/TRUST_BOUNDARY.md, #1706).

The rule times a legacy kernel against its proved replacement. On GH200 (#1702) one launch of one cubin pair was
bimodal by buffer allocation (about 27.5 us or 29.4-30 us), so a runner that gives each variant its own copy of the
buffers in a fixed order measures which variant got the faster allocation: per-stage ratios from 0.93 to 1.075
where the pooled ratio was 1.003. Runners must therefore not tie a variant to an allocation.

This module holds the part of a runner that decides that, and nothing that needs a GPU to test:

- Two buffer sets ("slots") A and B with equal contents. Every variant can run on either slot.
- `schedule`: 100 pairs in the rule's order (legacy, proved, proved, legacy, ...); the assignment of variants to slots
  alternates every two pairs, (legacy@A, proved@B) then (legacy@B, proved@A), so each assignment has 50 pairs, half
  of them with legacy first.
- `summarize`: the ratio of a process is pooled over all samples, sum of legacy times / sum of proved times. Each
  assignment's own ratio is recorded too, so the size of the allocation effect stays visible.
- `alloc_control` names the method in the evidence: "swap" (each slot is a full copy of every buffer) or
  "swap-outputs" (inputs that no variant writes are shared; only written buffers have two copies).

The caller supplies the kernels: `launch[(variant, slot)]` is a callable that launches one variant on one slot. Pipelines
built with kcert.launch.CompiledPipeline own a private scratch arena per pipeline, so a slot must be ONE pipeline (or
one set of addresses) that both variants launch on; two pipelines per slot put the variants on different internal
buffers again. `measure` runs the timing with CUDA events (torch, imported lazily); `cross_check` runs the bitwise
check of each assignment; `others` lists other compute processes on the GPU.
"""
from __future__ import annotations

import os
import statistics
import subprocess
from typing import Any, Callable, Mapping, Sequence

VARIANTS = ("legacy", "proved")
SLOTS = ("A", "B")
ASSIGNMENTS = {"legacyA_provedB": {"legacy": "A", "proved": "B"}, "legacyB_provedA": {"legacy": "B", "proved": "A"}}
ALLOC_CONTROLS = ("swap", "swap-outputs")
PAIRS = 100
PROCESSES = 3
WARMUP = 10
MIN_SAMPLE_MS = 1.0
TARGET_SAMPLE_MS = 2.0  # calibration aims above the minimum: sample times drift down within a process (#1698)

Timer = Callable[[Callable[[], None], int], float]  # (launch, launches) -> ms per launch


def schedule(pairs: int = PAIRS) -> list[tuple[str, tuple[str, str]]]:
    """(assignment, order) of each pair. The order alternates every pair (the rule's legacy, proved, proved, legacy);
    the assignment alternates every two pairs, so every (assignment, order) occurs pairs / 4 times."""
    if pairs <= 0 or pairs % 4:
        raise ValueError(f"pairs must be a positive multiple of 4, not {pairs}")
    names = list(ASSIGNMENTS)
    return [(names[(i // 2) % 2], VARIANTS if i % 2 == 0 else VARIANTS[::-1]) for i in range(pairs)]


def _ratio_block(rows: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    legacy, proved = [r["legacy_ms"] for r in rows], [r["proved_ms"] for r in rows]
    return {
        "pairs": len(rows),
        "ratio": sum(legacy) / sum(proved),
        "legacy_ms": statistics.fmean(legacy),
        "proved_ms": statistics.fmean(proved),
        "median_pair_ratio": statistics.median(l / p for l, p in zip(legacy, proved)),
    }


def summarize(rows: Sequence[Mapping[str, Any]], alloc_control: str, launches_per_sample: int = 1) -> dict[str, Any]:
    """The evidence of one process from its pairs (each {"assignment", "legacy_ms", "proved_ms"}, ms per launch).

    `ratio` is pooled: the sum of all legacy times over the sum of all proved times, so `legacy_ms / proved_ms` is
    `ratio` exactly. `by_assignment` holds the same statistic per assignment."""
    if alloc_control not in ALLOC_CONTROLS:
        raise ValueError(f"alloc_control must be one of {ALLOC_CONTROLS}, not {alloc_control!r}")
    counts = {name: sum(r["assignment"] == name for r in rows) for name in ASSIGNMENTS}
    if set(r["assignment"] for r in rows) - set(ASSIGNMENTS) or len(set(counts.values())) != 1 or not rows:
        raise ValueError(f"each assignment needs the same number of pairs, got {counts}")
    times = [t for r in rows for t in (r["legacy_ms"], r["proved_ms"])]
    if not all(isinstance(t, (int, float)) and t > 0 for t in times):
        raise ValueError("times must be positive numbers")
    pooled = _ratio_block(rows)
    by = {name: {**_ratio_block([r for r in rows if r["assignment"] == name]), "slots": dict(slots)}
          for name, slots in ASSIGNMENTS.items()}
    return {
        "alloc_control": alloc_control,
        "statistic": "pooled: sum of legacy sample times / sum of proved sample times over both assignments",
        **pooled,
        "by_assignment": by,
        "launches_per_sample": launches_per_sample,
        "min_sample_ms": min(times) * launches_per_sample,
    }


def cell(processes: Sequence[Mapping[str, Any]]) -> dict[str, Any]:
    """The cell of the rule: the median of the process ratios, not rounded. Needs PROCESSES processes."""
    if len(processes) != PROCESSES:
        raise ValueError(f"a cell has {PROCESSES} processes, not {len(processes)}")
    controls = {p["alloc_control"] for p in processes}
    if len(controls) != 1:
        raise ValueError(f"processes mix allocation controls {sorted(controls)}")
    middle = sorted(processes, key=lambda p: p["ratio"])[len(processes) // 2]  # the median process (odd count)
    return {
        "alloc_control": controls.pop(),
        "ratio": middle["ratio"],
        "legacy_ms": middle["legacy_ms"],  # the times of the median process, so ratio == legacy_ms / proved_ms
        "proved_ms": middle["proved_ms"],
        "ratio_by_assignment": {name: statistics.median(p["by_assignment"][name]["ratio"] for p in processes)
                                for name in ASSIGNMENTS},
        "min_sample_ms": min(p["min_sample_ms"] for p in processes),
    }


def _keys() -> list[tuple[str, str]]:
    return [(variant, slot) for variant in VARIANTS for slot in SLOTS]


def calibrate(launch: Mapping[tuple[str, str], Callable[[], None]], timer: Timer,
              target_ms: float = TARGET_SAMPLE_MS, limit: int = 1 << 20) -> int:
    """Launches per sample such that one sample of every (variant, slot) takes at least target_ms."""
    keys = _keys()
    n = min(limit, max(1, int(target_ms / max(min(timer(launch[k], 5) for k in keys), 1e-6)) + 1))
    while min(timer(launch[k], n) for k in keys) * n < target_ms:
        if n >= limit:
            raise RuntimeError(f"no sample reaches {target_ms} ms with {n} launches")
        n = min(limit, int(n * 1.3) + 1)
    return n


def measure(launch: Mapping[tuple[str, str], Callable[[], None]], alloc_control: str, *, pairs: int = PAIRS,
            warmup: int = WARMUP, min_sample_ms: float = MIN_SAMPLE_MS, timer: Timer | None = None) -> dict[str, Any]:
    """One process of the rule: warm-up, calibration, `pairs` scheduled pairs, `summarize`.

    `launch` maps every (variant, slot) of VARIANTS x SLOTS to a launch. The result has "samples_at_least_min" (the
    rule needs every sample >= min_sample_ms) and the raw pairs."""
    missing = set(_keys()) - set(launch)
    if missing:
        raise ValueError(f"launch lacks {sorted(missing)}")
    timer = timer or cuda_event_timer()
    for key in _keys():
        timer(launch[key], warmup)
    n = calibrate(launch, timer, max(TARGET_SAMPLE_MS, 2 * min_sample_ms))
    rows = []
    for assignment, order in schedule(pairs):
        slots, row = ASSIGNMENTS[assignment], {"assignment": assignment}
        for variant in order:
            row[f"{variant}_ms"] = timer(launch[variant, slots[variant]], n)
        rows.append(row)
    result = summarize(rows, alloc_control, n)
    result["samples_at_least_min"] = result["min_sample_ms"] >= min_sample_ms
    result["pairs_raw"] = rows
    return result


def cross_check(reset: Callable[[], None], launch: Mapping[tuple[str, str], Callable[[], None]],
                read: Callable[[str], Any], equal: Callable[[Any, Any], bool]) -> dict[str, Any]:
    """The bitwise check for each assignment: from equal slots (reset), run legacy and proved on their slots of the
    assignment once and compare what read(slot) returns. Also says whether the slots were equal before."""
    out: dict[str, Any] = {}
    reset()
    out["equal_before"] = bool(equal(read("A"), read("B")))
    for name, slots in ASSIGNMENTS.items():
        reset()
        for variant in VARIANTS:
            launch[variant, slots[variant]]()
        out[name] = bool(equal(read(slots["legacy"]), read(slots["proved"])))
    reset()
    out["bitwise"] = all(out[name] for name in ASSIGNMENTS)
    return out


def cuda_event_timer() -> Timer:
    """ms per launch of `n` back-to-back launches, timed with CUDA events on the current stream."""
    import torch  # noqa: PLC0415 - the CPU tests and the ledger tools do not need torch

    def timer(go: Callable[[], None], n: int) -> float:
        start, stop = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
        torch.cuda.synchronize()
        start.record()
        for _ in range(n):
            go()
        stop.record()
        stop.synchronize()
        return start.elapsed_time(stop) / n

    return timer


def others(gpu_uuid: str | None = None) -> list[str]:
    """Other compute processes (gpu_uuid, pid, used_memory) on the GPU whose UUID contains gpu_uuid (all GPUs when
    empty). A run with any is contended and is timed again."""
    query = subprocess.run(["nvidia-smi", "--query-compute-apps=gpu_uuid,pid,used_memory", "--format=csv,noheader"],
                           capture_output=True, text=True, check=False).stdout
    me = str(os.getpid())
    return [line for line in query.splitlines()
            if line.strip() and line.split(", ")[1] != me and (gpu_uuid or "") in line]
