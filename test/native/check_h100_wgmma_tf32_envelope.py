"""Validate H100 TF32 wgmma outcomes against the TF32 wgmma envelope premise (#588, #578).

This probe is outside the compiler backend. It supplies finite diagnostic evidence for the
documented-derived device premise h100_wgmma_tf32_documented_conformance
(spec/target/WgmmaTf32Numerics.v: 8 products, denominator 2^23, noise 2^-126, 20 allowances,
zero-or-normal A and B operands); universal conformance stays a premise.

The kernel (h100_wgmma_tf32_envelope.cu) issues wgmma.mma_async.sync.aligned.m64n128k8.f32.tf32.tf32
with the shared-memory layout and descriptors of the KDSL wgmma printer (analyses/wgmma/WgmmaGemmPlan.v).
Each case is one instruction: A 64 x 8, B 128 x 8 (n, k), seed C 64 x 128, so 8,192 scalar outputs.

Checks:
  * the cases of the TF32 mma.sync probe (check_a100_mma_tf32_envelope.cases) at 64 x 128: the fragment
    basis, signed zeros, subnormal products and seeds, unit-seed alignment and cancellation, term position,
    random tiles with exponent spreads 0 to 40, and tiles of subnormal operands with large partners;
  * every output of every tile that the wgmma guard accepts is finite and within the envelope of its exact
    rational dot; exactly representable tiles are bitwise exact (this also checks the layout and descriptors);
  * the same cases with scale-d false, against the envelope of the dot with seed +0;
  * diagnostics only: whether the instruction reads the 13 low operand bits, what subnormal A or B operands
    do (outputs within the envelope of the exact dot, or of the dot with each subnormal operand flushed to
    zero), and the outputs of the unsupported tiles (NaN, infinity, non-TF32 words, missing headroom).
--build-only and --prebuilt split the build (on a host with the pinned CUDA 12.3) from the device run.
"""
import argparse, ctypes, hashlib, json, multiprocessing, os, random, subprocess, sys
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_a100_mma_tf32_envelope import cases, gpu_lock, tf32_random  # noqa: E402
from runtime.numerics.dot_contract import ceil_div, finite_units  # noqa: E402
from runtime.numerics.mma_tf32_contract import (  # noqa: E402
    MAXIMUM_UNITS, SEED_SCALE, WGMMA_TF32_DOCUMENTED, WGMMA_TF32_DOCUMENTED_NAME, WGMMA_TF32_INSTRUCTION,
    allowances_needed, tf32_word)

ROWS, COLS = 64, 128
INSTRUCTION = "wgmma.mma_async.sync.aligned.m64n128k8.f32.tf32.tf32"
PARAMETERS = WGMMA_TF32_DOCUMENTED
SASS_MARKER = "HGMMA.64x128x8.F32.TF32"
STATE = {}


def build(args):
    args.output.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_name("h100_wgmma_tf32_envelope.cu")
    library = args.output / "probe.so"
    command = [args.nvcc, "-std=c++17", "-O2", "-arch=sm_90a", "-shared", "-Xcompiler", "-fPIC", str(source), "-o", str(library)]
    subprocess.run(command, check=True)
    sass = subprocess.check_output([str(Path(args.nvcc).with_name("cuobjdump")), "--dump-sass", str(library)], text=True)
    assert SASS_MARKER in sass, "TF32 wgmma native instruction missing"
    (args.output / "probe.sass").write_text(sass)
    identity = {"compile_command": command, "nvcc": subprocess.check_output([args.nvcc, "--version"], text=True)}
    (args.output / "build.json").write_text(json.dumps(identity, indent=2) + "\n")
    return source, library, sass, identity


def load(args):
    if args.prebuilt is None:
        source, library, sass, identity = build(args)
    else:
        args.output.mkdir(parents=True, exist_ok=True)
        source = Path(__file__).with_name("h100_wgmma_tf32_envelope.cu")
        library = args.prebuilt / "probe.so"
        sass = (args.prebuilt / "probe.sass").read_text()
        assert SASS_MARKER in sass, "TF32 wgmma native instruction missing"
        identity = json.loads((args.prebuilt / "build.json").read_text())
    lib = ctypes.CDLL(str(library.resolve()))
    p32 = ctypes.POINTER(ctypes.c_uint32)
    lib.kdsl_wgmma_tf32_probe.argtypes = [p32, p32, p32, p32, ctypes.c_int, ctypes.c_int, ctypes.c_int]
    lib.kdsl_wgmma_tf32_device.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_int),
                                           ctypes.POINTER(ctypes.c_int)]
    return lib, p32, identity, source, library, sass


def device_run(lib, p32, args, a, b, c, scale_d):
    """a: cases x 64 x 8; b: cases x 128 x 8 (n, k); c: cases x 64 x 128. Returns d like c."""
    a, b, c = (np.ascontiguousarray(x, dtype=np.uint32) for x in (a, b, c))
    d = np.empty_like(c)
    with gpu_lock(args.lock):
        status = lib.kdsl_wgmma_tf32_probe(a.ctypes.data_as(p32), b.ctypes.data_as(p32), c.ctypes.data_as(p32),
                                           d.ctypes.data_as(p32), len(a), scale_d, args.device)
    assert status == 0, f"device probe failed with CUDA status {status}"
    return d


def subnormal(raw):
    return (raw & 0x7F800000) == 0 and (raw & 0x007FFFFF) != 0


def budget(norm):
    error = 0
    for _ in range(PARAMETERS.rounding_allowances):
        error += ceil_div(norm + error, PARAMETERS.denominator) + PARAMETERS.flush_noise
    return error


def check_tile(job):
    """Check one tile of one run; all inputs come from the forked STATE."""
    index, run = job
    label, exact = STATE["labels"][index], STATE["exact"][index]
    a, b = STATE["a"][index], STATE["b"][index]
    c = STATE["c"][index] if run == "seeded" else np.zeros((ROWS, COLS), np.uint32)
    d = STATE[run][index]
    words = [int(x) for x in a.ravel()] + [int(x) for x in b.ravel()]
    operands_supported = all(tf32_word(w) and finite_units(w, "f32") is not None for w in words)
    seeds_finite = all(finite_units(int(x), "f32") is not None for x in c.ravel())
    has_subnormal = any(subnormal(w) for w in words)
    result = {"case": label, "run": run}
    if not (operands_supported and seeds_finite):
        result.update(kind="unsupported", output_00=f"{int(d[0, 0]):08x}", output_01=f"{int(d[0, 1]):08x}")
        return result
    ua = [[finite_units(int(x), "f32") for x in row] for row in a]
    ub = [[finite_units(int(x), "f32") for x in row] for row in b]
    fa = [[0 if subnormal(int(x)) else u for x, u in zip(row, urow)] for row, urow in zip(a, ua)]
    fb = [[0 if subnormal(int(x)) else u for x, u in zip(row, urow)] for row, urow in zip(b, ub)]
    outputs = []
    headroom = True
    for m in range(ROWS):
        for n in range(COLS):
            initial = SEED_SCALE * finite_units(int(c[m, n]), "f32")
            products = [x * y for x, y in zip(ua[m], ub[n])]
            ideal, norm = initial + sum(products), abs(initial) + sum(map(abs, products))
            limit = budget(norm)
            if norm + limit > MAXIMUM_UNITS:
                headroom = False
            outputs.append((m, n, initial, ideal, norm, limit))
    if not headroom:
        result.update(kind="no-headroom", output_00=f"{int(d[0, 0]):08x}", output_01=f"{int(d[0, 1]):08x}")
        return result
    if has_subnormal:
        # Outside the guard: compare with the exact dot and with the dot of the flushed operands.
        counts = {"outputs": 0, "non_finite": 0, "within_exact": 0, "within_flushed": 0, "within_both": 0,
                  "within_neither": 0, "equal_flushed_rounding_of_exact_zero": 0}
        worst_exact, worst_flushed = Fraction(0), Fraction(0)
        for m, n, initial, ideal, norm, limit in outputs:
            counts["outputs"] += 1
            units = finite_units(int(d[m, n]), "f32")
            if units is None:
                counts["non_finite"] += 1
                continue
            flushed_products = [x * y for x, y in zip(fa[m], fb[n])]
            flushed = initial + sum(flushed_products)
            error_exact, error_flushed = abs(SEED_SCALE * units - ideal), abs(SEED_SCALE * units - flushed)
            in_exact, in_flushed = error_exact <= limit, error_flushed <= limit
            counts["within_exact"] += in_exact
            counts["within_flushed"] += in_flushed
            counts["within_both"] += in_exact and in_flushed
            counts["within_neither"] += not (in_exact or in_flushed)
            if limit:
                worst_exact = max(worst_exact, Fraction(error_exact, limit))
                worst_flushed = max(worst_flushed, Fraction(error_flushed, limit))
        result.update(kind="subnormal-operands", counts=counts, worst_error_to_envelope_exact=float(worst_exact),
                      worst_error_to_envelope_flushed=float(worst_flushed))
        return result
    worst_ratio, worst, histogram, violations, inexact = Fraction(0), None, {}, [], 0
    for m, n, initial, ideal, norm, limit in outputs:
        actual = int(d[m, n])
        units = finite_units(actual, "f32")
        if units is None:
            violations.append({"row": m, "column": n, "actual_bits": f"{actual:08x}", "reason": "non-finite"})
            continue
        error = abs(SEED_SCALE * units - ideal)
        needed = allowances_needed(norm, error, PARAMETERS)
        histogram[str(needed)] = histogram.get(str(needed), 0) + 1
        if error > limit:
            violations.append({"row": m, "column": n, "actual_bits": f"{actual:08x}", "error_units_2^-298": str(error),
                               "budget_units_2^-298": str(limit), "allowances_needed": needed})
            continue
        if exact and not (ideal % SEED_SCALE == 0 and units == ideal // SEED_SCALE):
            inexact += 1
        ratio = Fraction(error, limit) if limit else Fraction(0)
        if worst is None or ratio > worst_ratio:
            worst_ratio = ratio
            worst = {"case": label, "run": run, "row": m, "column": n, "actual_bits": f"{actual:08x}",
                     "error_units_2^-298": str(error), "budget_units_2^-298": str(limit), "allowances_needed": needed}
    result.update(kind="admitted", outputs=len(outputs), exact_case=exact, inexact=inexact, violations=violations[:16],
                  violation_count=len(violations), histogram=histogram, max_error_to_envelope=float(worst_ratio),
                  worst=worst, zero_bits=f"{int(d[0, 0]):08x}" if label in ("zero", "negative-zero") else None)
    return result


def run(args):
    lib, p32, identity, source, library, sass = load(args)
    name, uuid = ctypes.create_string_buffer(256), ctypes.create_string_buffer(16)
    major, minor = ctypes.c_int(), ctypes.c_int()
    assert lib.kdsl_wgmma_tf32_device(args.device, name, uuid, ctypes.byref(major), ctypes.byref(minor)) == 0
    # 1. Low operand bits (diagnostic): the same tile with and without nonzero low 13 bits.
    rng = random.Random(args.seed + 1)
    low_a = np.array([[(tf32_random(rng, 120, 134) | rng.randrange(1, 1 << 13)) for _ in range(8)] for _ in range(ROWS)], np.uint32)
    low_b = np.array([[(tf32_random(rng, 120, 134) | rng.randrange(1, 1 << 13)) for _ in range(8)] for _ in range(COLS)], np.uint32)
    seeds = np.zeros((2, ROWS, COLS), np.uint32)
    low = device_run(lib, p32, args, np.stack([low_a, low_a & 0xFFFFE000]), np.stack([low_b, low_b & 0xFFFFE000]), seeds, 1)
    low_bits_ignored = bool(np.array_equal(low[0], low[1]))
    # 2. All cases, seeded (scale-d true) and unseeded (scale-d false).
    every = cases(args.random_tiles, args.seed, ROWS, COLS, subnormal_products=args.subnormal_products)
    a = np.stack([x[1] for x in every]); b = np.stack([x[2].T for x in every]); c = np.stack([x[3] for x in every])
    seeded = device_run(lib, p32, args, a, b, c, 1)
    unseeded = device_run(lib, p32, args, a, b, np.full_like(c, 0x7FC00000), 0)
    zero_seeded = [i for i, x in enumerate(every) if not x[3].any()]
    STATE.update(labels=[x[0] for x in every], exact=[x[4] for x in every], a=a, b=b, c=c, seeded=seeded, unseeded=unseeded)
    jobs = [(i, r) for r in ("seeded", "unseeded") for i in range(len(every))]
    with multiprocessing.get_context("fork").Pool(args.jobs) as pool:
        results = pool.map(check_tile, jobs, chunksize=4)
    admitted = [r for r in results if r["kind"] == "admitted"]
    violations = sum(r["violation_count"] for r in admitted)
    inexact = sum(r["inexact"] for r in admitted)
    histogram = {}
    for r in admitted:
        for k, v in r["histogram"].items():
            histogram[k] = histogram.get(k, 0) + v
    worst = max(admitted, key=lambda r: r["max_error_to_envelope"])
    per_run = {}
    for run_name in ("seeded", "unseeded"):
        rows = [r for r in admitted if r["run"] == run_name]
        per_run[run_name] = {"admitted_tiles": len(rows), "checked_outputs": sum(r["outputs"] for r in rows),
                             "violations": sum(r["violation_count"] for r in rows),
                             "worst_error_to_envelope": max(r["max_error_to_envelope"] for r in rows),
                             "exact_outputs": sum(r["outputs"] for r in rows if r["exact_case"])}
    subnormal_rows = [r for r in results if r["kind"] == "subnormal-operands"]
    subnormal_totals = {}
    for r in subnormal_rows:
        for k, v in r["counts"].items():
            subnormal_totals[k] = subnormal_totals.get(k, 0) + v
    sources = [source, Path(__file__), Path(__file__).with_name("check_a100_mma_tf32_envelope.py"),
               ROOT / "runtime/numerics/mma_tf32_contract.py", ROOT / "runtime/numerics/dot_contract.py",
               ROOT / "src/spec/target/Tf32Numerics.v", ROOT / "src/spec/target/WgmmaTf32Numerics.v"]
    report = {
        "schema": "kcert.h100-wgmma-tf32-probe/v1", "envelope": WGMMA_TF32_DOCUMENTED_NAME,
        "instruction_family": WGMMA_TF32_INSTRUCTION, "instruction": INSTRUCTION,
        "parameters": {"inner_dimension": PARAMETERS.inner_dimension, "denominator": PARAMETERS.denominator,
                       "flush_noise_units_2^-298": PARAMETERS.flush_noise, "rounding_allowances": PARAMETERS.rounding_allowances},
        "layout": "SS form; A 64x32 and B 128x32 words of one 1024-aligned 24576-byte buffer in Layout_K_SW128_Atom "
                  "(analyses/wgmma/WgmmaGemmPlan.v); case slot st uses descriptors start (base+32*st)>>4, LBO 1, SBO 64, "
                  "swizzle 128B, base offset 0; four cases per block",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "instruction diagnostics; universal target conformance remains the explicit premise "
                 "h100_wgmma_tf32_documented_conformance",
        "compiler_pass": None,
        "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        "library_sha256": hashlib.sha256(library.read_bytes()).hexdigest(), "sass_sha256": hashlib.sha256(sass.encode()).hexdigest(),
        "compile_command": identity["compile_command"], "nvcc": identity["nvcc"],
        "gpu": {"name": name.value.decode(), "uuid": uuid.raw.hex(), "major": major.value, "minor": minor.value},
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES"),
        "driver": subprocess.check_output(["nvidia-smi", "--query-gpu=driver_version", "--format=csv,noheader"], text=True).splitlines()[0],
        "seed": args.seed, "random_tiles": args.random_tiles, "subnormal_product_tiles": args.subnormal_products,
        "operand_low_bits_ignored": low_bits_ignored,
        "admitted_tiles": len(admitted), "checked_outputs": sum(r["outputs"] for r in admitted),
        "exact_outputs": sum(r["outputs"] for r in admitted if r["exact_case"]), "inexact_exact_case_outputs": inexact,
        "violations": violations, "worst_error_to_envelope": worst["max_error_to_envelope"], "worst_output": worst["worst"],
        "allowances_needed_histogram": histogram, "runs": per_run,
        "unseeded_equals_zero_seeded_tiles": sum(bool(np.array_equal(seeded[i], unseeded[i])) for i in zero_seeded),
        "zero_seeded_tiles": len(zero_seeded),
        "signed_zero_outputs": {r["case"] + "/" + r["run"]: r["zero_bits"] for r in admitted if r["zero_bits"]},
        "subnormal_operand_tiles": len(subnormal_rows), "subnormal_operand_outputs": subnormal_totals,
        "subnormal_operand_worst_error_to_envelope": {
            "exact_dot": max((r["worst_error_to_envelope_exact"] for r in subnormal_rows), default=None),
            "flushed_operands_dot": max((r["worst_error_to_envelope_flushed"] for r in subnormal_rows), default=None)},
        "subnormal_operand_cases": subnormal_rows,
        "rejected_diagnostics": [r for r in results if r["kind"] in ("unsupported", "no-headroom")],
        "violation_tiles": [r for r in admitted if r["violation_count"]][:64],
        "cases": [{k: r[k] for k in ("case", "run", "outputs", "exact_case", "max_error_to_envelope")} for r in admitted]}
    (args.output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("admitted_tiles", "checked_outputs", "exact_outputs", "inexact_exact_case_outputs",
                                              "violations", "worst_error_to_envelope", "allowances_needed_histogram",
                                              "operand_low_bits_ignored", "subnormal_operand_outputs",
                                              "subnormal_operand_worst_error_to_envelope")}))
    assert not violations, f"{violations} outputs outside the envelope"
    assert not inexact, f"{inexact} outputs of exactly representable tiles are not exact"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, default=ROOT / "outputs/wgmma-tf32-envelope")
    p.add_argument("--nvcc", default="/usr/local/cuda-12.3/bin/nvcc")
    p.add_argument("--device", type=int, default=0)
    p.add_argument("--random-tiles", type=int, default=2048)
    p.add_argument("--subnormal-products", type=int, default=64)
    p.add_argument("--seed", type=int, default=20261025)
    p.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) - 2))
    p.add_argument("--lock", default=None, help="flock file held around each device phase")
    p.add_argument("--build-only", action="store_true", help="compile the probe into --output and stop")
    p.add_argument("--prebuilt", type=Path, default=None, help="directory of a --build-only build to run instead of compiling")
    args = p.parse_args()
    if not 0 <= args.random_tiles <= 20000 or not 0 <= args.subnormal_products <= 4096:
        p.error("random-tiles must be in [0, 20000] and subnormal-products in [0, 4096]")
    if args.build_only:
        build(args)
    else:
        run(args)
