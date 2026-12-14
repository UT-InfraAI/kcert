"""Probe the proposed target premise with one MMA instruction per tile.

Every admitted tile uses a full uniform warp. This diagnostic does not build a
compiler candidate, certify a pass, or prove universal hardware conformance.
Run on an A100 with CUDA 12.3; outputs are numerical evidence only.
"""
import argparse
import ctypes
import hashlib
import json
import os
import random
import subprocess
import sys
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import numpy as np
from runtime.numerics.mma_contract import (
    A100_HALF_MMA_NAME, decode_dot, error_budget, guard, output_in_envelope,
)
from runtime.numerics.dot_contract import finite_units
from bench.quant.awq_gemv.reference import round_bits


def constant(value, rows, columns):
    return np.full((rows, columns), value, dtype=np.uint16)


def cases(random_tiles, seed):
    zero_c = constant(0, 16, 8)
    result = [
        ("zero", constant(0, 16, 16), constant(0, 16, 8), zero_c, True),
        ("negative-zero", constant(0x8000, 16, 16), constant(0, 16, 8), constant(0x8000, 16, 8), True),
        ("ones", constant(0x3c00, 16, 16), constant(0x3c00, 16, 8), zero_c, True),
        ("seeded-ones", constant(0x3c00, 16, 16), constant(0x3c00, 16, 8), constant(0xbc00, 16, 8), True),
        ("normal-input-subnormal-products", constant(0x400, 16, 16), constant(0x400, 16, 8), zero_c, False),
        ("min-normal-sum", constant(0x400, 16, 16), constant(0x3c00, 16, 8), zero_c, True),
        ("large-headroom", constant(0x53c0, 16, 16), constant(0x53c0, 16, 8), zero_c, True),
    ]
    cancel_a = np.tile(np.array([0x3c00, 0xbc00]*8, dtype=np.uint16), (16, 1))
    result.append(("cancellation", cancel_a, constant(0x3c00, 16, 8), zero_c, True))
    # Find neighboring FP16 operand values on opposite sides of the headroom guard.
    low, high = 0x3c00, 0x5400
    while low < high:
        middle = (low + high + 1)//2
        if guard([middle]*16, [middle]*16):
            low = middle
        else:
            high = middle - 1
    result.append(("guard-boundary-inside", constant(low, 16, 16), constant(low, 16, 8), zero_c, False))
    result.append(("guard-boundary-negative", constant(low | 0x8000, 16, 16), constant(low, 16, 8), zero_c, False))
    result.append(("guard-boundary-outside", constant(low + 1, 16, 16), constant(low + 1, 16, 8), zero_c, False))
    # Isolate each k-coordinate. Values distinguish every output row/column.
    for k in range(16):
        a, b = constant(0, 16, 16), constant(0, 16, 8)
        for row in range(16):
            a[row, k] = round_bits(Fraction(row+1, 4), "f16")
        for col in range(8):
            b[k, col] = round_bits(Fraction(col+1, 8), "f16")
        result.append((f"fragment-basis-{k}", a, b, zero_c, True))
    rng = random.Random(seed)
    def normal():
        return (rng.randrange(2) << 15) | (rng.randrange(1, 21) << 10) | rng.randrange(1024)
    for index in range(random_tiles):
        a = np.array([normal() for _ in range(256)], dtype=np.uint16).reshape(16, 16)
        b = np.array([normal() for _ in range(128)], dtype=np.uint16).reshape(16, 8)
        c = np.array([normal() for _ in range(128)], dtype=np.uint16).reshape(16, 8)
        result.append((f"normal-random-{index}", a, b, c, False))
    # These tiles require exact fallback. No MMA instruction is issued for them.
    for label, bits in (("subnormal", 1), ("infinity", 0x7c00), ("nan", 0x7e00)):
        result.append((label, constant(bits, 16, 16), constant(0x3c00, 16, 8), zero_c, False))
        result.append((f"seed-{label}", constant(0, 16, 16), constant(0, 16, 8), constant(bits, 16, 8), False))
    result.append(("overflow", constant(0x5400, 16, 16), constant(0x5400, 16, 8), zero_c, False))
    cancel_a = np.tile(np.array([0x5400, 0xd400]*8, dtype=np.uint16), (16, 1))
    result.append(("overflow-with-zero-final-sum", cancel_a, constant(0x5400, 16, 8), zero_c, False))
    result.append(("largest-finite-seed", constant(0, 16, 16), constant(0, 16, 8), constant(0x7bff, 16, 8), False))
    return result


def run(args):
    args.output.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_suffix("").with_name("a100_mma_envelope.cu")
    library = args.output / "a100_mma_envelope.so"
    command = [args.nvcc, "-std=c++17", "-O2", "-arch=sm_80", "-shared",
               "-Xcompiler", "-fPIC", str(source), "-o", str(library)]
    subprocess.run(command, check=True)
    lib = ctypes.CDLL(str(library.resolve()))
    pointer = ctypes.POINTER(ctypes.c_uint16)
    lib.kdsl_mma_probe.argtypes = [pointer]*4 + [ctypes.c_int]*2
    lib.kdsl_mma_probe.restype = ctypes.c_int
    lib.kdsl_mma_device.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p,
                                    ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)]
    name, uuid = ctypes.create_string_buffer(256), ctypes.create_string_buffer(16)
    major, minor = ctypes.c_int(), ctypes.c_int()
    status = lib.kdsl_mma_device(args.device, name, uuid, ctypes.byref(major), ctypes.byref(minor))
    if status:
        raise RuntimeError(f"CUDA device query failed: {status}")
    supported, rejected = [], []
    for case in cases(args.random_tiles, args.seed):
        label, a, b, c, exact_expected = case
        passed = all(guard([int(x) for x in a[row]], [int(x) for x in b[:, col]], int(c[row, col]))
                     for row in range(16) for col in range(8))
        (supported if passed else rejected).append(case if passed else label)
    a = np.stack([case[1] for case in supported])
    b = np.stack([case[2] for case in supported])
    c = np.stack([case[3] for case in supported])
    d = np.empty_like(c)
    status = lib.kdsl_mma_probe(*(x.ctypes.data_as(pointer) for x in (a, b, c, d)), len(supported), args.device)
    if status:
        raise RuntimeError(f"CUDA instruction probe failed: {status}")
    summaries, worst, total, exact_values = [], None, 0, 0
    for index, (label, _, _, _, exact_expected) in enumerate(supported):
        max_error, max_ratio = 0, Fraction(0)
        for row in range(16):
            for col in range(8):
                left, right = [int(x) for x in a[index, row]], [int(x) for x in b[index, :, col]]
                initial, actual = int(c[index, row, col]), int(d[index, row, col])
                ideal, norm = decode_dot(left, right, initial)
                budget = error_budget(norm)
                if not output_in_envelope(left, right, initial, actual):
                    raise AssertionError((label, row, col, hex(actual), ideal, budget))
                error = abs((finite_units(actual) << 24) - ideal)
                ratio = Fraction(error, budget)
                if exact_expected:
                    expected = round_bits(Fraction(ideal, 1 << 48), "f16")
                    if finite_units(expected) != finite_units(actual):
                        raise AssertionError(("fragment mismatch", label, row, col, hex(expected), hex(actual)))
                    exact_values += 1
                if worst is None or ratio > worst[0]:
                    worst = (ratio, {"case": label, "row": row, "column": col,
                                    "actual_bits": f"{actual:04x}", "error_product_units": str(error),
                                    "budget_product_units": str(budget), "norm_product_units": str(norm)})
                max_error, max_ratio = max(max_error, error), max(max_ratio, ratio)
                total += 1
        summaries.append({"case": label, "outputs": 128, "max_absolute_error": max_error/(1 << 48),
                          "max_error_to_envelope": float(max_ratio), "exact_layout_case": exact_expected})
    result = {"schema": "kcert.a100-mma-envelope-probe/v1", "envelope": A100_HALF_MMA_NAME,
              "created_utc": datetime.now(timezone.utc).isoformat(),
              "scope": "instruction diagnostics; explicit hardware conformance premise remains unproved",
              "compiler_pass": None, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
              "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "model_sha256": hashlib.sha256((ROOT / "runtime/numerics/mma_contract.py").read_bytes()).hexdigest(),
              "formal_model_sha256": hashlib.sha256((ROOT / "src/spec/target/MmaNumerics.v").read_bytes()).hexdigest(),
              "a100_parameters_sha256": hashlib.sha256((ROOT / "src/spec/profiles/a100_v0/MmaNumerics.v").read_bytes()).hexdigest(),
              "library_sha256": hashlib.sha256(library.read_bytes()).hexdigest(), "compile_command": command,
              "gpu": {"name": name.value.decode(), "uuid": uuid.raw.hex(), "major": major.value, "minor": minor.value},
              "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES"),
              "nvcc": subprocess.check_output([args.nvcc, "--version"], text=True),
              "driver": subprocess.check_output(["nvidia-smi", "--query-gpu=driver_version", "--format=csv,noheader"], text=True).splitlines()[0],
              "seed": args.seed, "random_tiles": args.random_tiles, "admitted_tiles": len(supported),
              "checked_outputs": total, "exact_layout_outputs": exact_values, "violations": 0,
              "guard_rejected_tiles": rejected, "worst_error_to_envelope": float(worst[0]),
              "worst_output": worst[1], "cases": summaries}
    report = args.output / "report.json"
    report.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"report": str(report), "outputs": total, "admitted_tiles": len(supported),
                      "rejected_tiles": len(rejected), "worst_error_to_envelope": float(worst[0]), "violations": 0}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "outputs/mma-envelope")
    parser.add_argument("--nvcc", default="/usr/local/cuda-12.3/bin/nvcc")
    parser.add_argument("--device", type=int, default=0)
    parser.add_argument("--random-tiles", type=int, default=512)
    parser.add_argument("--seed", type=int, default=20261012)
    args = parser.parse_args()
    if not 0 <= args.random_tiles <= 100000:
        parser.error("random-tiles must be between 0 and 100000")
    run(args)
