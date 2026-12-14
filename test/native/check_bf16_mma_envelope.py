#!/usr/bin/env python3
"""Probe BF16 MMA and compare every guarded output in units of 2**-266."""

import argparse
import ctypes
import hashlib
import json
from pathlib import Path
import random
import subprocess
from typing import NamedTuple
import uuid

INNER = 16
COLUMNS = 8
SEED_SCALE = 1 << 117
MAXIMUM = ((1 << 24) - 1) << (104 + 266)
DENOMINATOR = 1 << 23
FLUSH_NOISE = 1 << 140
ROUNDING_ALLOWANCES = 18
SOURCE = Path(__file__).with_name("bf16_mma_envelope.cu")


class Tile(NamedTuple):
    family: str
    lhs: list[int]
    rhs: list[int]
    seed_accumulators: list[int]


def finite_units(raw, fraction):
    exponent = (raw >> fraction) & 255
    mantissa = raw & ((1 << fraction) - 1)
    if exponent == 255:
        return None
    magnitude = mantissa if not exponent else ((1 << fraction) + mantissa) << (exponent - 1)
    return -magnitude if raw >> (fraction + 8) else magnitude


def limit(norm):
    charge = 0
    for _ in range(ROUNDING_ALLOWANCES):
        charge += (norm + charge + DENOMINATOR - 1) // DENOMINATOR + FLUSH_NOISE
    return charge if norm + charge <= MAXIMUM else None


def samples(rows, repeats, seed):
    rng = random.Random(seed)
    # Sweep operand exponents whose products range from buried subnormals to
    # near the FP32 overflow threshold. Independently vary signs and fractions.
    pairs = [(0, 254), (254, 0), (0, 127), (1, 112), (1, 127), (1, 1),
             (255, 127), (254, 254), (127, 127), (200, 168), (17, 237)]
    pairs += [(left, total - left) for total in (105, 118, 127, 188, 254, 312, 372)
              for left in range(max(0, total - 254), min(255, total + 1), 13)]

    def words(count, exponent, fraction):
        return [(rng.randrange(2) << (8 + fraction)) | (exponent << fraction) | rng.randrange(1 << fraction)
                for _ in range(count)]

    for offset in range(repeats):
        for left, right in pairs:
            a = words(rows * INNER, left, 7)
            b = words(COLUMNS * INNER, right, 7)
            c = [0] * (rows * COLUMNS) if offset % 2 == 0 else words(
                rows * COLUMNS, rng.choice((0, 1, 64, 127, 230, 251)), 23)
            family = {(0, 254): "subnormal_left", (254, 0): "subnormal_right"}.get(
                (left, right), "uniform_exponents")
            yield Tile(family, a, b, c)

    for offset in range(repeats):
        # A single dot sees exponents across the BF16 range. The complementary
        # exponents in B leave room to vary the product exponents as well.
        for total in (126, 254, 370):
            exponents = [rng.randint(max(1, total - 230), min(254, total - 24)) for _ in range(INNER)]
            a = [words(1, exponent, 7)[0] for _ in range(rows) for exponent in exponents]
            b = [words(1, total - exponent + (k * 7) % 41 - 20, 7)[0]
                 for _ in range(COLUMNS) for k, exponent in enumerate(exponents)]
            c = words(rows * COLUMNS, rng.choice((0, 127, 230)), 23)
            yield Tile("mixed_exponents", a, b, c)

        # Seven pairs of equal and opposite products cancel exactly. Two
        # positive products are 20–30 bits smaller than their large partners.
        # Permuting K changes where those residuals meet the large products.
        for gap in (20, 24, 28, 30):
            order = list(range(INNER))
            if offset:
                rng.shuffle(order)

            def cancellation_operand(count, left):
                lanes = []
                shift = gap // 2 if left else gap - gap // 2
                for _ in range(count):
                    large = [words(1, rng.randint(114, 129), 7)[0] & 0x7fff for _ in range(7)]
                    small = [word - (shift << 7) for word in large[:2]]
                    opposites = [word ^ 0x8000 if left else word for word in large]
                    dot = [*large, small[0], *opposites, small[1]]
                    lanes.extend(dot[k] for k in order)
                return lanes

            yield Tile("catastrophic_cancellation", cancellation_operand(rows, True),
                       cancellation_operand(COLUMNS, False), [0] * (rows * COLUMNS))


def flat_words(ctype, tiles, operand):
    words = [word for tile in tiles for word in getattr(tile, operand)]
    return (ctype * len(words))(*words)


def check(library, architecture, device, repeats, seed):
    rows = 16 if architecture == "sm_80" else 64
    lib = ctypes.CDLL(str(library))
    device_name, device_uuid = ctypes.create_string_buffer(256), ctypes.create_string_buffer(16)
    rc = lib.kcert_bf16_mma_device(device, device_name, device_uuid)
    if rc:
        raise RuntimeError(f"device query failed with CUDA error {rc}")
    tiles = list(samples(rows, repeats, seed))
    a = flat_words(ctypes.c_uint16, tiles, "lhs")
    b = flat_words(ctypes.c_uint16, tiles, "rhs")
    c = flat_words(ctypes.c_uint32, tiles, "seed_accumulators")
    output = (ctypes.c_uint32 * len(c))()
    rc = lib.kcert_bf16_mma_probe(a, b, c, output, len(tiles))
    if rc:
        raise RuntimeError(f"probe failed with CUDA error {rc}")

    checked = excluded = failures = 0
    first_failure = None
    coverage = {}
    for tile, (family, lhs, rhs, accumulators) in enumerate(tiles):
        group = coverage.setdefault(family, {"tiles": 0, "guarded_results": 0, "excluded_results": 0, "failures": 0})
        group["tiles"] += 1
        lhs = [finite_units(word, 7) for word in lhs]
        rhs = [finite_units(word, 7) for word in rhs]
        for row in range(rows):
            for col in range(COLUMNS):
                slot = row * COLUMNS + col
                units = finite_units(accumulators[slot], 23)
                x = lhs[row * INNER:(row + 1) * INNER]
                y = rhs[col * INNER:(col + 1) * INNER]
                if units is None or None in x or None in y:
                    excluded += 1
                    group["excluded_results"] += 1
                    continue
                products = [v * w for v, w in zip(x, y)]
                initial = units * SEED_SCALE
                allowance = limit(abs(initial) + sum(map(abs, products)))
                if allowance is None:
                    excluded += 1
                    group["excluded_results"] += 1
                    continue
                checked += 1
                group["guarded_results"] += 1
                raw = output[tile * rows * COLUMNS + slot]
                actual = finite_units(raw, 23)
                expected = initial + sum(products)
                if actual is None or abs(actual * SEED_SCALE - expected) > allowance:
                    failures += 1
                    group["failures"] += 1
                    if first_failure is None:
                        first_failure = {"family": family, "tile": tile, "row": row, "column": col, "raw": hex(raw),
                                         "ideal_units": str(expected), "allowed_units": str(allowance)}
    report = {
        "architecture": architecture,
        "device": device_name.value.decode(),
        "device_uuid": str(uuid.UUID(bytes=device_uuid.raw)),
        "seed": seed,
        "tiles": len(tiles),
        "guarded_results": checked,
        "excluded_results": excluded,
        "failures": failures,
        "first_failure": first_failure,
        "coverage": coverage,
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "library_sha256": hashlib.sha256(library.read_bytes()).hexdigest(),
    }
    covered = all(group["guarded_results"] for group in coverage.values())
    return report, bool(checked and excluded and covered and not failures)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arch", choices=("sm_80", "sm_90a"), required=True)
    parser.add_argument("--device", type=int, default=0)
    parser.add_argument("--nvcc", default="nvcc")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--repeats", type=int, default=4, choices=range(1, 65))
    parser.add_argument("--seed", type=int, default=1548)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    shared = (args.output / f"bf16_mma_{args.arch}.so").resolve()
    command = [args.nvcc, f"-arch={args.arch}", "-Xcompiler=-fPIC", "-shared", "-O3"]
    if args.arch == "sm_90a":
        command += ["-DKCERT_BF16_WGMMA"]
    subprocess.run([*command, str(SOURCE), "-o", str(shared)], check=True)
    report, passed = check(shared, args.arch, args.device, args.repeats, args.seed)
    report_text = json.dumps(report, indent=2) + "\n"
    (args.output / f"{args.arch}.json").write_text(report_text)
    print(report_text, end="")
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())

