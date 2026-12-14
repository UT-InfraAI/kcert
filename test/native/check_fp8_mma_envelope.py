#!/usr/bin/env python3
"""Probe FP8 wgmma (m64n8k32, FP32 accumulator) on GH200 and check every guarded
output in units of 2**-149 (#1549).

``--measure`` reports what the hardware keeps: the worst observed error relative
to the dot's absolute norm, the smallest addend that survives next to a unit
product (the precision ladder), and the rounding direction of dropped bits.
Without it, the run checks the envelope constants exactly as
spec/target/MmaEnvelope.v does and fails on any violation.
"""

import argparse
import ctypes
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import random
import subprocess
from typing import NamedTuple
import uuid

ROWS, COLUMNS, INNER = 64, 8, 32
FP32_UNIT = 149
MAXIMUM = ((1 << 24) - 1) << (104 + FP32_UNIT)
SOURCE = Path(__file__).with_name("fp8_mma_envelope.cu")

# name: (fraction bits, exponent bits, unit exponent, finite-with-one-NaN)
FORMATS = {"e4m3": (3, 4, 9, True), "e5m2": (2, 5, 16, False)}
KINDS = {"e4m3": (0, "e4m3", "e4m3"), "e5m2": (1, "e5m2", "e5m2"),
         "e4m3xe5m2": (2, "e4m3", "e5m2"), "e5m2xe4m3": (3, "e5m2", "e4m3")}

# Envelope constants under test: spec/target/MmaFp8Numerics.v must agree. They come from
# the GH200 --measure/--dump runs, not documentation: terms below 2^-13 of the largest
# term's binade are truncated, so the worst truncation-pileup error is 3.300e-3 of the
# norm; 34 allowances of 2^-13 (~4.15e-3) cover it, and 2^-14 fails on GH200.
DENOMINATOR = 1 << 13
ROUNDING_ALLOWANCES = 34
FLUSH_NOISE = 1 << 23


class Tile(NamedTuple):
    family: str
    lhs: list[int]
    rhs: list[int]
    seed_accumulators: list[int]


def fp8_units(raw, fmt):
    fraction_bits, exponent_bits, _, one_nan = FORMATS[fmt]
    exponent = (raw >> fraction_bits) & ((1 << exponent_bits) - 1)
    mantissa = raw & ((1 << fraction_bits) - 1)
    if exponent == (1 << exponent_bits) - 1 and (not one_nan or mantissa == (1 << fraction_bits) - 1):
        return None
    magnitude = mantissa if not exponent else ((1 << fraction_bits) + mantissa) << (exponent - 1)
    return -magnitude if raw & 0x80 else magnitude


def fp32_units(raw):
    exponent = (raw >> 23) & 255
    mantissa = raw & ((1 << 23) - 1)
    if exponent == 255:
        return None
    magnitude = mantissa if not exponent else ((1 << 23) + mantissa) << (exponent - 1)
    return -magnitude if raw >> 31 else magnitude


def fp32_from_units(units):
    """FP32 bits of a positive value given exactly in units of 2**-149 (normal range)."""
    exponent = units.bit_length() - 24
    assert exponent >= 0 and units == (units >> exponent) << exponent
    return ((exponent + 1) << 23) | ((units >> exponent) - (1 << 23))


def limit(norm, denominator, allowances, noise):
    charge = 0
    for _ in range(allowances):
        charge += (norm + charge + denominator - 1) // denominator + noise
    return charge if norm + charge <= MAXIMUM else None


def fp8_word(rng, fmt, exponent, sign=None, mantissa=None):
    fraction_bits, exponent_bits, _, one_nan = FORMATS[fmt]
    top = (1 << exponent_bits) - 1
    exponent = max(0, min(exponent, top if one_nan else top - 1))
    if mantissa is None:
        mantissa = rng.randrange(1 << fraction_bits)
    if one_nan and exponent == top:
        mantissa = min(mantissa, (1 << fraction_bits) - 2)
    sign = rng.randrange(2) if sign is None else sign
    return (sign << 7) | (exponent << fraction_bits) | mantissa


def fp32_word(rng, exponent):
    return (rng.randrange(2) << 31) | (exponent << 23) | rng.randrange(1 << 23)


def one_word(fmt, sign=0):
    fraction_bits, _, unit, _ = FORMATS[fmt]
    bias = unit - fraction_bits + 1  # the subnormal unit is 2**(1 - bias - fraction_bits)
    return (sign << 7) | (bias << fraction_bits)


def samples(left, right, repeats, seed):
    rng = random.Random(seed)
    lbits, rbits = FORMATS[left][1], FORMATS[right][1]
    ltop, rtop = (1 << lbits) - 1, (1 << rbits) - 1

    def operand(fmt, count, exponent):
        return [fp8_word(rng, fmt, exponent) for _ in range(count)]

    def seeds(zero):
        if zero:
            return [0] * (ROWS * COLUMNS)
        return [fp32_word(rng, rng.choice((0, 1, 64, 100, 127, 140, 200))) for _ in range(ROWS * COLUMNS)]

    for offset in range(repeats):
        # Uniform operand exponents, from subnormals to the largest finite binade.
        for el in range(0, ltop + 1, max(1, ltop // 7)):
            for er in range(0, rtop + 1, max(1, rtop // 7)):
                family = "subnormal" if el == 0 or er == 0 else "uniform"
                yield Tile(family, operand(left, ROWS * INNER, el), operand(right, COLUMNS * INNER, er),
                           seeds(offset % 2 == 0))
        # Exponents vary inside one dot.
        for _ in range(4):
            lexp = [rng.randint(0, ltop) for _ in range(INNER)]
            rexp = [rng.randint(0, rtop) for _ in range(INNER)]
            a = [fp8_word(rng, left, lexp[k]) for _ in range(ROWS) for k in range(INNER)]
            b = [fp8_word(rng, right, rexp[k]) for _ in range(COLUMNS) for k in range(INNER)]
            yield Tile("mixed_exponents", a, b, seeds(offset % 2 == 1))
        # Equal and opposite large products cancel; two small products remain.
        for gap in range(1, min(ltop, rtop) + 1, 2):
            order = list(range(INNER))
            if offset:
                rng.shuffle(order)

            def cancellation(fmt, count, top, is_left):
                lanes = []
                for _ in range(count):
                    large = [fp8_word(rng, fmt, rng.randint(top // 2, top - 1), sign=0) for _ in range(15)]
                    small = [fp8_word(rng, fmt, max(0, (top // 2) - gap), sign=0)]
                    if is_left:
                        dot = large + small + [w ^ 0x80 for w in large] + small
                    else:
                        dot = large + small + large + small
                    lanes.extend(dot[k] for k in order)
                return lanes
            yield Tile("catastrophic_cancellation", cancellation(left, ROWS, ltop, True),
                       cancellation(right, COLUMNS, rtop, False), [0] * (ROWS * COLUMNS))
    # Precision ladder: one unit product plus one small product (or a small
    # FP32 seed). Each row is a different small exponent, each column a sign
    # pattern, so the outputs show which addends survive and how they round.
    one_l, one_r = one_word(left), one_word(right)
    for small_left in range(0, ltop):
        a, b = [], []
        for row in range(ROWS):
            lanes = [0] * INNER
            lanes[0] = one_l
            lanes[1 + row % (INNER - 1)] = fp8_word(rng, left, small_left, sign=0, mantissa=row % (1 << FORMATS[left][0]))
            a.extend(lanes)
        for col in range(COLUMNS):
            lanes = [0] * INNER
            lanes[0] = one_r ^ (0x80 if col & 1 else 0)
            for k in range(1, INNER):
                lanes[k] = fp8_word(rng, right, (col // 2) * 2, sign=(col >> 2) & 1, mantissa=0)
            b.extend(lanes)
        yield Tile("precision_ladder", a, b, [0] * (ROWS * COLUMNS))
    # Truncation pileup: one large product and 31 same-sign products about 2^-s smaller
    # (s = 1 + row % 24, clamped at the subnormal floor), so per-term losses below the
    # alignment window add up. Odd columns negate the small terms; the seeded tile adds an
    # FP32 accumulator twice the large product.
    fraction_l = FORMATS[left][0]
    large = ltop - 1
    for seeded in (False, True):
        a = []
        for row in range(ROWS):
            shift = 1 + row % 24
            a.append(fp8_word(rng, left, large, sign=0, mantissa=0))
            a.extend(fp8_word(rng, left, max(0, large - shift), sign=0, mantissa=(1 << fraction_l) - 1)
                     for _ in range(INNER - 1))
        b = []
        for col in range(COLUMNS):
            b.append(one_r)
            b.extend([one_r ^ (0x80 if col & 1 else 0)] * (INNER - 1))
        big = fp8_units(a[0], left) * fp8_units(one_r, right) << (FP32_UNIT - FORMATS[left][2] - FORMATS[right][2])
        seed = fp32_from_units(2 * big) if seeded else 0
        yield Tile("truncation_pileup", a, b, [seed] * (ROWS * COLUMNS))


def flat(ctype, tiles, operand):
    words = [word for tile in tiles for word in getattr(tile, operand)]
    return (ctype * len(words))(*words)


def run(library, kind, device, repeats, seed):
    index, left, right = KINDS[kind]
    lib = ctypes.CDLL(str(library))
    name, raw_uuid = ctypes.create_string_buffer(256), ctypes.create_string_buffer(16)
    rc = lib.kcert_fp8_mma_device(device, name, raw_uuid)
    if rc:
        raise RuntimeError(f"device query failed with CUDA error {rc}")
    tiles = list(samples(left, right, repeats, seed))
    out = (ctypes.c_uint32 * (len(tiles) * ROWS * COLUMNS))()
    rc = lib.kcert_fp8_mma_probe(index, flat(ctypes.c_uint8, tiles, "lhs"), flat(ctypes.c_uint8, tiles, "rhs"),
                                 flat(ctypes.c_uint32, tiles, "seed_accumulators"), out, len(tiles))
    if rc:
        raise RuntimeError(f"probe failed with CUDA error {rc}")
    scale = 1 << (FP32_UNIT - FORMATS[left][2] - FORMATS[right][2])
    results = []
    for t, tile in enumerate(tiles):
        lhs = [fp8_units(w, left) for w in tile.lhs]
        rhs = [fp8_units(w, right) for w in tile.rhs]
        for row in range(ROWS):
            for col in range(COLUMNS):
                slot = row * COLUMNS + col
                initial = fp32_units(tile.seed_accumulators[slot])
                x, y = lhs[row * INNER:(row + 1) * INNER], rhs[col * INNER:(col + 1) * INNER]
                raw = out[t * ROWS * COLUMNS + slot]
                if initial is None or None in x or None in y:
                    results.append((tile.family, None, None, raw, None, row, col))
                    continue
                products = [scale * v * w for v, w in zip(x, y)]
                results.append((tile.family, initial + sum(products), abs(initial) + sum(map(abs, products)), raw,
                                max([abs(initial)] + [abs(p) for p in products]), row, col))
    return name.value.decode(), str(uuid.UUID(bytes=raw_uuid.raw)), len(tiles), results


def measure(results):
    worst = {}
    for family, ideal, norm, raw, *_ in results:
        actual = None if ideal is None else fp32_units(raw)
        if ideal is None or actual is None or not norm:
            continue
        ratio = Fraction(abs(actual - ideal), norm)
        group = worst.setdefault(family, {"results": 0, "inexact": 0, "max_error_over_norm": Fraction(0),
                                          "toward_zero": 0, "away_from_zero": 0})
        group["results"] += 1
        if actual != ideal:
            group["inexact"] += 1
            group["toward_zero" if abs(actual) < abs(ideal) else "away_from_zero"] += 1
        group["max_error_over_norm"] = max(group["max_error_over_norm"], ratio)
    for group in worst.values():
        ratio = group.pop("max_error_over_norm")
        group["max_error_over_norm"] = f"{float(ratio):.6e}"
        group["max_error_over_norm_log2"] = (ratio.numerator.bit_length() - ratio.denominator.bit_length()
                                             if ratio else None)
    return worst


def check(results, denominator, allowances, noise):
    checked = excluded = failures = 0
    first = None
    coverage = {}
    for index, (family, ideal, norm, raw, *_) in enumerate(results):
        group = coverage.setdefault(family, {"guarded_results": 0, "excluded_results": 0, "failures": 0})
        allowance = None if ideal is None else limit(norm, denominator, allowances, noise)
        if allowance is None:
            excluded += 1
            group["excluded_results"] += 1
            continue
        checked += 1
        group["guarded_results"] += 1
        actual = fp32_units(raw)
        if actual is None or abs(actual - ideal) > allowance:
            failures += 1
            group["failures"] += 1
            if first is None:
                first = {"family": family, "result": index, "raw": hex(raw), "ideal_units": str(ideal),
                         "allowed_units": str(allowance)}
    return {"guarded_results": checked, "excluded_results": excluded, "failures": failures,
            "first_failure": first, "coverage": coverage}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kind", choices=sorted(KINDS), required=True)
    parser.add_argument("--device", type=int, default=0)
    parser.add_argument("--nvcc", default="nvcc")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--repeats", type=int, default=4, choices=range(1, 65))
    parser.add_argument("--seed", type=int, default=1549)
    parser.add_argument("--measure", action="store_true")
    parser.add_argument("--dump", action="store_true", help="also write every guarded result (gzip JSON lines)")
    parser.add_argument("--denominator-log2", type=int, default=DENOMINATOR.bit_length() - 1)
    parser.add_argument("--allowances", type=int, default=ROUNDING_ALLOWANCES)
    parser.add_argument("--flush-noise-log2", type=int, default=FLUSH_NOISE.bit_length() - 1)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    shared = (args.output / "fp8_mma_sm_90a.so").resolve()
    if not shared.exists():
        subprocess.run([args.nvcc, "-gencode", "arch=compute_90a,code=sm_90a", "-Xcompiler=-fPIC", "-shared",
                        "-O3", str(SOURCE), "-o", str(shared)], check=True)
    device, device_uuid, tiles, results = run(shared, args.kind, args.device, args.repeats, args.seed)
    report = {"kind": args.kind, "instruction": "wgmma.mma_async.sync.aligned.m64n8k32.f32.%s.%s" % KINDS[args.kind][1:],
              "device": device, "device_uuid": device_uuid, "seed": args.seed, "repeats": args.repeats,
              "tiles": tiles, "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
              "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "library_sha256": hashlib.sha256(shared.read_bytes()).hexdigest()}
    if args.measure:
        report["measurement"] = measure(results)
        passed = True
    else:
        report["constants"] = {"denominator": f"2^{args.denominator_log2}", "rounding_allowances": args.allowances,
                               "flush_noise": f"2^{args.flush_noise_log2}"}
        report.update(check(results, 1 << args.denominator_log2, args.allowances, 1 << args.flush_noise_log2))
        covered = all(group["guarded_results"] for group in report["coverage"].values())
        passed = bool(report["guarded_results"] and covered and not report["failures"])
    if args.dump:
        import gzip
        with gzip.open(args.output / f"{args.kind}-dump-seed{args.seed}.jsonl.gz", "wt") as stream:
            for family, ideal, norm, raw, largest, row, col in results:
                actual = None if ideal is None else fp32_units(raw)
                if actual is not None:
                    stream.write(json.dumps([family, row, col, str(ideal), str(norm), str(largest), str(actual)]) + "\n")
    text = json.dumps(report, indent=2) + "\n"
    (args.output / f"{args.kind}{'-measure' if args.measure else ''}-seed{args.seed}.json").write_text(text)
    print(text, end="")
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
