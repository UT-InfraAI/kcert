"""Validate A100 TF32 MMA outcomes and cvt.rna.tf32.f32 against the TF32 contract (#366).

This probe is outside the compiler backend. It supplies finite diagnostic
evidence for the device premise a100_mma_tf32_numerical_conformance
(spec/profiles/a100_v0/MmaTf32Numerics.v); universal conformance stays a premise.
With --profile h100@v0 (#588) it builds for sm_90a, accepts only an H100 or H200
and checks h100_mma_tf32_numerical_conformance (spec/profiles/h100_v0/MmaTf32Numerics.v,
11 allowances); the default profile a100@v0 keeps the A100 build and checks.
--build-only and --prebuilt split the build (on a host with the pinned CUDA 12.3) from the
device run (on the host with the device).

Checks:
  * every FP32 word: cvt.rna.tf32.f32 equals (w + 0x1000) & ~0x1fff for non-NaN words and
    w & ~0x1fff for NaN words; the declared rounding tf32-rna/v1 therefore equals the
    hardware conversion on every non-NaN word (KDSL kernels use integer operations, not cvt);
  * the instruction reads only the 19 high bits of each operand register;
  * structured and random single-instruction tiles: every output of every guard-accepted
    tile satisfies the envelope; exactly representable tiles are bitwise exact;
  * unsupported tiles (NaN, infinity, missing headroom, non-TF32 words) are rejected by the
    guard; their native outputs are recorded as diagnostics only.
"""
import argparse, contextlib, ctypes, fcntl, hashlib, json, os, random, subprocess, sys
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from runtime.numerics.dot_contract import finite_units  # noqa: E402
from runtime.numerics.mma_tf32_contract import (  # noqa: E402
    A100_TF32_MMA, A100_TF32_MMA_NAME, A100_TF32_MMA_INSTRUCTION, H100_TF32_MMA, H100_TF32_MMA_NAME, SEED_SCALE,
    allowances_needed, decode_dot, guard, output_error, tf32_rna_word)

# The profile selects the build target, the accepted device, the envelope parameters and the report names.
PROFILES = {
    "a100@v0": {"arch": "sm_80", "defines": [], "parameters": A100_TF32_MMA, "envelope": A100_TF32_MMA_NAME,
                "premise": "a100_mma_tf32_numerical_conformance", "schema": "kcert.a100-tf32-mma-probe/v1",
                "spec": "src/spec/profiles/a100_v0/MmaTf32Numerics.v"},
    "h100@v0": {"arch": "sm_90a", "defines": ["-DKCERT_PROBE_MAJOR=9", "-DKCERT_PROBE_MINOR=0", '-DKCERT_PROBE_NAME="H100"',
                                             '-DKCERT_PROBE_NAME_ALT="H200"'],
                "parameters": H100_TF32_MMA, "envelope": H100_TF32_MMA_NAME,
                "premise": "h100_mma_tf32_numerical_conformance", "schema": "kcert.h100-tf32-mma-probe/v1",
                "spec": "src/spec/profiles/h100_v0/MmaTf32Numerics.v"},
}


@contextlib.contextmanager
def gpu_lock(path):
    """Hold the shared timing lock only around device phases, not host checking."""
    if path is None:
        yield
        return
    with open(path, "a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(handle, fcntl.LOCK_UN)


def f32_bits(value):
    """Round a Fraction to FP32 (nearest-even) for exact construction of test values."""
    import struct
    return struct.unpack("<I", struct.pack("<f", float(value)))[0]


def shaped_tile(fill_a=0, fill_b=0, fill_c=0, rows=16, cols=8):
    return (np.full((rows, 8), fill_a, np.uint32), np.full((8, cols), fill_b, np.uint32),
            np.full((rows, cols), fill_c, np.uint32))


def tf32_random(rng, emin, emax, subnormal=False):
    if subnormal and rng.random() < 0.3:
        return (rng.randrange(2) << 31) | (rng.randrange(1, 1 << 10) << 13)
    e = rng.randrange(max(1, emin), min(254, emax) + 1)
    return (rng.randrange(2) << 31) | (e << 23) | (rng.randrange(1 << 10) << 13)


def f32_random(rng, emin, emax):
    e = rng.randrange(max(1, emin), min(254, max(emin, emax)) + 1)
    return (rng.randrange(2) << 31) | (e << 23) | rng.randrange(1 << 23)


def cases(random_tiles, seed, rows=16, cols=8, subnormal_products=0):
    """The structured, random and unsupported tiles: A rows x 8, B 8 x cols (k, n), C rows x cols.
    The defaults are the m16n8k8 shape and the A100 case set; the TF32 wgmma probe (#588) uses
    64 x 128, and subnormal_products adds tiles of subnormal operands with large partners."""
    one = 0x3F800000
    result = []

    def tile(fill_a=0, fill_b=0, fill_c=0):
        return shaped_tile(fill_a, fill_b, fill_c, rows, cols)
    a, b, c = tile(); result.append(("zero", a, b, c, True))
    a, b, c = tile(0x80000000, 0, 0x80000000); result.append(("negative-zero", a, b, c, True))
    a, b, c = tile(one, one); result.append(("ones", a, b, c, True))
    a, b, c = tile(one, one, 0xBF800000); result.append(("seeded-ones", a, b, c, True))
    for k in range(8):
        a, b, c = tile()
        for r in range(rows): a[r, k] = f32_bits(Fraction(r + 1, 4))
        for n in range(cols): b[k, n] = f32_bits(Fraction(n + 1, 8))
        result.append((f"fragment-basis-{k}", a, b, c, True))
    a, b, c = tile(); c[:] = np.array([f32_bits(Fraction(i - rows * cols // 2, 16)) for i in range(rows * cols)],
                                      np.uint32).reshape(rows, cols)
    result.append(("distinct-seeds", a, b, c, True))
    # Subnormal TF32 operands, subnormal products and subnormal seeds (exact cases).
    a, b, c = tile(0x00080000, one); result.append(("subnormal-operand", a, b, c, True))
    a, b, c = tile(f32_bits(Fraction(1, 2 ** 70)), f32_bits(Fraction(1, 2 ** 70))); result.append(("subnormal-product", a, b, c, True))
    a, b, c = tile(0, 0, 1); result.append(("subnormal-seed", a, b, c, True))
    a, b, c = tile(f32_bits(Fraction(1, 2 ** 100)), f32_bits(Fraction(1, 2 ** 60))); result.append(("underflow-products", a, b, c, False))
    # Alignment and cancellation against a unit seed.
    for shift in range(20, 31):
        for sign in (0, 1):
            a, b, c = tile(f32_bits(Fraction(1, 2 ** shift)) | (sign << 31), one, one)
            result.append((f"unit-seed-2^-{shift}-{'neg' if sign else 'pos'}", a, b, c, False))
    for k in range(8):
        a, b, c = tile(f32_bits(Fraction(1, 2 ** 25)), one)
        a[:, k] = one
        result.append((f"unit-term-at-{k}", a, b, c, False))
    a, b, c = tile(0x7F7FE000, one); a[:, 1::2] = 0xFF7FE000; result.append(("large-cancellation", a, b, c, False))
    rng = random.Random(seed)
    families = [(spread, seeded, sub) for spread in (0, 2, 6, 12, 24, 40) for seeded in (0, 1, 2) for sub in (False,)]
    families += [(6, seeded, True) for seeded in (0, 1)]
    for i in range(random_tiles):
        spread, seeded, sub = families[i % len(families)]
        a, b, c = tile()
        base = 4 if sub else rng.randrange(70, 180)
        for r in range(rows):
            for k in range(8): a[r, k] = tf32_random(rng, base - spread, base + spread, sub)
        for k in range(8):
            for n in range(cols): b[k, n] = tf32_random(rng, 100, 130) if sub else tf32_random(rng, 127 - spread // 2, 127 + spread // 2)
        pe = 1 if sub else base
        for r in range(rows):
            for n in range(cols):
                if seeded == 1: c[r, n] = f32_random(rng, pe - spread, pe + spread)
                elif seeded == 2: c[r, n] = f32_random(rng, pe + spread, pe + spread + 8)
        result.append((f"random-s{spread}-c{seeded}{'-sub' if sub else ''}-{i}", a, b, c, False))
    # Subnormal operands with large partners (#588): products from about 2^-110 to 2^-6, so a
    # flushed operand would lose a product far above the absolute noise. Off by default; an
    # independent generator keeps the cases above unchanged.
    scaled = random.Random(seed + 2)
    for i in range(subnormal_products):
        a, b, c = tile()
        # A is (rows, k) and B is (k, cols); the small side is A for even i and B for odd i.
        small, large = (a, b.T) if i % 2 == 0 else (b.T, a)
        for x in range(small.shape[0]):
            for k in range(8):
                small[x, k] = ((scaled.randrange(2) << 31) | (scaled.randrange(1, 1 << 10) << 13) if scaled.random() < 0.6
                               else tf32_random(scaled, 1, 8))
        for y in range(large.shape[0]):
            for k in range(8): large[y, k] = tf32_random(scaled, 127 + 40, 127 + 120)
        if i % 4 >= 2:
            for r in range(rows):
                for n in range(cols): c[r, n] = f32_random(scaled, 1, 100)
        result.append((f"subnormal-{'a' if i % 2 == 0 else 'b'}-large-partner{'-seeded' if i % 4 >= 2 else ''}-{i}",
                       a, b, c, False))
    # Unsupported inputs: rejected by the guard.
    for label, bits in [("nan-operand", 0x7FC00000), ("infinity-operand", 0x7F800000), ("non-tf32-operand", 0x3F800001)]:
        a, b, c = tile(bits, one); result.append((label, a, b, c, False))
    for label, bits in [("seed-infinity", 0x7F800000), ("seed-nan", 0x7FC00000)]:
        a, b, c = tile(0, 0, bits); result.append((label, a, b, c, False))
    a, b, c = tile(0x7F7FE000, 0x40000000); result.append(("overflow", a, b, c, False))
    return result


def build(args, profile):
    """Compile the probe library and record its SASS and the compiler identity."""
    args.output.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).with_name("a100_mma_tf32_envelope.cu")
    library = args.output / "probe.so"
    command = [args.nvcc, "-std=c++17", "-O2", "-arch=" + profile["arch"], *profile["defines"], "-shared", "-Xcompiler",
               "-fPIC", str(source), "-o", str(library)]
    subprocess.run(command, check=True)
    sass = subprocess.check_output([str(Path(args.nvcc).with_name("cuobjdump")), "--dump-sass", str(library)], text=True)
    assert "HMMA.1688.F32.TF32" in sass, "TF32 MMA native instruction missing"
    (args.output / "probe.sass").write_text(sass)
    identity = {"compile_command": command, "nvcc": subprocess.check_output([args.nvcc, "--version"], text=True)}
    (args.output / "build.json").write_text(json.dumps(identity, indent=2) + "\n")
    return source, library, sass, identity


def load(args):
    profile = PROFILES[args.profile]
    if args.prebuilt is None:
        source, library, sass, identity = build(args, profile)
    else:
        args.output.mkdir(parents=True, exist_ok=True)
        source = Path(__file__).with_name("a100_mma_tf32_envelope.cu")
        library = args.prebuilt / "probe.so"
        sass = (args.prebuilt / "probe.sass").read_text()
        assert "HMMA.1688.F32.TF32" in sass, "TF32 MMA native instruction missing"
        identity = json.loads((args.prebuilt / "build.json").read_text())
        assert "-arch=" + profile["arch"] in identity["compile_command"], "prebuilt library of another profile"
    command = identity
    lib = ctypes.CDLL(str(library.resolve()))
    p32 = ctypes.POINTER(ctypes.c_uint32)
    lib.kdsl_mma_tf32_probe.argtypes = [p32, p32, p32, p32, ctypes.c_int, ctypes.c_int]
    lib.kdsl_tf32_convert.argtypes = [p32, p32, ctypes.c_int, ctypes.c_int]
    lib.kdsl_tf32_sweep.argtypes = [ctypes.POINTER(ctypes.c_ulonglong), p32, p32, ctypes.c_int]
    lib.kdsl_mma_tf32_device.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)]
    return lib, p32, command, source, library, sass


def run(args):
    profile = PROFILES[args.profile]
    parameters = profile["parameters"]
    lib, p32, identity, source, library, sass = load(args)
    name, uuid = ctypes.create_string_buffer(256), ctypes.create_string_buffer(16)
    major, minor = ctypes.c_int(), ctypes.c_int()
    assert lib.kdsl_mma_tf32_device(args.device, name, uuid, ctypes.byref(major), ctypes.byref(minor)) == 0
    # 1. Exhaustive conversion sweep against the measured hardware rule.
    mismatches, first, first_actual = ctypes.c_ulonglong(), ctypes.c_uint32(), ctypes.c_uint32()
    with gpu_lock(args.lock): assert lib.kdsl_tf32_sweep(ctypes.byref(mismatches), ctypes.byref(first), ctypes.byref(first_actual), args.device) == 0
    assert mismatches.value == 0, ("cvt.rna.tf32.f32 differs from the measured rule", hex(first.value), hex(first_actual.value))
    probe_words = np.array([0, 0x80000000, 1, 0x1000, 0x1FFF, 0x2000, 0x3F800FFF, 0x3F801000, 0x3F803000, 0xBF801000,
                            0x7F7FEFFF, 0x7F7FF000, 0x7F7FFFFF, 0x7F800000, 0xFF800000, 0x7F800001, 0x7F801000,
                            0x7FC00000, 0x7FFFFFFF, 0xFFC00001], np.uint32)
    converted = np.empty_like(probe_words)
    with gpu_lock(args.lock): assert lib.kdsl_tf32_convert(probe_words.ctypes.data_as(p32), converted.ctypes.data_as(p32), len(probe_words), args.device) == 0
    conversions = [{"input": f"{int(w):08x}", "cvt_rna": f"{int(o):08x}", "declared": f"{tf32_rna_word(int(w)):08x}"}
                   for w, o in zip(probe_words, converted)]
    for row in conversions:
        word = int(row["input"], 16)
        if (word & 0x7FFFFFFF) <= 0x7F800000:
            assert row["cvt_rna"] == row["declared"], row
    # 2. The instruction ignores the 13 low operand bits.
    rng = random.Random(args.seed + 1)
    low_a = np.array([[(tf32_random(rng, 120, 134) | rng.randrange(1, 1 << 13)) for _ in range(8)] for _ in range(16)], np.uint32)
    low_b = np.array([[(tf32_random(rng, 120, 134) | rng.randrange(1, 1 << 13)) for _ in range(8)] for _ in range(8)], np.uint32)
    seeds = np.zeros((16, 8), np.uint32)
    stacked = lambda arrays: np.ascontiguousarray(np.stack(arrays))
    pa, pb, pc = stacked([low_a, low_a & 0xFFFFE000]), stacked([low_b, low_b & 0xFFFFE000]), stacked([seeds, seeds])
    pd = np.empty_like(pc)
    with gpu_lock(args.lock): assert lib.kdsl_mma_tf32_probe(pa.ctypes.data_as(p32), pb.ctypes.data_as(p32), pc.ctypes.data_as(p32), pd.ctypes.data_as(p32), 2, args.device) == 0
    assert np.array_equal(pd[0], pd[1]), "operand low bits changed the result"
    # 3. Tiles.
    supported, rejected = [], []
    for case in cases(args.random_tiles, args.seed, subnormal_products=args.subnormal_products):
        label, a, b, c, _ = case
        if all(guard([int(v) for v in a[r]], [int(v) for v in b[:, n]], int(c[r, n]), parameters)
               for r in range(16) for n in range(8)):
            supported.append(case)
        else:
            rejected.append(case)
    everything = supported + rejected
    a = stacked([x[1] for x in everything]); b = stacked([x[2] for x in everything]); c = stacked([x[3] for x in everything])
    d = np.empty_like(c)
    with gpu_lock(args.lock): assert lib.kdsl_mma_tf32_probe(a.ctypes.data_as(p32), b.ctypes.data_as(p32), c.ctypes.data_as(p32), d.ctypes.data_as(p32), len(everything), args.device) == 0
    summaries, worst_ratio, worst, exact_outputs = [], Fraction(-1), None, 0
    violations, inexact, needed_histogram = [], [], {}
    for i, (label, _, _, _, exact) in enumerate(supported):
        maximum_ratio = Fraction(0)
        for r in range(16):
            for n in range(8):
                left = [int(v) for v in a[i, r]]; right = [int(v) for v in b[i, :, n]]
                initial, actual = int(c[i, r, n]), int(d[i, r, n])
                checked = output_error(left, right, initial, actual, parameters)
                ideal, norm = decode_dot(left, right, initial, parameters)
                needed = None if checked is None else allowances_needed(norm, checked[0], parameters)
                needed_histogram[str(needed)] = needed_histogram.get(str(needed), 0) + 1
                if checked is None or checked[0] > checked[1]:
                    violations.append({"case": label, "row": r, "column": n, "actual_bits": f"{actual:08x}",
                                       "error_units_2^-298": None if checked is None else str(checked[0]),
                                       "budget_units_2^-298": None if checked is None else str(checked[1]),
                                       "allowances_needed": needed})
                    continue
                if exact:
                    if not (ideal % SEED_SCALE == 0 and finite_units(actual, "f32") == ideal // SEED_SCALE):
                        inexact.append({"case": label, "row": r, "column": n, "actual_bits": f"{actual:08x}"})
                    exact_outputs += 1
                ratio = Fraction(checked[0], checked[1]) if checked[1] else Fraction(0)
                maximum_ratio = max(maximum_ratio, ratio)
                if ratio > worst_ratio:
                    worst_ratio = ratio
                    worst = {"case": label, "row": r, "column": n, "actual_bits": f"{actual:08x}",
                             "error_units_2^-298": str(checked[0]), "budget_units_2^-298": str(checked[1]),
                             "allowances_needed": needed}
        summaries.append({"case": label, "outputs": 128, "max_error_to_envelope": float(maximum_ratio), "exact_case": exact})
    diagnostics = []
    for j, (label, _, _, _, _) in enumerate(rejected):
        i = len(supported) + j
        diagnostics.append({"case": label, "output_00": f"{int(d[i, 0, 0]):08x}", "output_01": f"{int(d[i, 0, 1]):08x}"})
    sources = [source, Path(__file__), ROOT / "runtime/numerics/mma_tf32_contract.py", ROOT / "runtime/numerics/dot_contract.py",
               ROOT / "src/spec/target/Tf32Numerics.v", ROOT / profile["spec"]]
    report = {
        "schema": profile["schema"], "envelope": profile["envelope"], "instruction": A100_TF32_MMA_INSTRUCTION,
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "scope": f"instruction diagnostics; universal target conformance remains the explicit premise {profile['premise']}",
        "compiler_pass": None,
        "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        "library_sha256": hashlib.sha256(library.read_bytes()).hexdigest(), "sass_sha256": hashlib.sha256(sass.encode()).hexdigest(),
        "compile_command": identity["compile_command"],
        "gpu": {"name": name.value.decode(), "uuid": uuid.raw.hex(), "major": major.value, "minor": minor.value},
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES"),
        "nvcc": identity["nvcc"],
        "driver": subprocess.check_output(["nvidia-smi", "--query-gpu=driver_version", "--format=csv,noheader"], text=True).splitlines()[0],
        "conversion_sweep": {"words": 1 << 32, "mismatches_against_measured_rule": mismatches.value,
                             "rule": "non-NaN: (w + 0x1000) & 0xffffe000; NaN: w & 0xffffe000",
                             "declared_tf32_rna_v1_equals_hardware_on_non_nan_words": True, "examples": conversions},
        "operand_low_bits_ignored": True,
        "seed": args.seed, "random_tiles": args.random_tiles, "admitted_tiles": len(supported),
        "checked_outputs": len(supported) * 128, "exact_outputs": exact_outputs, "violations": len(violations),
        "guard_rejected_tiles": [x[0] for x in rejected], "rejected_diagnostics": diagnostics,
        "worst_error_to_envelope": float(worst_ratio), "worst_output": worst, "cases": summaries}
    if args.profile != "a100@v0" or args.subnormal_products or violations:
        report |= {"profile": args.profile, "rounding_allowances": parameters.rounding_allowances,
                   "subnormal_product_tiles": args.subnormal_products,
                   "allowances_needed_histogram": needed_histogram, "violation_outputs": violations[:256],
                   "inexact_exact_case_outputs": inexact[:256], "inexact_exact_case_count": len(inexact)}
    (args.output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("admitted_tiles", "checked_outputs", "exact_outputs", "violations",
                                              "worst_error_to_envelope")} | {"rejected": len(rejected)}))
    assert not violations, f"{len(violations)} outputs outside the envelope"
    assert not inexact, f"{len(inexact)} outputs of exactly representable tiles are not exact"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, default=ROOT / "outputs/mma-tf32-envelope")
    p.add_argument("--nvcc", default="/usr/local/cuda-12.3/bin/nvcc")
    p.add_argument("--device", type=int, default=0)
    p.add_argument("--random-tiles", type=int, default=1024)
    p.add_argument("--seed", type=int, default=20261025)
    p.add_argument("--lock", default=None, help="flock file held around each device phase")
    p.add_argument("--profile", choices=sorted(PROFILES), default="a100@v0")
    p.add_argument("--subnormal-products", type=int, default=0,
                   help="tiles of subnormal operands with large partners (#588); the A100 record uses 0")
    p.add_argument("--build-only", action="store_true", help="compile the probe into --output and stop")
    p.add_argument("--prebuilt", type=Path, default=None, help="directory of a --build-only build to run instead of compiling")
    args = p.parse_args()
    if not 0 <= args.random_tiles <= 100000:
        p.error("random-tiles must be between 0 and 100000")
    if args.build_only:
        build(args, PROFILES[args.profile])
    else:
        run(args)
