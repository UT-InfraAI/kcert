"""Litmus probe of the shifted-descriptor premise h100_wgmma_sw128_shift_conformance (h100@v0, profile
h100-wgmma-sw128-shift/v2; restated 2026-11-24 with base offset 0, #1117).

The premise (spec/target/WgmmaSwizzleShift.v): a wgmma.mma_async shared-memory descriptor with the 128-byte swizzle,
K-major, LBO 16 and SBO 1024 bytes, whose start lies j rows and q K slices past a 1024-byte pattern boundary P
(start P + 128*j + 32*q, j in 0..6) and whose base offset field is 0, reads element (r, k) of its operand at the
word the 128-byte swizzle places at row j + r, word 8*q + k of the region at P (wg_sw128_descriptor_reads). The
tap-reuse form of the direct TF32 wgmma convolution (emit/WgmmaConvPrinter.v, wc_tr_tap; L1 #65 and #78) issues the
A operand of filter column kw through such a descriptor, j = kw.

History: v1 stated base offset j (the PTX ISA formula). Its run on a TACC Vista GH200 (2026-11-17) refuted it: with
base offset j the device swizzles relative to the start. The same run's base-offset-0 rows matched the absolute map
on all 32 rows, which is the v2 statement; this probe now asserts those rows.

The probe (h100_wgmma_swizzle_shift.cu) places a region of 80 rows x 32 small-integer FP32 words (A) and a tile of
N rows (B) in the 128-byte swizzle at 1024-byte aligned addresses, by generic stores (place "generic") or by two
SWIZZLE_128B TMA boxes as the kernel stages them (place "tma"), and issues one m64nNk8 TF32 wgmma (N = 32 and 64, the
#78 and #65 instructions) per case: every shift j in 0..7 and K slice q in 0..3, --rounds rounds of fresh data. The
words are integers in [-8, 8], so every product and every sum of 8 is exact in TF32 and FP32: the expected D is exact.

Checked, per (N, place):
  * premise (probe mode 1, base offset 0): D equals the products of rows j..j+63 for every shift j in 0..6 and slice
    q. Every count must be 0. Shift 7 is outside the premise (the kernel never uses it) and is reported;
  * negative control (asserted to fail): the same mode-1 outputs compared with what a device would return that
    swizzles relative to the start (row phase r instead of j + r) must differ, for every j in 1..6. The two
    expectations differ on this data (checked on the host first), so on a device where the premise check passes
    this control fails: it shows that the probe tells the two address maps apart;
  * diagnostics (reported, not asserted): probe mode 0, base offset j (the refuted v1 form; on the GH200 it matched
    the relative map), and mode 2, a deliberately wrong base offset (j + 1) & 7 (on the GH200 it matched neither).
These are finite observations, not a proof of the premise. --build-only and --prebuilt split the build (on a host
with the pinned CUDA 12.3) from the device run.
"""
import argparse, contextlib, ctypes, fcntl, hashlib, json, os, random, subprocess
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_name("h100_wgmma_swizzle_shift.cu")
SASS_MARKERS = ("HGMMA.64x32x8.F32.TF32", "HGMMA.64x64x8.F32.TF32", "UTMALDG.2D")
PREMISE = "h100_wgmma_sw128_shift_conformance"
ROWS, CASES = 80, 32
PREMISE_SHIFTS = range(7)
MODES = {0: "diagnostic-base-offset-j", 1: "premise-base-offset-0", 2: "diagnostic-wrong-base-offset"}
PREMISE_MODE = 1
PLACES = {0: "generic", 1: "tma"}


@contextlib.contextmanager
def gpu_lock(path):
    if path is None:
        yield
        return
    with open(path, "a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(handle, fcntl.LOCK_UN)


def build(args):
    args.output.mkdir(parents=True, exist_ok=True)
    library = args.output / "probe.so"
    command = [args.nvcc, "-std=c++17", "-O2", "-arch=sm_90a", "-shared", "-Xcompiler", "-fPIC", str(SOURCE), "-lcuda",
               "-o", str(library)]
    subprocess.run(command, check=True)
    sass = subprocess.check_output([str(Path(args.nvcc).with_name("cuobjdump")), "--dump-sass", str(library)], text=True)
    missing = [m for m in SASS_MARKERS if m not in sass]
    assert not missing, f"the probe's instructions are missing: {missing}"
    (args.output / "probe.sass").write_text(sass)
    identity = {"compile_command": command, "nvcc": subprocess.check_output([args.nvcc, "--version"], text=True),
                "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest()}
    (args.output / "build.json").write_text(json.dumps(identity, indent=2) + "\n")
    return library, sass, identity


def swizzled_row_word(byte):
    """The logical (row, word) of the region byte stored at physical offset `byte` (the 128-byte swizzle is an
    involution: it keeps bits 7-9 and XORs bits 4-6 with them)."""
    logical = byte ^ (((byte >> 7) & 7) << 4)
    return logical // 128, (logical % 128) // 4


def expected(a, b, n, j, q, relative=False):
    """D[m][c] = sum_k A(m, k) * B[c][8q + k]. The premise: A(m, k) is region row j + m, word 8q + k. relative: the
    address map of a device that XORs bits 4-6 with the row index r relative to the start (no base offset)."""
    d = []
    for m in range(64):
        row = []
        for c in range(n):
            total = 0
            for k in range(8):
                if relative:
                    linear = 128 * (j + m) + 4 * (8 * q + k)
                    physical = linear ^ ((m & 7) << 4)
                    ra, wa = swizzled_row_word(physical)
                else:
                    ra, wa = j + m, 8 * q + k
                total += a[ra * 32 + wa] * b[c * 32 + 8 * q + k]
            row.append(total)
        d.append(row)
    return d


def mismatches(out, base, d, n):
    return sum(1 for m in range(64) for c in range(n) if out[base + m * n + c] != d[m][c])


def run(args):
    if args.prebuilt is None:
        library, sass, identity = build(args)
    else:
        args.output.mkdir(parents=True, exist_ok=True)
        library = args.prebuilt / "probe.so"
        sass = (args.prebuilt / "probe.sass").read_text()
        missing = [m for m in SASS_MARKERS if m not in sass]
        assert not missing, f"the prebuilt probe's instructions are missing: {missing}"
        identity = json.loads((args.prebuilt / "build.json").read_text())
    lib = ctypes.CDLL(str(library.resolve()))
    lib.kdsl_wgmma_shift_litmus.argtypes = [ctypes.c_int] * 4 + [ctypes.POINTER(ctypes.c_float)] * 3 + \
        [ctypes.POINTER(ctypes.c_int)]
    lib.kdsl_wgmma_shift_litmus.restype = ctypes.c_int
    rng = random.Random(args.seed)
    rounds = args.rounds
    a = [float(rng.randint(-8, 8)) for _ in range(rounds * ROWS * 32)]
    b = [float(rng.randint(-8, 8)) for _ in range(rounds * 64 * 32)]
    a_buf = (ctypes.c_float * len(a))(*a)
    b_buf = (ctypes.c_float * len(b))(*b)
    sms = ctypes.c_int(0)
    # the host side first: the premise's and the relative map's expectations differ for every shift j != 0
    expectations = {}
    for n in (32, 64):
        for r in range(rounds):
            ar, br = a[r * ROWS * 32:(r + 1) * ROWS * 32], b[r * 64 * 32:(r + 1) * 64 * 32]
            for j in range(8):
                for q in range(4):
                    premise, relative = expected(ar, br, n, j, q), expected(ar, br, n, j, q, relative=True)
                    assert j == 0 or premise != relative, f"the data do not separate the maps at n={n} j={j} q={q}"
                    expectations[(n, r, j, q)] = (premise, relative)
    results, stopped = [], None
    with gpu_lock(args.lock):
        for n in (32, 64):
            for place in PLACES:
                for mode in MODES:
                    if stopped:
                        break
                    out = (ctypes.c_float * (rounds * CASES * 64 * n))()
                    status = lib.kdsl_wgmma_shift_litmus(n, rounds, mode, place, a_buf, b_buf, out, ctypes.byref(sms))
                    for j in range(8):
                        counts = {"premise": 0, "relative": 0, "elements": 0}
                        for r in range(rounds):
                            for q in range(4):
                                premise, relative = expectations[(n, r, j, q)]
                                base = (r * CASES + j * 4 + q) * 64 * n
                                counts["premise"] += mismatches(out, base, premise, n) if not status else 64 * n
                                counts["relative"] += mismatches(out, base, relative, n) if not status else 64 * n
                                counts["elements"] += 64 * n
                        row = {"n": n, "place": PLACES[place], "mode": MODES[mode], "shift": j,
                               "in_premise": j in PREMISE_SHIFTS, "rounds": rounds, "status": status,
                               "mismatches_vs_premise": counts["premise"],
                               "mismatches_vs_relative_map": counts["relative"], "elements": counts["elements"]}
                        results.append(row)
                        print(json.dumps(row), flush=True)
                    if status:  # a CUDA error loses the context: stop here
                        stopped = {"n": n, "place": PLACES[place], "mode": MODES[mode], "status": status}
    gpu = subprocess.check_output(["nvidia-smi", "--query-gpu=name,uuid,driver_version", "--format=csv,noheader",
                                   "-i", os.environ.get("CUDA_VISIBLE_DEVICES", "0").split(",")[0]], text=True).strip()
    checked = [r for r in results if r["mode"] == MODES[PREMISE_MODE] and r["in_premise"]]
    failures = [r for r in checked if r["status"] or r["mismatches_vs_premise"]]
    control = [r for r in results if r["mode"] == MODES[PREMISE_MODE] and r["in_premise"] and r["shift"] != 0]
    control_passed = [r for r in control if not r["status"] and r["mismatches_vs_relative_map"] == 0]
    sources = [SOURCE, Path(__file__), ROOT / "src/spec/target/WgmmaSwizzleShift.v", ROOT / "src/emit/WgmmaConvPrinter.v"]
    report = {
        "schema": "kcert.h100-wgmma-swizzle-shift-litmus/v2", "premise": PREMISE,
        "statement": "an SW128 K-major descriptor (LBO 16, SBO 1024) whose start is j rows (j in 0..6) and q K slices "
                     "past a 1024-byte pattern boundary, with base offset 0, reads row j + r, word 8q + k of the "
                     "swizzled region",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "finite observations; the premise stays an explicit hypothesis of the theorems that use it",
        "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        "library_sha256": hashlib.sha256(library.read_bytes()).hexdigest(),
        "sass_sha256": hashlib.sha256(sass.encode()).hexdigest(),
        "compile_command": identity["compile_command"], "nvcc": identity["nvcc"], "gpu": gpu, "sm_count": sms.value,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES"), "seed": args.seed, "rounds": rounds,
        "stopped_at": stopped, "premise_rows": len(checked), "premise_failures": len(failures),
        "premise_elements_checked": sum(r["elements"] for r in checked),
        "negative_control_rows": len(control), "negative_control_unexpected_passes": len(control_passed),
        "results": results}
    (args.output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("premise", "premise_rows", "premise_failures", "premise_elements_checked",
                                              "negative_control_rows", "negative_control_unexpected_passes",
                                              "stopped_at")}))
    assert not stopped, f"the probe stopped: {stopped}"
    assert not failures, f"{len(failures)} premise rows observed a mismatch: {failures[:4]}"
    assert not control_passed, f"the negative control passed (the probe cannot tell the maps apart): {control_passed[:4]}"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, default=ROOT / "outputs/wgmma-swizzle-shift-litmus")
    p.add_argument("--nvcc", default="/usr/local/cuda-12.3/bin/nvcc")
    p.add_argument("--rounds", type=int, default=16)
    p.add_argument("--seed", type=int, default=20261116)
    p.add_argument("--lock", default=None, help="flock file held around the device phase")
    p.add_argument("--build-only", action="store_true", help="compile the probe into --output and stop")
    p.add_argument("--prebuilt", type=Path, default=None, help="directory of a --build-only build to run")
    args = p.parse_args()
    if not 1 <= args.rounds <= 4096:
        p.error("rounds must be in [1, 4096]")
    if args.build_only:
        build(args)
    else:
        run(args)
