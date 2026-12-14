"""Litmus probe of the rank-5 TMA im2col load premise h100_tma_im2col5_conformance (h100@v0; approved 2026-11-18,
pending device validation).

The premise (spec/target/TmaIm2col5.v) states, for the narrow class a volumetric im2col form of the direct wgmma
convolution would use (rank-5 packed NDHWC FP32, element strides 1, SWIZZLE_128B, 32 channels per pixel, at most 256 pixels per
column, corners in [-16, 15], offsets in [0, 15], a 1024-byte aligned destination):
  * completion: the load signals exactly 128 * pixels bytes on its mbarrier, so a phase that expects them completes
    after the load (the probe waits for it with a bounded poll: status 5 if it never completes);
  * placement: element (i, c) of the box lies at the 128-byte swizzle of dst + 128 i + 4 c, and holds channel
    c_start + c of the i-th pixel of the bounding box after the base pixel (W fastest, then H, then D, then N,
    crossing rows, planes and volumes), shifted by the im2col offsets, or +0 when that is outside the tensor.

This probe (h100_tma_im2col5.cu) loads, for each case (the corner, padding, filter, dilation and channel classes of
the printed kernels, below), boxes at many base pixels (row starts, row ends, plane and volume crossings, a box that runs
past the last volume), at every filter tap and every channel chunk, at destinations 0..3 KB past a 1024-byte boundary, and
compares every word of every box with the premise's expectation, computed here from the tensor. A word that holds a
different element counts as `misplaced`; a nonzero word where +0 is expected, or +0 where an element is expected,
counts as `fill`; the poison the kernel writes before the load counts as `unwritten`. Every count must be 0.

Negative controls (must differ from the premise's expectation on the host, so the probe can tell them apart; their
device comparison is reported, not asserted, and on a conforming device it fails): `linear` (no swizzle), `per_volume`
(the traversal wraps inside the base pixel's volume instead of crossing to the next), `no_offsets` (the im2col
offsets ignored), `no_depth_offset` (the depth offset ignored) and `hd_swapped` (D counted before H).

These are finite observations, not a proof of the premise. --build-only and --prebuilt split the build (on a host
with the pinned CUDA 12.3) from the device run. The kernels' timing runs wait for this litmus (after=).
"""
import argparse, contextlib, ctypes, fcntl, hashlib, json, os, subprocess, sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_name("h100_tma_im2col5.cu")
SASS_MARKER = "UTMALDG.5D.IM2COL"
PREMISE = "h100_tma_im2col5_conformance"
MAX_PIXELS = 256
POISON = 0xFFFFFFFF
# (name, C, W, H, D, N, KD, KH, KW, DD, PD, PH, PW, pixels): lower corners (-PW, -PH, -PD), upper corners
# (PW - (KW-1), PH - (KH-1), PD - (KD-1)*DD); the bounding box is the output of the stride-1 convolution.
CASES = [
    ("l2-77-k5p4", 64, 8, 7, 5, 2, 5, 5, 5, 1, 4, 4, 4, 256),    # #77: unit-stride ConvTranspose3d k5 = direct k5, pad 4
    ("k3p0", 64, 10, 9, 6, 2, 3, 3, 3, 1, 0, 0, 0, 256),          # k3, no padding, two channel chunks
    ("k3p1-c32", 32, 9, 8, 7, 3, 3, 3, 3, 1, 1, 1, 1, 256),       # padding on every side, one channel chunk
    ("k3p2-c128", 128, 6, 5, 4, 2, 3, 3, 3, 1, 2, 2, 2, 256),     # the transposed-k3 padding, four channel chunks
    ("kd3x2x5-dil2", 64, 9, 6, 9, 2, 3, 2, 5, 2, 0, 1, 2, 256),   # unequal taps, a depth dilation (offsets up to 4)
    ("k5p4-p128", 64, 8, 7, 5, 2, 5, 5, 5, 1, 4, 4, 4, 128),      # 128 pixels per column
]


def lib_path(args):
    return (args.prebuilt or args.output) / "probe.so"


def build(args):
    args.output.mkdir(parents=True, exist_ok=True)
    library = args.output / "probe.so"
    command = [args.nvcc, "-std=c++17", "-O2", "-arch=sm_90a", "-shared", "-Xcompiler", "-fPIC", str(SOURCE), "-lcuda",
               "-o", str(library)]
    subprocess.run(command, check=True)
    sass = subprocess.check_output([str(Path(args.nvcc).with_name("cuobjdump")), "--dump-sass", str(library)], text=True)
    assert SASS_MARKER in sass, f"the im2col tensor load ({SASS_MARKER}) is missing"
    (args.output / "probe.sass").write_text(sass)
    identity = {"compile_command": command, "nvcc": subprocess.check_output([args.nvcc, "--version"], text=True)}
    (args.output / "build.json").write_text(json.dumps(identity, indent=2) + "\n")
    return library, sass, identity


def geometry(case):
    name, C, W, H, D, N, KD, KH, KW, DD, PD, PH, PW, P = case
    lw, lh, ld = -PW, -PH, -PD
    uw, uh, ud = PW - (KW - 1), PH - (KH - 1), PD - (KD - 1) * DD
    BW, BH, BD = W + uw - lw, H + uh - lh, D + ud - ld
    assert -16 <= min(lw, lh, ld, uw, uh, ud) and max(lw, lh, ld, uw, uh, ud) <= 15 and min(BW, BH, BD) > 0
    return dict(name=name, C=C, W=W, H=H, D=D, N=N, KD=KD, KH=KH, KW=KW, DD=DD, lw=lw, lh=lh, ld=ld, uw=uw, uh=uh,
                ud=ud, BW=BW, BH=BH, BD=BD, P=P)


def tensor_words(g):
    """A distinct nonzero pattern per element: its index + 1 (never the poison, never 0)."""
    return [e + 1 for e in range(g["C"] * g["W"] * g["H"] * g["D"] * g["N"])]


def loads_of(g):
    """Base linear pixels: the first, inside a row, the last of a row and of a plane, across a plane, a volume
    boundary, and one whose box runs past the last volume; every tap; every channel chunk; destination pages 0..3."""
    BW, BH, BD, N, P = g["BW"], g["BH"], g["BD"], g["N"], g["P"]
    plane, volume = BW * BH, BW * BH * BD
    bases = sorted(L for L in {0, 3, BW - 1, BW + 5, plane - 1, plane + 7, volume - P // 2, volume - 1, volume + 7,
                               (N - 1) * volume, N * volume - P // 3, N * volume - 1} if 0 <= L < N * volume)
    loads = []
    for L in bases:
        n, rem = divmod(L, volume)
        d, rem = divmod(rem, plane)
        h, w = g["lh"] + rem // BW, g["lw"] + rem % BW
        d += g["ld"]
        for kd in range(g["KD"]):
            for kh in range(g["KH"]):
                for kw in range(g["KW"]):
                    for c in range(0, g["C"], 32):
                        loads.append((L, (c, w, h, d, n, kw, kh, kd * g["DD"], len(loads) % 4, 0)))
    return loads


MODES = ("linear", "per_volume", "no_offsets", "no_depth_offset", "hd_swapped")


def expected(g, x, L, load, mode="premise"):
    """The words of one box in shared memory byte order, as the premise (or a negative control) places them."""
    c0, _, _, _, n0, ow, oh, od, _, _ = load
    BW, BH, BD, P, C, W, H, D, N = g["BW"], g["BH"], g["BD"], g["P"], g["C"], g["W"], g["H"], g["D"], g["N"]
    volume = BW * BH * BD
    words = [POISON] * (P * 32)
    if mode == "no_offsets":
        ow = oh = od = 0
    if mode == "no_depth_offset":
        od = 0
    for i in range(P):
        Li = L + i
        if mode == "per_volume":
            Li = n0 * volume + (Li - n0 * volume) % volume
        n, rem = divmod(Li, volume)
        if mode == "hd_swapped":
            h_, rem2 = divmod(rem, BW * BD)
            d_, w_ = divmod(rem2, BW)
        else:
            d_, rem2 = divmod(rem, BW * BH)
            h_, w_ = divmod(rem2, BW)
        d, h, w = g["ld"] + d_ + od, g["lh"] + h_ + oh, g["lw"] + w_ + ow
        inside = 0 <= n < N and 0 <= d < D and 0 <= h < H and 0 <= w < W
        for c in range(32):
            v = x[(((n * D + d) * H + h) * W + w) * C + c0 + c] if inside else 0
            chunk = (c // 4) ^ (i % 8) if mode != "linear" else c // 4
            words[(128 * i + 16 * chunk + 4 * (c % 4)) // 4] = v
    return words


def compare(got, want):
    counts = {"misplaced": 0, "fill": 0, "unwritten": 0}
    for a, b in zip(got, want):
        if a == b:
            continue
        if a == POISON:
            counts["unwritten"] += 1
        elif a == 0 or b == 0:
            counts["fill"] += 1
        else:
            counts["misplaced"] += 1
    return counts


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


def host_self_check():
    """The negative controls differ from the premise on the host, case by case (no GPU needed)."""
    differ = {}
    for case in CASES:
        g = geometry(case)
        x = tensor_words(g)
        loads = loads_of(g)
        for mode in MODES:
            differ.setdefault(mode, 0)
            differ[mode] += sum(expected(g, x, L, ld) != expected(g, x, L, ld, mode) for L, ld in loads)
    assert all(differ.values()), f"a negative control matches the premise on every load: {differ}"
    return differ


def run(args):
    differ = host_self_check()
    if args.host_only:
        print(json.dumps({"host_self_check": differ}))
        return
    if args.prebuilt is None:
        library, sass, identity = build(args)
    else:
        args.output.mkdir(parents=True, exist_ok=True)
        library = args.prebuilt / "probe.so"
        sass = (args.prebuilt / "probe.sass").read_text()
        assert SASS_MARKER in sass, f"the im2col tensor load ({SASS_MARKER}) is missing"
        identity = json.loads((args.prebuilt / "build.json").read_text())
    if args.build_only:
        print(json.dumps({"built": str(library), "host_self_check": differ}))
        return
    lib = ctypes.CDLL(str(library.resolve()))
    lib.kdsl_tma_im2col5_litmus.restype = ctypes.c_int
    sms = ctypes.c_int(0)
    results, stopped = [], None
    with gpu_lock(args.lock):
        for case in CASES:
            if stopped:
                break
            g = geometry(case)
            x = tensor_words(g)
            loads = loads_of(g)
            flat = [v for _, ld in loads for v in ld]
            tensor = (ctypes.c_uint32 * len(x))(*x)
            host_loads = (ctypes.c_int * len(flat))(*flat)
            out = (ctypes.c_uint32 * (len(loads) * MAX_PIXELS * 32))()
            status = lib.kdsl_tma_im2col5_litmus(g["C"], g["W"], g["H"], g["D"], g["N"], g["lw"], g["lh"], g["ld"],
                                                 g["uw"], g["uh"], g["ud"], g["P"], tensor, len(loads), host_loads,
                                                 out, ctypes.byref(sms))
            row = {"case": g["name"], "extents": [g["C"], g["W"], g["H"], g["D"], g["N"]],
                   "corners": [g["lw"], g["lh"], g["ld"], g["uw"], g["uh"], g["ud"]], "pixels": g["P"], "loads": len(loads),
                   "status": status, "misplaced": 0, "fill": 0, "unwritten": 0, "words_checked": 0,
                   "controls_matching_loads": {mode: 0 for mode in MODES}}
            if status == 0:
                for k, (L, ld) in enumerate(loads):
                    got = list(out[k * MAX_PIXELS * 32:k * MAX_PIXELS * 32 + g["P"] * 32])
                    for key, value in compare(got, expected(g, x, L, ld)).items():
                        row[key] += value
                    row["words_checked"] += len(got)
                    for mode in row["controls_matching_loads"]:
                        row["controls_matching_loads"][mode] += got == expected(g, x, L, ld, mode)
            else:
                stopped = row
            results.append(row)
            print(json.dumps(row), flush=True)
    gpu = subprocess.check_output(["nvidia-smi", "--query-gpu=name,uuid,driver_version", "--format=csv,noheader",
                                   "-i", os.environ.get("CUDA_VISIBLE_DEVICES", "0").split(",")[0]], text=True).strip()
    failures = [r for r in results if r["status"] or r["misplaced"] or r["fill"] or r["unwritten"]]
    sources = [SOURCE, Path(__file__), ROOT / "src/spec/target/TmaIm2col5.v"]
    report = {
        "schema": "kcert.h100-tma-im2col5-litmus/v1", "premise": PREMISE,
        "statement": "an im2col load (rank-5 NDHWC FP32, SWIZZLE_128B, 32 channels per pixel, <= 256 pixels, corners "
                     "in [-16, 15], offsets in [0, 15], 1024-byte aligned destination) signals 128 * pixels bytes on "
                     "its mbarrier and places element (i, c) at wg_xor_swizzle 3 (dst + 128 i + 4 c): the i-th "
                     "bounding-box pixel after the base pixel (W, H, D, N order), shifted by the offsets, or +0 outside",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "finite observations; the premise stays an explicit hypothesis of the theorems that use it",
        "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        "library_sha256": hashlib.sha256(library.read_bytes()).hexdigest(),
        "sass_sha256": hashlib.sha256(sass.encode()).hexdigest(),
        "compile_command": identity["compile_command"], "nvcc": identity["nvcc"], "gpu": gpu, "sm_count": sms.value,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES"), "host_self_check": differ,
        "stopped_at": stopped, "cases": len(results), "failures": len(failures),
        "words_checked": sum(r["words_checked"] for r in results), "results": results}
    (args.output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("premise", "cases", "failures", "words_checked", "stopped_at")}))
    assert not failures, f"{len(failures)} cases observed a violation: {failures[:4]}"
    assert len(results) == len(CASES), "the device phase stopped early"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--nvcc", default="nvcc")
    parser.add_argument("--output", type=Path, default=ROOT / "outputs" / "h100_tma_im2col5")
    parser.add_argument("--prebuilt", type=Path)
    parser.add_argument("--build-only", action="store_true")
    parser.add_argument("--host-only", action="store_true", help="only the host-side self check of the expectations")
    parser.add_argument("--lock", default=os.environ.get("KCERT_BENCH_LOCK"))
    run(parser.parse_args())
