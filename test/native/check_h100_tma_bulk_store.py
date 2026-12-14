"""Litmus probe of the TMA bulk-store premise h100_tma_bulk_store_conformance (h100@v0; adopted 2026-11-15,
pending device validation).

The premise (spec/target/TmaBulkStore.v) bundles three hardware statements that the TMA store epilogue of the
direct wgmma convolution (emit/WgmmaConvPrinter.v, wc_store_epilogue) relies on:
  * reads before reuse: after cp.async.bulk.wait_group.read 0 and a barrier, a bulk tensor store has finished
    reading its shared buffer, so the next epoch's generic writes to the buffer do not reach global memory;
  * completion at exit: after cp.async.bulk.wait_group 0 every store is complete, and the next stream-ordered
    kernel reads the stored words;
  * clipping: box elements outside the tensor map's extents are not written.

This probe (h100_tma_bulk_store.cu) runs the epilogue's protocol in persistent blocks of two store groups with
extra load warps, on tensors whose edge tiles stick out of the tensor in the first and second dimensions, at one
and two blocks per SM, with and without a second kernel streaming memory on another stream, for --rounds rounds
of fresh patterns each. A stream-ordered checker kernel compares every word of the allocation (the tensor and a
sentinel guard before and after it) with its expected value. For the protocol (mode 0) every count must be 0:
  * stale_or_later_epoch: tensor words holding another epoch's pattern (reads before reuse);
  * other_mismatch: tensor words holding neither (completion at exit, or corruption);
  * guard_changed: sentinel words outside the tensor that changed (clipping).
Diagnostic modes are reported, not asserted: mode 1 skips wait_group.read, mode 2 skips the final wait_group 0,
and mode 3 (the stronger negative control) overwrites the buffer with a poison right after the issue, behind one
barrier and with no wait. Window 3 saw modes 1 and 2 pass every time: the next epoch's writes come too late to race
a 32 KB store. A nonzero other_mismatch count in mode 3 shows the probe can see a store that read its buffer late;
if mode 3 also passes, the probe has not shown it can detect a violation.
These are finite observations, not a proof of the premise. --build-only and --prebuilt split the build (on a host
with the pinned CUDA 12.3) from the device run.

Bisection of the v7 #63 fault (window 4): v7 stopped with an illegal instruction at its bulk store while this probe
passed. --features adds v7's features one at a time, each a flag bit of the kernel (see h100_tma_bulk_store.cu):
wgmma (a wgmma chain before each store), producer (a TMA-load producer warp with full/empty mbarriers), bigsmem
(197888 B dynamic smem, buffers at 0x20000 + q*0x8000, barriers at 0x30000) and ring8 (8 stages of 16 KB; needs
producer). --row-pitch P stores v7's tile origins y*P + 64*a; with P = 1022 (#63's output width) odd rows start at
2 mod 4 words, a start that is not a 16-byte multiple. The counts and their meaning are the same for every
combination. A nonzero status (for example 6 or 7 after an illegal instruction) stops the device phase, since the
context is lost; the report is written with the runs so far.
"""
import argparse, contextlib, ctypes, fcntl, hashlib, json, os, subprocess, sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_name("h100_tma_bulk_store.cu")
SASS_MARKER = "UTMASTG.3D"
# the feature paths are runtime flags, so their instructions are always compiled in
FEATURE_MARKERS = ("HGMMA.64x128x8.F32.TF32", "UTMALDG.3D", "SYNCS.ARRIVE.TRANS64", "SYNCS.PHASECHK.TRANS64")
FEATURES = {"wgmma": 32, "producer": 64, "bigsmem": 128, "ring8": 256}
PREMISE = "h100_tma_bulk_store_conformance"
# (name, n0, n1, n2, d1): n0 a multiple of 4 (16-byte strides); edge tiles in n0 and n1 where noted
CASES = [
    ("edge-both", 1020, 300, 3, 128),      # 16 x 3 tiles per plane, the last of each row and column clipped
    ("conv63-like", 8176, 128, 4, 128),    # the #63 output map shape class: (plane, OC, batches), plane edge clipped
    ("aligned", 4096, 128, 2, 128),        # no clipping
    ("short-rows", 60, 40, 5, 16),         # every tile clipped in n0 (60 < 64) and the last in n1
]
MODES = {0: "protocol", 1: "control-no-wait-read", 2: "diagnostic-no-final-wait",
         3: "control-overwrite-after-issue"}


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
    assert SASS_MARKER in sass, "the bulk tensor store instruction is missing"
    missing = [m for m in FEATURE_MARKERS if m not in sass]
    assert not missing, f"the feature instructions are missing: {missing}"
    (args.output / "probe.sass").write_text(sass)
    identity = {"compile_command": command, "nvcc": subprocess.check_output([args.nvcc, "--version"], text=True)}
    (args.output / "build.json").write_text(json.dumps(identity, indent=2) + "\n")
    return library, sass, identity


def run(args):
    features = sorted(set(args.features), key=list(FEATURES).index)
    if args.prebuilt is None:
        library, sass, identity = build(args)
    else:
        args.output.mkdir(parents=True, exist_ok=True)
        library = args.prebuilt / "probe.so"
        sass = (args.prebuilt / "probe.sass").read_text()
        assert SASS_MARKER in sass, "the bulk tensor store instruction is missing"
        if features or args.row_pitch:
            missing = [m for m in FEATURE_MARKERS if m not in sass]
            assert not missing, f"the prebuilt probe predates the bisection features: {missing} missing"
        identity = json.loads((args.prebuilt / "build.json").read_text())
    lib = ctypes.CDLL(str(library.resolve()))
    u64x4 = ctypes.c_ulonglong * 4
    lib.kdsl_tma_store_litmus.argtypes = [ctypes.c_int] * 8 + [ctypes.c_uint, u64x4, ctypes.POINTER(ctypes.c_int)]
    lib.kdsl_tma_store_litmus.restype = ctypes.c_int
    sms = ctypes.c_int(0)
    results = []
    modes = [0] + ([1, 2, 3] if args.diagnostics else [])
    cases = CASES
    if args.case:
        name, *dims = args.case.split(',')
        cases = [(name,) + tuple(int(v) for v in dims)]
    flag = 16 if args.map_global else 0
    bits = sum(FEATURES[f] for f in features) | (args.row_pitch << 16)
    if args.row_pitch:
        unfit = [c[0] for c in cases if c[1] % args.row_pitch]
        assert not unfit, f"--row-pitch {args.row_pitch} needs every n0 to be a multiple of it: {unfit}"
    stopped = None
    with gpu_lock(args.lock):
        probe = u64x4()
        status = lib.kdsl_tma_store_litmus(64, 1, 1, 1, 1, 1, 0, 0, 1, probe, ctypes.byref(sms))
        assert status == 0, f"probe setup failed ({status})"
        for name, n0, n1, n2, d1 in cases:
            for blocks in (1, 2):
                for concurrent in (0, 1):
                    for mode in modes:
                        if stopped:
                            break
                        totals = u64x4()
                        grid = blocks * sms.value
                        rounds = args.rounds if mode == 0 else max(1, args.rounds // 4)
                        status = lib.kdsl_tma_store_litmus(n0, n1, n2, d1, grid, rounds, mode | flag | bits,
                                                           concurrent,
                                                           args.seed, totals, ctypes.byref(sms))
                        row = {"case": name, "extents": [n0, n1, n2], "box": [64, d1, 1], "grid": grid,
                               "blocks_per_sm": blocks, "concurrent_kernel": bool(concurrent), "mode": MODES[mode],
                               "map_in_global_memory": bool(flag), "features": features,
                               "row_pitch": args.row_pitch, "rounds": rounds, "status": status, "stale_or_later_epoch": totals[0],
                               "other_mismatch": totals[1], "guard_changed": totals[2], "tensor_words_checked": totals[3]}
                        results.append(row)
                        print(json.dumps(row), flush=True)
                        if status:  # an illegal instruction (or any CUDA error) loses the context: stop here
                            stopped = row
    gpu = subprocess.check_output(["nvidia-smi", "--query-gpu=name,uuid,driver_version", "--format=csv,noheader",
                                   "-i", os.environ.get("CUDA_VISIBLE_DEVICES", "0").split(",")[0]], text=True).strip()
    protocol = [r for r in results if r["mode"] == "protocol"]
    failures = [r for r in protocol if r["status"] or r["stale_or_later_epoch"] or r["other_mismatch"] or r["guard_changed"]]
    sources = [SOURCE, Path(__file__), ROOT / "src/spec/target/TmaBulkStore.v", ROOT / "src/emit/WgmmaConvPrinter.v"]
    report = {
        "schema": "kcert.h100-tma-bulk-store-litmus/v1", "premise": PREMISE,
        "statement": "reads before reuse (wait_group.read 0 and a barrier), completion at exit (wait_group 0), "
                     "clipping to the tensor map extents",
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "finite observations; the premise stays an explicit hypothesis of the theorems that use it",
        "source_sha256": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
        "library_sha256": hashlib.sha256(library.read_bytes()).hexdigest(),
        "sass_sha256": hashlib.sha256(sass.encode()).hexdigest(),
        "compile_command": identity["compile_command"], "nvcc": identity["nvcc"], "gpu": gpu, "sm_count": sms.value,
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES"), "seed": args.seed, "rounds": args.rounds,
        "map_in_global_memory": args.map_global, "features": features, "row_pitch": args.row_pitch,
        "flag_bits": flag | bits, "stopped_at": stopped,
        "protocol_runs": len(protocol), "protocol_failures": len(failures),
        "protocol_tensor_words_checked": sum(r["tensor_words_checked"] for r in protocol),
        "results": results}
    (args.output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("premise", "features", "row_pitch", "protocol_runs", "protocol_failures",
                                              "protocol_tensor_words_checked", "stopped_at")}))
    assert not failures, f"{len(failures)} protocol runs observed a violation: {failures[:4]}"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, default=ROOT / "outputs/tma-bulk-store-litmus")
    p.add_argument("--nvcc", default="/usr/local/cuda-12.3/bin/nvcc")
    p.add_argument("--rounds", type=int, default=200)
    p.add_argument("--seed", type=int, default=20261115)
    p.add_argument("--diagnostics", action="store_true", help="also run the no-wait control and the no-final-wait mode")
    p.add_argument("--lock", default=None, help="flock file held around the device phase")
    p.add_argument("--map-global", action="store_true",
                   help="pass the map as a pointer to a copy in global memory (as the KDSL kernels do), not a parameter")
    p.add_argument("--case", default=None, help="one case NAME,n0,n1,n2,d1 instead of the built-in cases")
    p.add_argument("--features", default="", type=lambda v: [f for f in v.split(",") if f],
                   help="comma list of v7 features to add: " + ",".join(FEATURES) + " (ring8 needs producer)")
    p.add_argument("--row-pitch", type=int, default=0,
                   help="store boxes at v7's origins y*P + 64*a in rows of P words (1022: #63; 1024: aligned control)")
    p.add_argument("--build-only", action="store_true", help="compile the probe into --output and stop")
    p.add_argument("--prebuilt", type=Path, default=None, help="directory of a --build-only build to run")
    args = p.parse_args()
    if not 1 <= args.rounds <= 100000:
        p.error("rounds must be in [1, 100000]")
    if any(f not in FEATURES for f in args.features):
        p.error(f"--features takes {','.join(FEATURES)}")
    if "ring8" in args.features and "producer" not in args.features:
        p.error("ring8 needs producer")
    if args.row_pitch and not 64 <= args.row_pitch <= 0x7FFF:
        p.error("--row-pitch must be 0 or in [64, 32767]")
    if args.build_only:
        build(args)
    else:
        run(args)
