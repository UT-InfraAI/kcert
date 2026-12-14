"""Litmus probe of the grid-barrier premise a100_grid_barrier_conformance (a100@v0, profile a100-grid-barrier/v1;
adopted 2026-11-17). The premise is P1 of study/compiler_requests/rnn-persistent/REQUEST.md, formalized in
spec/target/GridBarrier.v.

a100_grid_barrier.cu runs, in one cooperative launch of n blocks, `rounds` rounds of: every thread stores its words
of buffer g % 2; the P1 grid-barrier sequence (bar.sync; thread 0: atom.add.release.gpu of 0x80000001 - n from block
0 and 1 from the others on a launch-private zeroed counter in its own allocation, ld.acquire.gpu spin on bit 31 of
(v xor old); bar.sync); every block loads every word of every block of buffer g % 2. Round g + 2 overwrites buffer
g % 2 after barrier g + 1. For the premise (mode 0) the mismatch count must be 0 and the final counter must be
(rounds mod 2) * 2^31 (the counter is periodic). Mode 1 (bar.sync only) is the negative control: it must report
mismatches, which shows the probe sees a missing grid synchronization. Mode 2 (relaxed atomics, no release /
acquire) is reported, not asserted. Mode 3 runs the exact asm string the compiler prints
(emit/GridBarrierPrinter.v, grid_barrier_asm; only CUDA's escaping changes: '%' -> '%%', '$0' -> '%0') and is
asserted exactly like mode 0.

These are finite observations, not a proof of the premise. Run it through the GPU lock wrapper:
  gpurun_whole.sh <gpu> <compiler> test/native/check_a100_grid_barrier.py --out <report.json>

--target gh200 probes the same sequence on a GH200 (h100@v0, 132 SMs) for the proposed premise
h100_grid_barrier_conformance (profile h100-grid-barrier/v1, study/compiler_requests/rnn-persistent/GH200.md):
built for sm_90a, with the grid sizes at one and two blocks per SM of 132 SMs added to the cases.
"""
import argparse, ctypes, json, os, shutil, subprocess, sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_name("a100_grid_barrier.cu")
TARGETS = {
    "a100": {"premise": "a100_grid_barrier_conformance", "profile": "a100-grid-barrier/v1", "arch": "sm_80"},
    "gh200": {"premise": "h100_grid_barrier_conformance", "profile": "h100-grid-barrier/v1", "arch": "sm_90a"},
}
DEFAULT_NVCC = os.environ.get("KCERT_NVCC") or shutil.which("nvcc") or "/usr/local/cuda/bin/nvcc"
# (blocks, threads, rounds, words per block)
CASES = [(1, 256, 20000, 64), (2, 256, 20000, 64), (64, 256, 20000, 64), (108, 256, 20000, 64),
         (128, 256, 20000, 64), (216, 256, 20000, 64), (128, 1024, 5000, 1024), (432, 128, 5000, 16)]
# GH200 (132 SMs): one and two blocks per SM, a full-SM 1024-thread grid, and four 128-thread blocks per SM.
GH200_CASES = [(132, 256, 20000, 64), (264, 256, 20000, 64), (132, 1024, 5000, 1024), (528, 128, 5000, 16)]
SASS_MARKERS = ("ATOMG.E.ADD.STRONG.GPU", "LDG.E.STRONG.GPU", "CCTL.IVALL", "MEMBAR")


PRINTED = ROOT / "test" / "ir" / "GridBarrierRegression.v"  # proved equal to the printer's text


def printed_asm():
    """The string literal pieces of Definition grid_barrier_asm in test/ir/GridBarrierRegression.v, concatenated."""
    import re
    text = PRINTED.read_text()
    body = text[text.index("Definition grid_barrier_asm :="):]
    body = body[:body.index('".\n') + 2]
    return "".join(piece.replace('""', '"') for piece in re.findall(r'"((?:[^"]|"")*)"', body))


def write_printed_header(out):
    asm = printed_asm()
    cuda = asm.replace("%", "%%").replace("$0", "%0")
    (out / "grid_barrier_printed.h").write_text(
        "__device__ __forceinline__ void printed_grid_barrier(unsigned* ctr) {\n"
        "  asm volatile(" + json.dumps(cuda) + " :: \"l\"(ctr) : \"memory\");\n}\n")
    return asm


def build(nvcc, out, arch):
    out.mkdir(parents=True, exist_ok=True)
    write_printed_header(out)
    lib = out / "grid_litmus.so"
    subprocess.run([nvcc, "-std=c++17", "-O2", "-arch=" + arch, "-shared", "-Xcompiler", "-fPIC", "-I", str(out),
                    str(SOURCE), "-o", str(lib)], check=True)
    sass = subprocess.check_output([str(Path(nvcc).with_name("cuobjdump")), "--dump-sass", str(lib)], text=True)
    (out / "grid_litmus.sass").write_text(sass)
    return lib, {m: (m in sass) for m in SASS_MARKERS}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--nvcc", default=os.environ.get("RNN_PROTO_NVCC", DEFAULT_NVCC))
    parser.add_argument("--build-dir", type=Path,
                        default=Path(os.environ.get("TMPDIR", "/tmp")) / "kdsl_grid_litmus")
    parser.add_argument("--repeats", type=int, default=6)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--target", choices=sorted(TARGETS), default="a100")
    args = parser.parse_args()
    target = TARGETS[args.target]
    cases = CASES + (GH200_CASES if args.target == "gh200" else [])
    lib_path, markers = build(args.nvcc, args.build_dir, target["arch"])
    lib = ctypes.CDLL(str(lib_path))
    lib.run_grid_litmus.restype = ctypes.c_int
    runs, failures, iterations = [], [], 0
    for mode in (0, 1, 2, 3):
        for blocks, threads, rounds, words in cases:
            repeats = args.repeats if mode in (0, 3) else 1
            for r in range(repeats):
                mism, ctr, resident = ctypes.c_ulonglong(0), ctypes.c_uint(0), ctypes.c_int(0)
                status = lib.run_grid_litmus(blocks, threads, rounds, words, mode, ctypes.byref(mism),
                                             ctypes.byref(ctr), ctypes.byref(resident))
                run = {"mode": mode, "blocks": blocks, "threads": threads, "rounds": rounds, "words": words,
                       "repeat": r, "status": status, "resident_limit": resident.value,
                       "mismatches": mism.value, "final_counter": ctr.value}
                runs.append(run)
                if mode in (0, 3):
                    if status == 0:
                        iterations += rounds
                        expected = (rounds % 2) << 31
                        if mism.value or ctr.value != expected:
                            failures.append(run)
                    elif blocks <= resident.value:
                        failures.append(run)
                print(json.dumps(run), flush=True)
    control = [r for r in runs if r["mode"] == 1 and r["status"] == 0 and r["blocks"] > 1]
    control_detects = any(r["mismatches"] > 0 for r in control)
    report = {"premise": target["premise"], "profile": target["profile"], "target": args.target,
              "arch": target["arch"], "date": datetime.now(timezone.utc).isoformat(),
              "nvcc": args.nvcc, "sass_markers": markers, "premise_rounds": iterations,
              "printed_asm": printed_asm(), "printed_rounds": sum(r["rounds"] for r in runs if r["mode"] == 3 and r["status"] == 0),
              "premise_failures": failures, "negative_control_detects": control_detects,
              "passed": not failures and control_detects, "runs": runs}
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=1))
    print(json.dumps({k: report[k] for k in ("premise", "sass_markers", "premise_rounds", "negative_control_detects",
                                             "passed")}))
    print("failures:", len(failures))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
