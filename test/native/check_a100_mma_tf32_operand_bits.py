"""Litmus of the operand-bits premise a100_mma_tf32_operand_bits_conformance (spec/target/MmaTf32OperandBits.v;
approved by the user 2026-11-24 for the single-pass TF32 GEMM, contraction.tf32_mma_gemm).

The premise: mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32 reads only bits [31:13] of each A and B operand
register, so a result of an input is a result of the input with the 13 low operand bits cleared.
a100_mma_tf32_operand_bits.cu runs, per tile, the instruction on raw operand words and on the cleared words (same
accumulators) and compares every output bitwise (NaN payloads included). Families: 0 every 32-bit pattern (A, B
and the accumulator); 1 exponents 100..154 with 23 random fraction bits; 2 the printed words w + 0x1000 of
family 1 (what the lean kernel feeds); 3 exponents 0, 1, 254, 255 and 100..154 (subnormals, infinities, NaNs,
the largest magnitudes). Mode 4 is the negative control: the second run flips bit 13 instead, and must differ.

For the premise the mismatch count of modes 0..3 must be 0; mode 4 must report mismatches. These are finite
observations, not a proof of the premise.

usage: CUDA_VISIBLE_DEVICES=1 python3 test/native/check_a100_mma_tf32_operand_bits.py --output DIR
       [--tiles N] [--lock /tmp/kdv-a100-gpu1-timing.lock]
"""
import argparse, contextlib, ctypes, fcntl, hashlib, json, os, shutil, subprocess
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path(__file__).with_name("a100_mma_tf32_operand_bits.cu")
FAMILIES = {0: "every bit pattern", 1: "exponents 100..154, random fraction", 2: "printed words w + 0x1000 of family 1",
            3: "exponents 0, 1, 254, 255, 100..154", 4: "negative control: bit 13 flipped"}


@contextlib.contextmanager
def gpu_lock(path):
    if path is None:
        yield
        return
    with open(path, "a+") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(handle, fcntl.LOCK_UN)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--tiles", type=int, default=1 << 26, help="tiles per family (128 outputs each)")
    p.add_argument("--seed", type=int, default=20261124)
    p.add_argument("--device", type=int, default=0)
    p.add_argument("--lock", default=None)
    p.add_argument("--nvcc", default=os.environ.get("KCERT_NVCC") or shutil.which("nvcc") or "/usr/local/cuda/bin/nvcc")
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=True)
    library = a.output / "litmus.so"
    command = [a.nvcc, "-std=c++17", "-O2", "-arch=sm_80", "-shared", "-Xcompiler", "-fPIC", str(SOURCE), "-o", str(library)]
    subprocess.run(command, check=True)
    sass = subprocess.check_output([str(Path(a.nvcc).with_name("cuobjdump")), "--dump-sass", str(library)], text=True)
    assert sass.count("HMMA.1688.F32.TF32") >= 2, "TF32 MMA native instruction missing"
    (a.output / "litmus.sass").write_text(sass)
    lib = ctypes.CDLL(str(library.resolve()))
    lib.kdsl_operand_bits_litmus.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64, ctypes.c_int, ctypes.c_int,
                                             ctypes.POINTER(ctypes.c_ulonglong), ctypes.POINTER(ctypes.c_ulonglong),
                                             ctypes.POINTER(ctypes.c_uint32)]
    results, chunk = {}, 1 << 24
    for mode in sorted(FAMILIES):
        total, nans, first = 0, 0, None
        tiles = a.tiles if mode < 4 else min(a.tiles, 1 << 20)
        for start in range(0, tiles, chunk):
            count = min(chunk, tiles - start)
            m, n, f = ctypes.c_ulonglong(), ctypes.c_ulonglong(), (ctypes.c_uint32 * 7)()
            with gpu_lock(a.lock):
                status = lib.kdsl_operand_bits_litmus(a.seed + 1000003 * mode, start, count, mode, a.device,
                                                      ctypes.byref(m), ctypes.byref(n), f)
            assert status == 0, f"CUDA status {status}"
            if m.value and first is None:
                first = {"tile": f[1] | (f[2] << 32), "lane": f[3], "register": f[4],
                         "raw_output": f"{f[5]:08x}", "second_output": f"{f[6]:08x}"}
            total += m.value
            nans += n.value
        results[str(mode)] = {"family": FAMILIES[mode], "tiles": tiles, "outputs": tiles * 128,
                              "mismatches": total, "nan_outputs": nans, "first_mismatch": first}
        print(json.dumps({"mode": mode, **results[str(mode)]}), flush=True)
    passed = all(results[str(m)]["mismatches"] == 0 for m in range(4)) and results["4"]["mismatches"] > 0
    smi = subprocess.check_output(["nvidia-smi", "--query-gpu=name,uuid,driver_version", "--format=csv,noheader",
                                   "-i", os.environ.get("CUDA_VISIBLE_DEVICES", "0").split(",")[0]], text=True).strip()
    report = {"schema": "kcert.a100-mma-tf32-operand-bits/v1", "premise": "a100_mma_tf32_operand_bits_conformance",
              "instruction": "mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32",
              "created_utc": datetime.now(timezone.utc).isoformat(), "seed": a.seed, "gpu": smi,
              "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES"), "compile_command": command,
              "nvcc": subprocess.check_output([a.nvcc, "--version"], text=True),
              "source_sha256": {str(q.relative_to(ROOT)): hashlib.sha256(q.read_bytes()).hexdigest() for q in (SOURCE, Path(__file__))},
              "sass_sha256": hashlib.sha256(sass.encode()).hexdigest(), "results": results, "passed": passed}
    (a.output / "operand_bits.json").write_text(json.dumps(report, indent=1) + "\n")
    print("PASS" if passed else "FAIL")
    raise SystemExit(0 if passed else 1)


if __name__ == "__main__":
    main()
