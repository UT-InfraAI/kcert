"""A100 FP8-weight software dequant through kcert.Session (#1549).

sm_80 has no FP8 conversion instructions, so the kernel decodes each stored byte
with integer operations exactly as spec/numerics/Fp8SoftwareDecode.v proves
(E4M3FN: bits << 20 times 2^120 with the 0x7f NaN selected; E5M2: bits << 8 as
FP16, widened), then multiplies by the per-block FP32 scale. The GPU output must
equal the source oracle bit for bit up to NaN payloads, and the decoded values must match an
independent decoder for every one of the 256 codes.
"""
from __future__ import annotations

import math
from pathlib import Path
import random
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from bench.common import target as bench_target
from kcert import Session
import test_gpu_conformance as conformance

COUNT, BLOCK = 512, 32
BLOCKS = COUNT // BLOCK

DECODE = {
    "f8E4M3FN": """
      %b = arith.bitcast %v : f8E4M3FN to i8
      %u = arith.extui %b : i8 to i32
      %sb = arith.andi %u, %m80 : i32
      %sh = arith.shli %sb, %c24 : i32
      %mag = arith.andi %u, %m7f : i32
      %mh = arith.shli %mag, %c20 : i32
      %bits = arith.ori %sh, %mh : i32
      %f = arith.bitcast %bits : i32 to f32
      %d = arith.mulf %f, %p120 : f32
      %isnan = arith.cmpi eq, %mag, %m7f : i32
      %dn = arith.select %isnan, %nan, %d : f32""",
    "f8E5M2": """
      %b = arith.bitcast %v : f8E5M2 to i8
      %u = arith.extui %b : i8 to i16
      %hb = arith.shli %u, %c8 : i16
      %h = arith.bitcast %hb : i16 to f16
      %dn = arith.extf %h : f16 to f32""",
}


def program(fmt: str) -> str:
    w, s, o = f"memref<{COUNT}x{fmt}>", f"memref<{BLOCKS}xf32>", f"memref<{COUNT}xf32>"
    return f"""
module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%w: {w}, %s: {s}, %out: {o}) {{
    func.call @dequant(%w, %s, %out) {{kcert.stage = "dequant"}} : ({w}, {s}, {o}) -> ()
    return
  }}
  func.func @dequant(%w: {w}, %s: {s}, %out: {o}) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %cb = arith.constant {BLOCK} : index
    %cn = arith.constant {COUNT} : index
    %m80 = arith.constant 128 : i32
    %m7f = arith.constant 127 : i32
    %c24 = arith.constant 24 : i32
    %c20 = arith.constant 20 : i32
    %c8 = arith.constant 8 : i16
    %p120 = arith.constant 0x7B800000 : f32
    %nan = arith.constant 0x7FC00000 : f32
    scf.for %i = %c0 to %cn step %c1 {{
      %v = memref.load %w[%i] : {w}
{DECODE[fmt]}
      %k = arith.divui %i, %cb : index
      %sc = memref.load %s[%k] : {s}
      %y = arith.mulf %dn, %sc : f32
      memref.store %y, %out[%i] : {o}
    }} {{kcert.id = "elem"}}
    return
  }}
}}"""


def contract() -> dict:
    return {"schema": "kcert.program-contract/v1",
            "buffers": [{"argument": 0, "role": "input", "alignment": 16},
                        {"argument": 1, "role": "input", "alignment": 16},
                        {"argument": 2, "role": "output", "alignment": 16}],
            "scalars": [], "separations": [[0, 2], [1, 2]]}


def allocation(identity: int, payload: bytes, writable: bool) -> dict:
    base = 4096 * (identity + 1) * 16
    return {"identity": identity, "base": base, "virtual_base": base, "size": len(payload), "live": True,
            "readable": True, "writable": writable, "bytes": list(payload)}


def caller(weights: bytes, scales: list[float]) -> dict:
    return {"arguments": [{"allocation": 0}, {"allocation": 1}, {"allocation": 2}],
            "allocations": [allocation(0, weights, False), allocation(1, struct.pack(f"<{BLOCKS}f", *scales), False),
                            allocation(2, bytes(4 * COUNT), True)]}


def reference_decode(fmt: str, raw: int) -> float:
    """Independent FP8 decoder (OCP FP8 formats), not derived from the kernel."""
    mantissa_bits, bias = (3, 7) if fmt == "f8E4M3FN" else (2, 15)
    sign = -1.0 if raw & 0x80 else 1.0
    exponent = (raw & 0x7F) >> mantissa_bits
    mantissa = raw & ((1 << mantissa_bits) - 1)
    top = (1 << (7 - mantissa_bits)) - 1
    if fmt == "f8E4M3FN" and raw & 0x7F == 0x7F:
        return math.nan
    if fmt == "f8E5M2" and exponent == top:
        return math.nan if mantissa else sign * math.inf
    if exponent == 0:
        return sign * mantissa * 2.0 ** (1 - bias - mantissa_bits)
    return sign * (1 + mantissa / (1 << mantissa_bits)) * 2.0 ** (exponent - bias)


def f32(value: float) -> float:
    return struct.unpack("<f", struct.pack("<f", value))[0]


class Fp8DequantGpuTests(unittest.TestCase):
    _device_ordinal = None
    _pins_path = conformance.GpuConformanceTests._pins_path
    _run_session_on_gpu = conformance.GpuConformanceTests._run_session_on_gpu

    @classmethod
    def setUpClass(cls) -> None:
        # Reuse the conformance device probe (skips without a matching GPU).
        conformance.GpuConformanceTests.setUpClass.__func__(cls)

    def _check(self, fmt: str) -> None:
        rng = random.Random(1549)
        # Every code twice (in shuffled order) so each block mixes codes, plus random scales.
        codes = list(range(256)) * (COUNT // 256)
        rng.shuffle(codes)
        scales = [f32(rng.choice((1.0, 0.5, 3.0, 2.0 ** -20, 1000.0)) * rng.uniform(0.5, 2.0)) for _ in range(BLOCKS)]
        call = caller(bytes(codes), scales)
        session = Session(program(fmt), contract(), target=bench_target.PROFILE)
        lowered = session.lower("dequant", "loop.parallelize", at="elem", grid=COUNT // 128, block=128)
        oracle = session.execute(call, original=True)["allocations"]
        gpu = self._run_session_on_gpu(lowered, call)
        values = struct.unpack(f"<{COUNT}f", bytes(gpu[2]["bytes"]))
        # Bit-exact against the source oracle; NaN payloads are not observed
        # (the oracle's canonical NaN is 0x7FC00000, sm_80 multiplies give 0x7FFFFFFF).
        for index, (actual, ideal) in enumerate(zip(struct.iter_unpack("<I", bytes(gpu[2]["bytes"])),
                                                     struct.iter_unpack("<I", bytes(oracle[2]["bytes"])))):
            if math.isnan(values[index]):
                self.assertTrue(ideal[0] & 0x7F800000 == 0x7F800000 and ideal[0] & 0x7FFFFF, (index, hex(ideal[0])))
            else:
                self.assertEqual(actual, ideal, index)
        for index, (code, value) in enumerate(zip(codes, values)):
            expected = f32(reference_decode(fmt, code) * scales[index // BLOCK]) \
                if not math.isnan(reference_decode(fmt, code)) else math.nan
            with self.subTest(code=hex(code), index=index):
                if math.isnan(expected):
                    self.assertTrue(math.isnan(value))
                else:
                    self.assertEqual(value, expected)

    def test_e4m3fn_dequant(self):
        self._check("f8E4M3FN")

    def test_e5m2_dequant(self):
        self._check("f8E5M2")


if __name__ == "__main__":
    unittest.main()
