"""BF16 GEMV through the checked Session intake, guarded FMA, and native launcher."""

import os
from pathlib import Path
import struct
import unittest

from kcert import Session


ROOT = Path(__file__).resolve().parents[2]
CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))
SOURCE = b"""
module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @bfloat_gemv(%a: memref<9xbf16>, %b: memref<3xbf16>, %out: memref<3xf32>,
                        %rows: index, %columns: index) kernel
      attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %three = arith.constant 3 : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %rows step %one {
        %base = arith.muli %row, %three : index
        %sum = scf.for %col = %zero to %columns step %one iter_args(%carry = %initial) -> (f32) {
          %index = arith.addi %base, %col : index
          %av = memref.load %a[%index] : memref<9xbf16>
          %bv = memref.load %b[%col] : memref<3xbf16>
          %x = arith.extf %av : bf16 to f32
          %y = arith.extf %bv : bf16 to f32
          %product = arith.mulf %x, %y : f32
          %next = arith.addf %carry, %product : f32
          scf.yield %next : f32
        }
        memref.store %sum, %out[%row] : memref<3xf32>
      }
      gpu.return
    }
  }
}
"""
CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [{"argument": i, "role": role, "alignment": 16}
                for i, role in enumerate(("input", "input", "output"))],
    "scalars": [{"argument": i, "lower": 0, "upper": 3} for i in (3, 4)],
    "separations": [[0, 2], [1, 2]],
}


def caller():
    # First two rows have ordinary products. The last contains BF16's
    # smallest subnormal and tests the underflow-range fallback.
    matrix = struct.pack("<9H", 0x3F80, 0x4000, 0x4040, 0xBF80, 0x3FC0, 0x0000, 1, 0, 1)
    vector = struct.pack("<3H", 0x3780, 0xBF80, 0x3700)
    return {
        "arguments": [{"allocation": i} for i in range(3)] + [{"integer": 3}, {"integer": 3}],
        "allocations": [
            {"identity": i, "base": 4096 * (i + 1), "virtual_base": 4096 * (i + 1),
             "size": len(data), "live": True, "readable": i != 2, "writable": i == 2, "bytes": list(data)}
            for i, data in enumerate((matrix, vector, bytes(12)))
        ],
    }


@unittest.skipUnless(CORE.is_file(), "requires the native source worker")
class BFloatGemvTests(unittest.TestCase):
    def test_session_admission_and_exact_modeled_refinement(self):
        witness = caller()
        for target in ("a100@v0", "h100@v0"):
            with self.subTest(target=target):
                session = Session(SOURCE, CONTRACT, witness=witness, target=target,
                                  device=f"cuda-arch:{target}", executable=CORE)
                lowered = session.lower("bfloat_gemv", "floating.bf16-dot.fma", at=[4, 1, 3])
                self.assertIn(b"math.fma", lowered.emit_one("bfloat_gemv"))
                self.assertIn(b"bf16 to i16", lowered.emit_one("bfloat_gemv"))
                reference = session.execute(witness, original=True)["allocations"]
                self.assertEqual(struct.unpack("<3I", bytes(reference[2]["bytes"]))[2], 1)
                self.assertEqual(lowered.execute(witness)["allocations"], reference)
                self.assertEqual(lowered.summary()["stages"][0]["policy"], "exact")

    def test_bfloat_gemm_exact_scalar_refinement(self):
        import bfloat_gemm

        witness = bfloat_gemm.caller()
        for target in ("a100@v0", "h100@v0"):
            with self.subTest(target=target):
                original, lowered = bfloat_gemm.make_sessions(witness, target, device=f"cuda-arch:{target}")
                reference = original.execute(witness, original=True)["allocations"]
                self.assertEqual(bfloat_gemm.check_output(reference), bfloat_gemm.EXPECTED)
                self.assertEqual(lowered.execute(witness)["allocations"], reference)


if __name__ == "__main__":
    unittest.main()

