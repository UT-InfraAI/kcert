"""FP8 (f8E4M3FN, f8E5M2) Session intake: storage, exact widening and satfinite narrowing (#1549)."""
from __future__ import annotations

import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from kcert import Rejected, Session

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public/source_core"))
FORMATS = ("f8E4M3FN", "f8E5M2")
SATFINITE = '{kcert.arithmetic = "fp8-satfinite/v1"}'


def _contract(roles: list[str]) -> dict:
    inputs = [i for i, role in enumerate(roles) if role == "input"]
    outputs = [i for i, role in enumerate(roles) if role == "output"]
    return {"schema": "kcert.program-contract/v1",
            "buffers": [{"argument": i, "role": role, "alignment": 16} for i, role in enumerate(roles)],
            "scalars": [], "separations": [[i, o] for i in inputs for o in outputs]}


def _program(source: str, destination: str, body: str) -> str:
    return f"""
module attributes {{kcert.schema = "kcert.program/v1"}} {{
  func.func @pipeline(%in: memref<16x{source}>, %out: memref<16x{destination}>) {{
    func.call @s(%in, %out) {{kcert.stage = "s"}} : (memref<16x{source}>, memref<16x{destination}>) -> ()
    return
  }}
  func.func @s(%in: memref<16x{source}>, %out: memref<16x{destination}>) {{
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {{
      %v = memref.load %in[%i] : memref<16x{source}>
      {body}
      memref.store %y, %out[%i] : memref<16x{destination}>
    }} {{kcert.id = "elem"}}
    return
  }}
}}"""


def _admit(mlir: str, target: str) -> Session:
    return Session(mlir, _contract(["input", "output"]), target=target, executable=EXE)


def _emit(session: Session) -> bytes:
    lowered = session.lower("s", "loop.parallelize", at="elem", grid=1, block=16)
    return lowered.emit_one("s")


@unittest.skipUnless(EXE.exists(), "public source core is not built")
class Fp8IntakeTests(unittest.TestCase):
    def test_storage_copy_admitted_on_both_targets(self):
        for fmt in FORMATS:
            for target in ("a100@v0", "h100@v0"):
                with self.subTest(fmt=fmt, target=target):
                    mlir = _program(fmt, fmt, "").replace("memref.store %y", "memref.store %v")
                    self.assertEqual(_admit(mlir, target).stages()[0].id, "s")

    def test_widening_needs_a_hopper_conversion(self):
        for fmt in FORMATS:
            for destination in ("f32", "f16", "bf16"):
                mlir = _program(fmt, destination, f"%y = arith.extf %v : {fmt} to {destination}")
                with self.subTest(fmt=fmt, destination=destination):
                    session = _admit(mlir, "h100@v0")
                    if destination == "f32":
                        text = _emit(session)
                        self.assertIn(f"cvt.rn.f16x2.{fmt[2:].lower().removesuffix('fn')}x2".encode(), text)
                    with self.assertRaises(Rejected):
                        _admit(mlir, "a100@v0")

    def test_narrowing_is_satfinite_only(self):
        for fmt in FORMATS:
            for source in ("f32", "f16", "bf16"):
                mlir = _program(source, fmt, f"%y = arith.truncf %v {SATFINITE} : {source} to {fmt}")
                with self.subTest(fmt=fmt, source=source):
                    session = _admit(mlir, "h100@v0")
                    if source == "f32":
                        text = _emit(session)
                        self.assertIn(f"cvt.rn.satfinite.{fmt[2:].lower().removesuffix('fn')}x2.f32".encode(), text)
                    with self.assertRaises(Rejected):
                        _admit(mlir, "a100@v0")
                    with self.assertRaises(Rejected):
                        _admit(_program(source, fmt, f"%y = arith.truncf %v : {source} to {fmt}"), "h100@v0")

    def test_fp8_arithmetic_is_rejected(self):
        for fmt in FORMATS:
            with self.subTest(fmt=fmt), self.assertRaises(Rejected):
                _admit(_program(fmt, fmt, f"%y = arith.addf %v, %v : {fmt}"), "h100@v0")

    def test_fp8_literals(self):
        for fmt, literal in (("f8E4M3FN", "448.0"), ("f8E5M2", "57344.0")):
            mlir = _program(fmt, fmt, f"%y = arith.constant {literal} : {fmt}")
            with self.subTest(fmt=fmt):
                _admit(mlir, "a100@v0")
        # f8E4M3FN has no infinity. MLIR itself folds a decimal that rounds past 448
        # to the NaN code 0x7F before kcert sees it, so the program's meaning is NaN;
        # kcert's own decimal parser rejects such literals instead of guessing.
        _admit(_program("f8E4M3FN", "f8E4M3FN", "%y = arith.constant 480.0 : f8E4M3FN"), "a100@v0")
        from kcert._floating_literals import floating_literal_bits
        self.assertEqual(floating_literal_bits("464.0", "f8E4M3FN"), 0x7E)
        with self.assertRaises(ValueError):
            floating_literal_bits("480.0", "f8E4M3FN")


if __name__ == "__main__":
    unittest.main()
