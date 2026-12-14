#!/usr/bin/env python3
"""CPU conformance suite for kcert.Session across admission, passes, replay, policies, and formats."""
from __future__ import annotations

import copy
import json
import math
from pathlib import Path
import struct
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.common.fp32_fixtures.fp32_approx_fixtures import (
    EXP_EDGE,
    DIV_EDGE_DIVISORS,
    DIV_EDGE_NUMERATORS,
    div_trace,
    exp_trace,
    is_nan,
)
from bench.common.fp32_fixtures.fp32_hw_approx_fixtures import (
    ONE as HW_ONE,
    div_reference as hw_div_reference,
    exp_reference as hw_exp_reference,
    log_reference as hw_log_reference,
)
from bench.common.fp32_fixtures.fp32_log_fixtures import log_trace
from kcert import Session
from kcert.contract import normalize_program_contract, synthesize_witness
from kcert.diagnostics import Rejected
from kcert.launch import prepare_launch_plan


def _integer_fp32_bits(value: int) -> int:
    """Round an exact integer to IEEE-754 binary32 with ties-to-even."""
    sign = 0x80000000 if value < 0 else 0
    magnitude = abs(value)
    if magnitude == 0:
        return 0
    exponent = magnitude.bit_length() - 1
    discarded = max(0, exponent - 23)
    significand = magnitude >> discarded
    if discarded:
        remainder = magnitude - (significand << discarded)
        halfway = 1 << (discarded - 1)
        if remainder > halfway or (remainder == halfway and (significand & 1)):
            significand += 1
    if significand == (1 << 24):
        significand >>= 1
        exponent += 1
    if exponent < 23:
        significand <<= 23 - exponent
    return sign | ((exponent + 127) << 23) | (significand & 0x7FFFFF)


def _half_bits(value: float) -> int:
    if math.isnan(value):
        return 0x7E00
    try:
        return int.from_bytes(struct.pack("<e", float(value)), "little")
    except OverflowError:
        return 0xFC00 if value < 0 else 0x7C00


def _make_1d_caller(words_by_buf: list[list[int] | None], count: int, width_bytes: int = 4) -> dict:
    allocations = []
    arguments = []
    for idx, words in enumerate(words_by_buf):
        capacity = len(words) if words is not None else len(words_by_buf[0])
        if words is None:
            payload = bytes([0xA5]) * (capacity * width_bytes)
        else:
            fmt = {1: "B", 2: "H", 4: "I", 8: "Q"}[width_bytes]
            payload = struct.pack(f"<{capacity}{fmt}", *words)
        guard = [0xD0 + idx] * 16
        allocations.append(
            {
                "identity": idx,
                "base": (idx + 1) << 36,
                "virtual_base": (idx + 1) << 36,
                "size": len(payload) + len(guard),
                "live": True,
                "readable": words is not None,
                "writable": words is None,
                "bytes": list(payload) + guard,
            }
        )
        arguments.append({"allocation": idx, "offset": 0, "extent": capacity, "stride": 1})
    arguments.append({"integer": count})
    return {"arguments": arguments, "allocations": allocations}


class SessionConformanceTests(unittest.TestCase):
    def test_admit_lower_emit_replay_and_contract_helpers(self):
        pkg = ROOT / "bench/micro/compiler_m2/increment"
        source = (pkg / "source.mlir").read_bytes()
        contract = json.loads((pkg / "contract.json").read_text(encoding="utf-8"))
        witness = json.loads((pkg / "witness.json").read_text(encoding="utf-8"))

        s0 = Session(source, contract, witness=witness, target="a100@v0", device="conformance-cpu")
        self.assertTrue(s0.validate_caller(witness))
        self.assertEqual(s0.generation, 0)

        # Contract normalization & witness synthesis helpers
        norm_contract = normalize_program_contract(
            {
                "schema": "kcert.program-contract/v1",
                "buffers": [
                    {"argument": 0, "role": "input", "alignment": 4},
                    {"argument": 1, "role": "output", "alignment": 4},
                ],
                "scalars": [{"argument": 2, "lower": 0, "upper": 4}],
                "separations": [[0, 1]],
            },
            s0._program["public_params"],
        )
        synth_w = synthesize_witness(s0._program, norm_contract)
        self.assertTrue(s0.validate_caller(synth_w))

        with self.assertRaises(Rejected) as bad_schema:
            normalize_program_contract({"schema": "kcert.unknown/v0"}, [])
        self.assertEqual(bad_schema.exception.code, "invalid_contract")

        # Rejected pass leaves s0 untouched
        with self.assertRaises(Rejected) as rej:
            s0.lower("increment", "integer.multiply.swap", at=[3, 1])
        self.assertEqual(rej.exception.code, "premise_missing")
        self.assertEqual(s0.generation, 0)

        # Multi-pass lowering, emission, replay, build, and modeled execution
        s1 = s0.lower("increment", "integer.add.swap", at=[3, 1])
        s2 = s1.lower("increment", "loop.parallelize", at=[3], grid=2, block=8)
        s3 = s2.lower("increment", "loop.vectorize", at=[10], width=4)
        emission = s3.emit_one("increment")
        self.assertIn(b"gpu.thread_id", emission)
        self.assertIn(b"vector.load", emission)

        recipe = s3.recipe()
        replayed = Session.replay(source, contract, recipe, witness=witness, device="conformance-cpu")
        self.assertEqual(replayed.candidate_identity, s3.candidate_identity)
        self.assertEqual(replayed.emit_one("increment"), emission)

        for n in range(5):
            caller = copy.deepcopy(witness)
            caller["arguments"][2]["integer"] = n
            obs = s3.execute(caller)
            ref = s0.execute(caller, original=True)
            self.assertEqual(obs["allocations"], ref["allocations"])

        with tempfile.TemporaryDirectory() as tmp:
            build_receipt = s3.build(Path(tmp) / "inc_build")
            plan = prepare_launch_plan(build_receipt.manifest_path)
            self.assertEqual(len(plan.stages), 1)
            self.assertEqual(plan.stages[0].grid, (2, 1, 1))
            self.assertEqual(plan.stages[0].block, (8, 1, 1))

    def test_numerical_policies_and_fma_emission(self):
        # F32 and F16 explicit FMA emission under exact policy
        for fmt, expected_insn in (
            ("f32", b'"math.fma"'),
            ("f16", b"llvm.nvvm.fma.rn.f16"),
        ):
            with self.subTest(fmt=fmt):
                elem_bytes = 4 if fmt == "f32" else 2
                src = f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @fma_kernel(%a: memref<8x{fmt}>, %b: memref<8x{fmt}>, %c: memref<8x{fmt}>, %out: memref<8x{fmt}>, %n: index) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      scf.for %i = %c0 to %n step %c1 {{
        %va = memref.load %a[%i] : memref<8x{fmt}>
        %vb = memref.load %b[%i] : memref<8x{fmt}>
        %vc = memref.load %c[%i] : memref<8x{fmt}>
        %res = math.fma %va, %vb, %vc : {fmt}
        memref.store %res, %out[%i] : memref<8x{fmt}>
      }}
      gpu.return
    }}
  }}
}}"""
                contract = {
                    "schema": "kcert.program-contract/v1",
                    "buffers": [
                        {"argument": 0, "role": "input", "alignment": elem_bytes},
                        {"argument": 1, "role": "input", "alignment": elem_bytes},
                        {"argument": 2, "role": "input", "alignment": elem_bytes},
                        {"argument": 3, "role": "output", "alignment": elem_bytes},
                    ],
                    "scalars": [{"argument": 4, "lower": 0, "upper": 8}],
                    "separations": [[0, 3], [1, 3], [2, 3]],
                }
                s0 = Session(src, contract, target="a100@v0")
                s1 = s0.lower("fma_kernel", "loop.parallelize", grid=1, block=4)
                emitted = s1.emit_one("fma_kernel")
                self.assertIn(expected_insn, emitted)

        # Policy gate: default allowed_policies=("exact",) rejects a100-tf32-mma/v1
        f32_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<16xf32>, %out: memref<16xf32>) {
            %c16 = arith.constant 16 : index
            func.call @work(%x, %out, %c16) {kcert.stage = "work"} : (memref<16xf32>, memref<16xf32>, index) -> ()
            return
          }
          func.func @work(%a: memref<16xf32>, %b: memref<16xf32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<16xf32>
              memref.store %v, %b[%i] : memref<16xf32>
            }
            return
          }
        }
        """
        contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [{"argument": 0, "role": "input"}, {"argument": 1, "role": "output"}],
            "scalars": [],
            "separations": [[0, 1]],
        }
        s_strict = Session(f32_mlir, contract, target="a100@v0")
        with self.assertRaises(Rejected) as ctx:
            s_strict.lower("work", "loop.parallelize", grid=1, block=16, policy="a100-tf32-mma/v1")
        self.assertEqual(ctx.exception.code, "policy_not_allowed")

        s_budget = Session(
            f32_mlir, contract, target="a100@v0", allowed_policies=("exact", "a100-tf32-mma/v1")
        )
        s_low = s_budget.lower("work", "loop.parallelize", grid=1, block=16, policy="a100-tf32-mma/v1")
        summary = s_low.summary()
        self.assertEqual(summary["public_relation"], "mixed-budget/v1")
        self.assertEqual(summary["stages"][0]["policy"], "a100-tf32-mma/v1")
        self.assertIn("a100_mma_tf32_numerical_conformance", summary["device_premises"])

    def test_constant_shifts(self):
        def make_shift(kind: str, width: int, amount: int) -> tuple[str, dict, dict]:
            opcode = {"nibble": "shrui", "sign": "shrsi", "left": "shli"}[kind]
            mask = 1 if kind == "sign" else 15
            src = f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @shift_probe(%input: memref<4xi{width}>, %output: memref<4xi{width}>, %n: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %amount = arith.constant {amount} : i{width}
      %mask = arith.constant {mask} : i{width}
      scf.for %i = %zero to %n step %one {{
        %x = memref.load %input[%i] : memref<4xi{width}>
        %shifted = arith.{opcode} %x, %amount : i{width}
        %value = arith.andi %shifted, %mask : i{width}
        memref.store %value, %output[%i] : memref<4xi{width}>
      }}
      gpu.return
    }}
  }}
}}"""
            size = width // 8
            contract = {
                "schema": "kcert.program-contract/v1",
                "buffers": [
                    {"argument": 0, "role": "input", "alignment": size},
                    {"argument": 1, "role": "output", "alignment": size},
                ],
                "scalars": [{"argument": 2, "lower": 0, "upper": 4}],
                "separations": [[0, 1]],
            }
            words = [0, (1 << (width - 1)) - 1, (1 << (width - 1)) + 1, (1 << width) - 1]
            caller = _make_1d_caller([words, None], 4, width_bytes=size)
            return src, contract, caller

        # Capability discoverable
        s_probe = Session(*make_shift("nibble", 32, 4)[:2], target="a100@v0")
        rule_names = {r["name"] for r in s_probe.registry()["admission"]["rules"]}
        self.assertIn("integer.constant-shift", rule_names)

        for kind in ("nibble", "sign", "left"):
            for width in (8, 16, 32, 64):
                amount = width - 1 if kind == "sign" else 1 if kind == "left" else 4
                src, contract, witness = make_shift(kind, width, amount)
                with self.subTest(kind=kind, width=width):
                    s0 = Session(src, contract, witness=witness, target="a100@v0")
                    s1 = s0.lower("shift_probe", "loop.parallelize", grid=1, block=4)
                    emitted = s1.emit_one("shift_probe")
                    replayed = Session.replay(src, contract, s1.recipe(), witness=witness)
                    self.assertEqual(replayed.emit_one("shift_probe"), emitted)

                    size = width // 8
                    for n in (0, 1, 4):
                        caller = copy.deepcopy(witness)
                        caller["arguments"][2]["integer"] = n
                        obs = s1.execute(caller)
                        expected_out = list(caller["allocations"][1]["bytes"])
                        for i in range(n):
                            x = int.from_bytes(bytes(caller["allocations"][0]["bytes"][i * size : (i + 1) * size]), "little")
                            if kind == "sign" and x >= (1 << (width - 1)):
                                x -= 1 << width
                            val = ((x << amount) if kind == "left" else (x >> amount)) & (1 if kind == "sign" else 15)
                            expected_out[i * size : (i + 1) * size] = list(val.to_bytes(size, "little"))
                        self.assertEqual(obs["allocations"][1]["bytes"], expected_out)

        # Zero shift accepted
        src0, c0, w0 = make_shift("nibble", 32, 0)
        Session(src0, c0, witness=w0, target="a100@v0")

        # Oversized / negative / variable shift rejected
        for bad_amt in (32, 33, -1):
            src_bad, c_bad, w_bad = make_shift("nibble", 32, bad_amt)
            with self.assertRaises(Rejected):
                Session(src_bad, c_bad, witness=w_bad, target="a100@v0")
        src_var, c_var, w_var = make_shift("nibble", 32, 4)
        src_var = src_var.replace(
            "%amount = arith.constant 4 : i32",
            "%amount = memref.load %input[%zero] : memref<4xi32>",
        )
        with self.assertRaises(Rejected):
            Session(src_var, c_var, witness=w_var, target="a100@v0")

    def test_integer_to_float(self):
        for kind in ("direct", "offset"):
            for signed in (False, True):
                for width in (32, 64):
                    maximum = (1 << width) - 1
                    words = [0, 1, (1 << (width - 1)) - 1, 1 << (width - 1), maximum]
                    words += [16777215, 16777216, 16777217, 16777219, (-16777217) & maximum]
                    if width == 64:
                        midpoint = (1 << 62) + (1 << 38)
                        words += [midpoint - 1, midpoint, midpoint + 1]
                    count = len(words)
                    prefix = f"%offset = arith.constant 1 : i{width}" if kind == "offset" else ""
                    add = f"%adjusted = arith.addi %x, %offset : i{width}" if kind == "offset" else ""
                    operand = "%adjusted" if kind == "offset" else "%x"
                    opcode = "sitofp" if signed else "uitofp"
                    src = f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @convert_probe(%input: memref<{count}xi{width}>, %output: memref<{count}xf32>, %n: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      {prefix}
      scf.for %i = %zero to %n step %one {{
        %x = memref.load %input[%i] : memref<{count}xi{width}>
        {add}
        %value = arith.{opcode} {operand} : i{width} to f32
        memref.store %value, %output[%i] : memref<{count}xf32>
      }}
      gpu.return
    }}
  }}
}}"""
                    size = width // 8
                    contract = {
                        "schema": "kcert.program-contract/v1",
                        "buffers": [
                            {"argument": 0, "role": "input", "alignment": size},
                            {"argument": 1, "role": "output", "alignment": 4},
                        ],
                        "scalars": [{"argument": 2, "lower": 0, "upper": count}],
                        "separations": [[0, 1]],
                    }
                    witness = _make_1d_caller([words, None], count, width_bytes=size)
                    # Output allocation needs count * 4 bytes (for i64 -> f32 it is smaller than i64, ok)
                    with self.subTest(kind=kind, signed=signed, width=width):
                        s0 = Session(src, contract, witness=witness, target="a100@v0")
                        s1 = s0.lower("convert_probe", "integer.add.swap", at=[3, 1]) if kind == "offset" else s0
                        emitted = s1.emit_one("convert_probe")
                        replayed = Session.replay(src, contract, s1.recipe(), witness=witness)
                        self.assertEqual(replayed.emit_one("convert_probe"), emitted)

                        for n in (0, 1, count):
                            caller = copy.deepcopy(witness)
                            caller["arguments"][2]["integer"] = n
                            obs = s1.execute(caller)
                            self.assertEqual(obs["allocations"], s0.execute(caller, original=True)["allocations"])
                            out_bytes = obs["allocations"][1]["bytes"]
                            for i in range(n):
                                val = int.from_bytes(bytes(caller["allocations"][0]["bytes"][i * size : (i + 1) * size]), "little")
                                if kind == "offset":
                                    val = (val + 1) % (1 << width)
                                if signed and val >= (1 << (width - 1)):
                                    val -= 1 << width
                                got_word = int.from_bytes(bytes(out_bytes[i * 4 : (i + 1) * 4]), "little")
                                self.assertEqual(got_word, _integer_fp32_bits(val))

    def test_fp16_storage_arithmetic_and_conversion(self):
        left = [0, 0x8000, 1, 0x03FF, 0x0400, 0x3C00, 0xBC00, 0x7BFF, 0xFBFF, 0x7C00, 0xFC00, 0x7E19, 0x7D01, 0xFE45, 0x3555, 0xB555]
        right = [0x8000, 0x8000, 1, 1, 0x3800, 0x3C00, 0x3C00, 0x4000, 0x4000, 0xFC00, 0x7C00, 0x3C00, 0, 0x7E01, 0x3555, 0x3555]
        count = len(left)
        convert_vals = [-32768, -15, -1, 0, 1, 15, 2049, 2051, 65504, 65519, 65520, 65521, 131040, -65520, 2147483647, -2147483648]

        for kind in ("transport", "add", "mul", "convert"):
            input_type = "i32" if kind == "convert" else "f16"
            if kind == "convert":
                operation = "%value = arith.sitofp %x : i32 to f16"
                in_bytes = struct.pack("<16i", *convert_vals)
            elif kind == "transport":
                operation = ""
                in_bytes = struct.pack("<16H", *left)
            else:
                operation = f"%y = memref.load %right[%i] : memref<{count}xf16>\n        %value = arith.{kind}f %x, %y : f16"
                in_bytes = struct.pack("<16H", *left)
            val_ssa = "%x" if kind == "transport" else "%value"
            src = f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @half_probe(%left: memref<{count}x{input_type}>, %right: memref<{count}xf16>, %out: memref<{count}xf16>, %n: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      scf.for %i = %zero to %n step %one {{
        %x = memref.load %left[%i] : memref<{count}x{input_type}>
        {operation}
        memref.store {val_ssa}, %out[%i] : memref<{count}xf16>
      }}
      gpu.return
    }}
  }}
}}"""
            contract = {
                "schema": "kcert.program-contract/v1",
                "buffers": [
                    {"argument": 0, "role": "input", "alignment": 4 if kind == "convert" else 2},
                    {"argument": 1, "role": "input", "alignment": 2},
                    {"argument": 2, "role": "output", "alignment": 2},
                ],
                "scalars": [{"argument": 3, "lower": 0, "upper": count}],
                "separations": [[0, 2], [1, 2]],
            }
            buffers_bytes = (
                in_bytes + bytes([0xD0]) * 8,
                struct.pack("<16H", *right) + bytes([0xD1]) * 8,
                struct.pack("<16H", *([0x7D12] * count)) + bytes([0xD2]) * 8,
            )
            witness = {
                "arguments": [
                    {"allocation": 0, "offset": 0, "extent": count, "stride": 1},
                    {"allocation": 1, "offset": 0, "extent": count, "stride": 1},
                    {"allocation": 2, "offset": 0, "extent": count, "stride": 1},
                    {"integer": count},
                ],
                "allocations": [
                    {
                        "identity": idx,
                        "base": (idx + 1) << 36,
                        "virtual_base": (idx + 1) << 36,
                        "size": len(b),
                        "live": True,
                        "readable": True,
                        "writable": idx == 2,
                        "bytes": list(b),
                    }
                    for idx, b in enumerate(buffers_bytes)
                ],
            }
            with self.subTest(kind=kind):
                s0 = Session(src, contract, witness=witness, target="a100@v0")
                s1 = s0.lower("half_probe", "loop.parallelize", grid=2, block=8) if kind in ("add", "mul") else s0
                emitted = s1.emit_one("half_probe")
                self.assertIn(b"f16", emitted)
                replayed = Session.replay(src, contract, s1.recipe(), witness=witness)
                self.assertEqual(replayed.candidate_identity, s1.candidate_identity)
                self.assertEqual(replayed.emit_one("half_probe"), emitted)

                for n in (0, 1, 4, 16):
                    caller = copy.deepcopy(witness)
                    caller["arguments"][3]["integer"] = n
                    obs = s1.execute(caller)
                    self.assertEqual(obs["allocations"], s0.execute(caller, original=True)["allocations"])
                    out_bytes = obs["allocations"][2]["bytes"]
                    for i in range(n):
                        got_u16 = int.from_bytes(bytes(out_bytes[2 * i : 2 * i + 2]), "little")
                        if kind == "transport":
                            exp_u16 = int.from_bytes(bytes(caller["allocations"][0]["bytes"][2 * i : 2 * i + 2]), "little")
                        elif kind == "convert":
                            x = int.from_bytes(bytes(caller["allocations"][0]["bytes"][4 * i : 4 * i + 4]), "little", signed=True)
                            exp_u16 = _half_bits(x)
                        else:
                            x = struct.unpack("<e", bytes(caller["allocations"][0]["bytes"][2 * i : 2 * i + 2]))[0]
                            y = struct.unpack("<e", bytes(caller["allocations"][1]["bytes"][2 * i : 2 * i + 2]))[0]
                            exp_u16 = _half_bits(x + y if kind == "add" else x * y)
                        if math.isnan(struct.unpack("<e", struct.pack("<H", exp_u16))[0]):
                            self.assertTrue(math.isnan(struct.unpack("<e", struct.pack("<H", got_u16))[0]))
                        else:
                            self.assertEqual(got_u16, exp_u16)

    def test_fp32_math_profiles(self):
        cap = 16

        def unary_src(op: str, prof: str) -> str:
            return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @math_u(%input: memref<{cap}xf32>, %output: memref<{cap}xf32>, %n: index) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      scf.for %i = %c0 to %n step %c1 {{
        %x = memref.load %input[%i] : memref<{cap}xf32>
        %y = {op} %x {{kcert.arithmetic = "{prof}"}} : f32
        memref.store %y, %output[%i] : memref<{cap}xf32>
      }}
      gpu.return
    }}
  }}
}}"""

        def div_src(prof: str) -> str:
            return f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @math_div(%a: memref<{cap}xf32>, %b: memref<{cap}xf32>, %output: memref<{cap}xf32>, %n: index) kernel {{
      %c0 = arith.constant 0 : index
      %c1 = arith.constant 1 : index
      scf.for %i = %c0 to %n step %c1 {{
        %x = memref.load %a[%i] : memref<{cap}xf32>
        %d = memref.load %b[%i] : memref<{cap}xf32>
        %q = arith.divf %x, %d {{kcert.arithmetic = "{prof}"}} : f32
        memref.store %q, %output[%i] : memref<{cap}xf32>
      }}
      gpu.return
    }}
  }}
}}"""

        c1 = {
            "schema": "kcert.program-contract/v1",
            "buffers": [{"argument": 0, "role": "input"}, {"argument": 1, "role": "output"}],
            "scalars": [{"argument": 2, "lower": 0, "upper": cap}],
            "separations": [[0, 1]],
        }
        c2 = {
            "schema": "kcert.program-contract/v1",
            "buffers": [{"argument": 0, "role": "input"}, {"argument": 1, "role": "input"}, {"argument": 2, "role": "output"}],
            "scalars": [{"argument": 3, "lower": 0, "upper": cap}],
            "separations": [[0, 2], [1, 2]],
        }

        exp_words = (list(EXP_EDGE) * 4)[:cap]
        div_nums = (list(DIV_EDGE_NUMERATORS) * 4)[:cap]
        div_dens = (list(DIV_EDGE_DIVISORS) * 4)[:cap]

        # Software approx profiles: exp, div, log
        for label, src, contract, caller, ref_fn, num_in in (
            ("exp-approx", unary_src("math.exp", "fp32-exp-approx/v1"), c1, _make_1d_caller([exp_words, None], cap), exp_trace, 1),
            ("div-approx", div_src("fp32-div-approx/v1"), c2, _make_1d_caller([div_nums, div_dens, None], cap), div_trace, 2),
            ("log-approx", unary_src("math.log", "fp32-log-approx/v1"), c1, _make_1d_caller([exp_words, None], cap), log_trace, 1),
        ):
            with self.subTest(profile=label):
                s0 = Session(src, contract, witness=caller, target="a100@v0")
                stage = s0.stages()[0].id
                s1 = s0.lower(stage, "loop.parallelize", grid=2, block=8)
                emitted = s1.emit_one(stage)
                self.assertEqual(Session.replay(src, contract, s1.recipe(), witness=caller).emit_one(stage), emitted)
                obs = s1.execute(caller)
                self.assertEqual(obs["allocations"], s0.execute(caller, original=True)["allocations"])
                out_words = struct.unpack(f"<{cap}I", bytes(obs["allocations"][num_in]["bytes"][: cap * 4]))
                in_cols = [
                    struct.unpack(f"<{cap}I", bytes(caller["allocations"][i]["bytes"][: cap * 4]))
                    for i in range(num_in)
                ]
                for idx, got_w in enumerate(out_words):
                    exp_w = ref_fn(*(col[idx] for col in in_cols))
                    if is_nan(exp_w):
                        self.assertTrue(is_nan(got_w))
                    else:
                        self.assertEqual(got_w, exp_w)

        # Hardware approx profiles on a100@v0: ex2.approx / rcp.approx / lg2.approx
        for label, src, contract, caller, marker, ref_fn, num_in in (
            ("exp-hw", unary_src("math.exp", "fp32-exp-hw/v1"), c1, _make_1d_caller([exp_words, None], cap), b"ex2.approx.f32", hw_exp_reference, 1),
            ("div-hw", div_src("fp32-div-hw/v1"), c2, _make_1d_caller([div_nums, div_dens, None], cap), b"rcp.approx.f32", hw_div_reference, 2),
            ("log-hw", unary_src("math.log", "fp32-log-hw/v1"), c1, _make_1d_caller([exp_words, None], cap), b"lg2.approx.f32", hw_log_reference, 1),
        ):
            with self.subTest(profile=label):
                s0 = Session(src, contract, witness=caller, target="a100@v0")
                stage = s0.stages()[0].id
                s1 = s0.lower(stage, "loop.parallelize", grid=2, block=8)
                emitted = s1.emit_one(stage)
                self.assertIn(marker, emitted)
                obs = s1.execute(caller)
                out_words = struct.unpack(f"<{cap}I", bytes(obs["allocations"][num_in]["bytes"][: cap * 4]))
                in_cols = [
                    struct.unpack(f"<{cap}I", bytes(caller["allocations"][i]["bytes"][: cap * 4]))
                    for i in range(num_in)
                ]
                for idx, got_w in enumerate(out_words):
                    exp_w = ref_fn(*(col[idx] for col in in_cols))
                    if is_nan(exp_w):
                        self.assertTrue(is_nan(got_w))
                    else:
                        self.assertEqual(got_w, exp_w)

        # Hopper-only hardware unary profiles gated to h100@v0
        for op, prof, asm in (
            ("math.tanh", "h100-tanh-fp32/v1", b"tanh.approx.f32"),
            ("math.rsqrt", "h100-rsqrt-fp32-positive-normal/v1", b"rsqrt.approx.f32"),
        ):
            src_h = unary_src(op, prof)
            w_h = _make_1d_caller([[HW_ONE] * cap, None], cap)
            s_h = Session(src_h, c1, witness=w_h, target="h100@v0")
            self.assertIn(asm, s_h.emit_one("math_u"))
            with self.assertRaises(Rejected):
                Session(src_h, c1, witness=w_h, target="a100@v0")

    def test_shared_buffers_and_compact_callers(self):
        pkg = ROOT / "bench/micro/compiler_m2/increment"
        source = (pkg / "source.mlir").read_bytes()
        contract = json.loads((pkg / "contract.json").read_text(encoding="utf-8"))
        base_witness = json.loads((pkg / "witness.json").read_text(encoding="utf-8"))

        # 16 MiB compact pattern + holes caller validates against contract
        large_caller = copy.deepcopy(base_witness)
        for idx, entry in enumerate(large_caller["allocations"]):
            entry.pop("bytes")
            entry["size"] = 16 << 20
            entry["base"] = entry["virtual_base"] = (idx + 1) * (1 << 35)
            entry["buffer"] = {"kind": "pattern", "bytes": [1, 0, 0, 0]} if idx == 0 else {"kind": "holes"}
        s_large = Session(source, contract, witness=large_caller, target="a100@v0")
        self.assertTrue(s_large.validate_caller(large_caller))

        # Pattern + holes modeled execution preserves holes outside initialized/written regions
        compact = copy.deepcopy(base_witness)
        compact["allocations"][0].pop("bytes")
        compact["allocations"][0]["buffer"] = {"kind": "pattern", "bytes": [1, 0, 0, 0]}
        compact["allocations"][1].pop("bytes")
        compact["allocations"][1]["buffer"] = {"kind": "holes"}
        obs = s_large.execute(compact)
        self.assertEqual(obs["allocations"][1]["bytes"][:16], [2, 0, 0, 0] * 4)
        self.assertEqual(obs["allocations"][1]["bytes"][16:], [None] * 8)

        # Multi-stage shared internal buffer with memref.alloc + memref.subview
        shared_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<8xi32>, %out: memref<8xi32>) {
            %c4 = arith.constant 4 : index
            %t = memref.alloc() : memref<8xi32>
            %t_lo = memref.subview %t[0][4][1] : memref<8xi32> to memref<4xi32, strided<[1], offset: 0>>
            %t_hi = memref.subview %t[4][4][1] : memref<8xi32> to memref<4xi32, strided<[1], offset: 4>>
            %x_lo = memref.subview %x[0][4][1] : memref<8xi32> to memref<4xi32, strided<[1], offset: 0>>
            %x_hi = memref.subview %x[4][4][1] : memref<8xi32> to memref<4xi32, strided<[1], offset: 4>>
            func.call @copy0(%x_lo, %t_lo, %c4) {kcert.stage = "s_lo"} : (memref<4xi32, strided<[1], offset: 0>>, memref<4xi32, strided<[1], offset: 0>>, index) -> ()
            func.call @copy4(%x_hi, %t_hi, %c4) {kcert.stage = "s_hi"} : (memref<4xi32, strided<[1], offset: 4>>, memref<4xi32, strided<[1], offset: 4>>, index) -> ()
            func.call @finish(%t, %out) {kcert.stage = "finish"} : (memref<8xi32>, memref<8xi32>) -> ()
            return
          }
          func.func @copy0(%a: memref<4xi32, strided<[1], offset: 0>>, %b: memref<4xi32, strided<[1], offset: 0>>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<4xi32, strided<[1], offset: 0>>
              memref.store %v, %b[%i] : memref<4xi32, strided<[1], offset: 0>>
            }
            return
          }
          func.func @copy4(%a: memref<4xi32, strided<[1], offset: 4>>, %b: memref<4xi32, strided<[1], offset: 4>>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<4xi32, strided<[1], offset: 4>>
              memref.store %v, %b[%i] : memref<4xi32, strided<[1], offset: 4>>
            }
            return
          }
          func.func @finish(%a: memref<8xi32>, %b: memref<8xi32>) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %c8 = arith.constant 8 : index
            scf.for %i = %c0 to %c8 step %c1 {
              %v = memref.load %a[%i] : memref<8xi32>
              memref.store %v, %b[%i] : memref<8xi32>
            }
            return
          }
        }
        """
        shared_contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input", "alignment": 16},
                {"argument": 1, "role": "output", "alignment": 16},
            ],
            "scalars": [],
            "separations": [[0, 1]],
        }
        s_sh = Session(shared_mlir, shared_contract, target="h100@v0")
        s_reordered = s_sh.reorder("s_lo", "s_hi")
        self.assertEqual([st.id for st in s_reordered.stages()], ["s_hi", "s_lo", "finish"])
        with tempfile.TemporaryDirectory() as tmp:
            rec = s_reordered.build(Path(tmp) / "shared_build", allow_serial=True)
            plan = prepare_launch_plan(rec.manifest_path, allow_serial=True)
            self.assertEqual(plan.internal_buffers[0].nbytes, 32)
            self.assertEqual(plan.total_internal_bytes, 256)
            self.assertEqual(plan.stages[0].bound_arguments[1].offset_bytes, 16)
            self.assertEqual(plan.stages[1].bound_arguments[1].offset_bytes, 0)

        # Shared internal memref.alloc executed across two stages and fused
        pipe_mlir = """
        module attributes {kcert.schema = "kcert.program/v1"} {
          func.func @pipeline(%x: memref<8xi32>, %out: memref<8xi32>) {
            %c8 = arith.constant 8 : index
            %t = memref.alloc() : memref<8xi32>
            func.call @add1(%x, %t, %c8) {kcert.stage = "add1"} : (memref<8xi32>, memref<8xi32>, index) -> ()
            func.call @mul2(%t, %out, %c8) {kcert.stage = "mul2"} : (memref<8xi32>, memref<8xi32>, index) -> ()
            return
          }
          func.func @add1(%a: memref<8xi32>, %b: memref<8xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k1 = arith.constant 1 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<8xi32>
              %r = arith.addi %v, %k1 : i32
              memref.store %r, %b[%i] : memref<8xi32>
            }
            return
          }
          func.func @mul2(%a: memref<8xi32>, %b: memref<8xi32>, %n: index) {
            %c0 = arith.constant 0 : index
            %c1 = arith.constant 1 : index
            %k2 = arith.constant 2 : i32
            scf.for %i = %c0 to %n step %c1 {
              %v = memref.load %a[%i] : memref<8xi32>
              %r = arith.muli %v, %k2 : i32
              memref.store %r, %b[%i] : memref<8xi32>
            }
            return
          }
        }
        """
        s_pipe = Session(pipe_mlir, shared_contract, target="h100@v0")
        s_fused = s_pipe.fuse(["add1", "mul2"], name="fused")
        c8 = _make_1d_caller([[1, 2, 3, 4, 5, 6, 7, 8], None], 0)
        c8["arguments"] = c8["arguments"][:2]
        self.assertTrue(s_pipe.validate_caller(c8))
        self.assertEqual(s_fused.execute(c8)["allocations"], s_pipe.execute(c8, original=True)["allocations"])
        out_vals = list(struct.unpack("<8i", bytes(s_fused.execute(c8)["allocations"][1]["bytes"][:32])))
        self.assertEqual(out_vals, [(i + 1) * 2 for i in range(1, 9)])

    def test_output_group_and_output_fold(self):
        # 1. Output-group arithmetic (f16 and f32, add and mul)
        for fmt in ("f16", "f32"):
            for op in ("add", "mul"):
                size = 2 if fmt == "f16" else 4
                left = (
                    [0, 0x8000, 1, 0x7C00, 0x7D19, 0x3C00, 0xFC00, 0x7BFF]
                    if fmt == "f16"
                    else [0, 0x80000000, 1, 0x7F800000, 0x7FA12345, 0x3F800000, 0xFF800000, 0x7F7FFFFF]
                )
                right = (
                    [0x8000, 0x8000, 1, 0xFC00, 0x3C00, 0x7D01, 0xFC00, 0x4000]
                    if fmt == "f16"
                    else [0x80000000, 0x80000000, 1, 0xFF800000, 0x3F800000, 0x7FA54321, 0xFF800000, 0x40000000]
                )
                src = f"""module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @two_lane(%left: memref<8x{fmt}>, %right: memref<8x{fmt}>, %out: memref<8x{fmt}>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %two = arith.constant 2 : index
      scf.for %row = %zero to %rows step %one {{
        %base = arith.muli %row, %two : index
        %index0 = arith.addi %base, %zero : index
        %x0 = memref.load %left[%index0] : memref<8x{fmt}>
        %y0 = memref.load %right[%index0] : memref<8x{fmt}>
        %value0 = arith.{op}f %x0, %y0 : {fmt}
        memref.store %value0, %out[%index0] : memref<8x{fmt}>
        %index1 = arith.addi %base, %one : index
        %x1 = memref.load %left[%index1] : memref<8x{fmt}>
        %y1 = memref.load %right[%index1] : memref<8x{fmt}>
        %value1 = arith.{op}f %x1, %y1 : {fmt}
        memref.store %value1, %out[%index1] : memref<8x{fmt}>
      }}
      gpu.return
    }}
  }}
}}"""
                contract = {
                    "schema": "kcert.program-contract/v1",
                    "buffers": [
                        {"argument": 0, "role": "input", "alignment": size},
                        {"argument": 1, "role": "input", "alignment": size},
                        {"argument": 2, "role": "output", "alignment": size},
                    ],
                    "scalars": [{"argument": 3, "lower": 0, "upper": 4}],
                    "separations": [[0, 2], [1, 2]],
                }
                witness = _make_1d_caller([left, right, None], 4, width_bytes=size)
                with self.subTest(fmt=fmt, op=op):
                    s0 = Session(src, contract, witness=witness, target="a100@v0")
                    s1 = s0.lower("two_lane", "loop.output-group", at=[3], integers=[2, 2])
                    emitted = s1.emit_one("two_lane")
                    self.assertIn(b"gpu.thread_id", emitted)
                    self.assertEqual(Session.replay(src, contract, s1.recipe(), witness=witness).emit_one("two_lane"), emitted)
                    for count in (0, 1, 4):
                        caller = copy.deepcopy(witness)
                        caller["arguments"][3]["integer"] = count
                        self.assertEqual(s1.execute(caller)["allocations"], s0.execute(caller, original=True)["allocations"])

        # Refusal on missing separation for loop.output-group
        bad_c = copy.deepcopy(contract)
        bad_c["separations"] = []
        s_bad = Session(src, bad_c, witness=witness, target="a100@v0")
        with self.assertRaises(Rejected):
            s_bad.lower("two_lane", "loop.output-group", at=[3], integers=[2, 2])

        # 2. Output-fold lowering on integer_sum fixture
        fold_src = b"""module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @strided_sum(%input: memref<32xi32>, %output: memref<8xi32>, %batches: index) kernel {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %rows = arith.constant 4 : index
      %columns = arith.constant 4 : index
      %batch_pitch = arith.constant 16 : index
      scf.for %batch = %zero to %batches step %one {
        %base = arith.muli %batch, %batch_pitch : index
        %out_base = arith.muli %batch, %columns : index
        scf.for %column = %zero to %columns step %one {
          %first_index = arith.addi %base, %column : index
          %first = memref.load %input[%first_index] : memref<32xi32>
          %maximum = scf.for %row = %one to %rows step %one iter_args(%acc = %first) -> (i32) {
            %offset = arith.muli %row, %columns : index
            %row_base = arith.addi %base, %offset : index
            %index = arith.addi %row_base, %column : index
            %x = memref.load %input[%index] : memref<32xi32>
            %next = arith.addi %acc, %x : i32
            scf.yield %next : i32
          }
          %out_index = arith.addi %out_base, %column : index
          memref.store %maximum, %output[%out_index] : memref<8xi32>
        }
      }
      gpu.return
    }
  }
}
"""
        fold_contract = {
            "schema": "kcert.source-contract/v1",
            "scalars": [{"argument": 2, "lower": 0, "upper": 2}],
            "buffers": [
                {
                    "argument": 0,
                    "alignment": 4,
                    "readable": True,
                    "writable": False,
                    "initialized": [{"start": ["view_offset", 0], "length": ["constant", 128]}],
                },
                {"argument": 1, "alignment": 4, "readable": False, "writable": True, "initialized": []},
            ],
            "separations": [[0, 1]],
        }
        fold_in = bytearray()
        for v in range(1, 33):
            fold_in.extend(v.to_bytes(4, "little"))
        fold_in.extend([165] * 16)
        fold_witness = {
            "arguments": [{"allocation": 0}, {"allocation": 1}, {"integer": 2}],
            "allocations": [
                {
                    "identity": 0,
                    "base": 4096,
                    "virtual_base": 4096,
                    "size": 144,
                    "live": True,
                    "readable": True,
                    "writable": False,
                    "bytes": list(fold_in),
                },
                {
                    "identity": 1,
                    "base": 8192,
                    "virtual_base": 8192,
                    "size": 48,
                    "live": True,
                    "readable": False,
                    "writable": True,
                    "bytes": [165] * 48,
                },
            ],
        }
        sf0 = Session(fold_src, fold_contract, witness=fold_witness, target="a100@v0")
        sf1 = sf0.lower("strided_sum", "loop.map_output_folds", at=[5], groups=2, block=8)
        fold_emitted = sf1.emit_one("strided_sum")
        self.assertEqual(
            Session.replay(fold_src, fold_contract, sf1.recipe(), witness=fold_witness).emit_one("strided_sum"),
            fold_emitted,
        )
        for batches in (0, 1, 2):
            caller = copy.deepcopy(fold_witness)
            caller["arguments"][-1]["integer"] = batches
            self.assertEqual(sf1.execute(caller)["allocations"], sf0.execute(caller, original=True)["allocations"])


if __name__ == "__main__":
    unittest.main()
