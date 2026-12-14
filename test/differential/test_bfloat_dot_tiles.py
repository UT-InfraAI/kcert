"""Session admission and reference execution for a K=16 BF16 contraction tile."""

from copy import deepcopy
import struct
import unittest

from bfloat_gemm import CONTRACT as GEMM_CONTRACT, SOURCE as GEMM_SOURCE
from kcert import Rejected, Session
from test_bfloat_gemv import CORE
from runtime.launch.numerical_observation import matches, prepare_stage

POLICY = "bf16-dot-native/v1"
STAGE = "bfloat_gemm"
MMA = "contraction.bf16_mma_gemm"
LINEAR = "parallel-bf16-dot"
TREE = "parallel-bf16-dot-tree"
SITE = [5]
ROWS = {"a100@v0": 16, "h100@v0": 64}


def source_and_contract(target, columns=8):
    rows = ROWS[target]
    source = (GEMM_SOURCE.replace(b"%a: memref<6xbf16>", f"%a: memref<{rows * 16}xbf16>".encode())
              .replace(b"%b: memref<6xbf16>", f"%b: memref<{columns * 16}xbf16>".encode())
              .replace(b"load %a[%ai] : memref<6xbf16>", f"load %a[%ai] : memref<{rows * 16}xbf16>".encode())
              .replace(b"load %b[%bi] : memref<6xbf16>", f"load %b[%bi] : memref<{columns * 16}xbf16>".encode())
              .replace(b"memref<4xf32>", f"memref<{rows * columns}xf32>".encode())
              .replace(b") kernel", b", %rows: index) kernel")
              .replace(b"%row = %zero to %two", b"%row = %zero to %rows")
              .replace(b"constant 2 : index", f"constant {columns} : index".encode())
              .replace(b"constant 3 : index", b"constant 16 : index"))
    contract = deepcopy(GEMM_CONTRACT)
    contract["scalars"] = [{"argument": 3, "lower": 0, "upper": rows}]
    return source, contract


def bf16(value):
    return struct.unpack("<I", struct.pack("<f", value))[0] >> 16


def tile_caller(target, columns=8, active_rows=None):
    rows = ROWS[target]
    if active_rows is None:
        active_rows = rows
    left = [bf16((row * 11 + k * 7) % 9 - 4) for row in range(rows) for k in range(16)]
    right = [bf16((column * 17 + k * 3) % 11 - 5) for column in range(columns) for k in range(16)]
    # The split source retains the second small term, after cancellation.
    # The parallel reductions lose it when lane zero adds it to the first term.
    left[:16] = [bf16(2**28), bf16(1), bf16(-(2**28)), 0, bf16(1), *([0] * 11)]
    # Lane order retains the last small term. Pairing lanes 2 and 3 loses it.
    left[16:32] = [bf16(2**28), 0, bf16(-(2**28)), bf16(1), *([0] * 12)]
    right[:16] = [bf16(1)] * 16
    data = (struct.pack(f"<{len(left)}H", *left), struct.pack(f"<{len(right)}H", *right),
            bytes([0xa5]) * (rows * columns * 4))
    return {
        "arguments": [{"allocation": i} for i in range(3)] + [{"integer": active_rows}],
        "allocations": [
            {"identity": i, "base": 4096 * (i + 1), "virtual_base": 4096 * (i + 1),
             "size": len(raw), "live": True, "readable": i != 2, "writable": i == 2, "bytes": list(raw)}
            for i, raw in enumerate(data)
        ],
    }


def open_tile(target, caller, columns=8, **kwargs):
    source, contract = source_and_contract(target, columns)
    return Session(source, contract, witness=caller, target=target, executable=CORE, allowed_policies=("exact", POLICY), **kwargs)


class BFloatDotTileTests(unittest.TestCase):
    def test_checked_tile_passes_and_replay(self):
        for target, threads in (("a100@v0", 32), ("h100@v0", 128)):
            for pass_name, columns, instruction, expected_assurance in (
                (MMA, 8, b"nvvm.mma.sync" if threads == 32 else b"nvvm.wgmma.mma_async",
                 {"label": "async-sync-proved", "theorem": "Kcert.Core.BFloatDotVerifiedEmission.bfloat_dot_verified_mma_sound"}),
                (LINEAR, 1, b"nvvm.shfl.sync bfly",
                 {"label": "proved", "theorem": "Kcert.Core.BFloatDotVerifiedEmission.bfloat_dot_verified_parallel_sound"}),
                (TREE, 1, b"nvvm.shfl.sync bfly",
                 {"label": "proved", "theorem": "Kcert.Core.BFloatDotVerifiedEmission.bfloat_dot_verified_parallel_sound"}),
            ):
                with self.subTest(target=target, pass_name=pass_name):
                    caller = tile_caller(target, columns, active_rows=2)
                    reference = open_tile(target, caller, columns, device=f"cuda-arch:{target}")
                    lowered = reference.lower(STAGE, pass_name, at=SITE, policy=POLICY)
                    self.assertEqual(lowered.stages()[0].launch.block, (threads, 1, 1))
                    expected = reference.execute(caller, original=True)["allocations"]
                    cells = prepare_stage(lowered, STAGE, caller)
                    self.assertEqual(len(cells), 8 * columns)
                    self.assertTrue(lowered.validate_caller(caller))
                    self.assertTrue(matches(lowered, caller, expected[2], expected[2]["bytes"], cells))
                    zero = [0, 0, 0, 0] + expected[2]["bytes"][4:]
                    self.assertTrue(matches(lowered, caller, expected[2], zero, cells))
                    # A value outside the checked budget must fail.
                    overflow = list(struct.pack("<f", 2**100)) + expected[2]["bytes"][4:]
                    self.assertFalse(matches(lowered, caller, expected[2], overflow, cells))
                    with self.assertRaises(Rejected):
                        lowered.execute(caller)
                    output = bytes(expected[2]["bytes"])
                    self.assertEqual(output[:4], struct.pack("<f", 1))
                    self.assertEqual(output[8 * columns:], bytes([0xa5]) * (len(output) - 8 * columns))
                    emitted = lowered.emit_one("bfloat_gemm", argument_metadata="contract-facts")
                    self.assertIn(instruction, emitted)
                    if pass_name == LINEAR:
                        self.assertEqual(emitted.count(b"nvvm.shfl.sync bfly"), 3)
                    elif pass_name == TREE:
                        self.assertEqual(emitted.count(b"nvvm.shfl.sync bfly"), 2)
                    # Every metadata mode emits the verified kernel (#1701 Wave 5).
                    for metadata in ("contract-facts", "contract-bounds", "contract-noalias", "none"):
                        self.assertIn(instruction, lowered.emit_one(STAGE, argument_metadata=metadata))
                        self.assertEqual(lowered.emission_assurance(STAGE, argument_metadata=metadata), expected_assurance)
                    self.assertNotIn(b"serial_dot", emitted)
                    self.assertNotIn(b"setp.eq.u32 same", emitted)
                    self.assertIn(b"memref.store", emitted)
                    if pass_name == MMA:
                        self.assertNotIn(b"math.fma", emitted)
                    source, contract = source_and_contract(target, columns)
                    replay = Session.replay(source, contract, lowered.recipe(), witness=caller, executable=CORE)
                    self.assertEqual(replay.emit_one("bfloat_gemm", argument_metadata="contract-facts"), emitted)

    def test_rejects_a_different_reduction(self):
        target = "a100@v0"
        source, contract = source_and_contract(target)
        source = source.replace(b"arith.addf %carry, %product", b"arith.subf %carry, %product")
        original = Session(source, contract, witness=tile_caller(target, active_rows=1), target=target,
                           device=f"cuda-arch:{target}", executable=CORE, allowed_policies=("exact", POLICY))
        for pass_name in (MMA, LINEAR, TREE):
            with self.subTest(pass_name=pass_name), self.assertRaises(Rejected):
                original.lower(STAGE, pass_name, at=SITE, policy=POLICY)

    def test_caller_receipt_refuses_invalid_operands_and_accepts_zero(self):
        target = "a100@v0"
        caller = tile_caller(target, active_rows=1)
        reference = open_tile(target, caller)
        with self.assertRaises(Rejected):
            reference.lower(STAGE, MMA, at=SITE)
        lowered = reference.lower(STAGE, MMA, at=SITE, policy=POLICY)
        normal = lowered.output_budgets(STAGE, caller)
        zero_left = deepcopy(caller)
        data = zero_left["allocations"][0]["bytes"]
        data[:] = [0] * len(data)
        zero = lowered.output_budgets(STAGE, zero_left)
        self.assertEqual(normal["candidate_binding"], zero["candidate_binding"])
        self.assertLess(int(zero["slots"][0]["contribution_units"]),
                        int(normal["slots"][0]["contribution_units"]))
        bad = deepcopy(caller)
        for raw, other in ((0x7fc1, bf16(1)), (0x7f7f, bf16(2)), (0x0001, 0x0001)):
            with self.subTest(raw=raw):
                bad["allocations"][0]["bytes"][:2] = list(struct.pack("<H", raw))
                bad["allocations"][1]["bytes"][:2] = list(struct.pack("<H", other))
                with self.assertRaises(Rejected):
                    prepare_stage(lowered, STAGE, bad)
                self.assertFalse(lowered.validate_caller(bad))
        bad["arguments"][-1]["integer"] = 0
        self.assertEqual(prepare_stage(lowered, STAGE, bad), {})

    def test_mma_refuses_subnormal_operands(self):
        # These operands gave an A100 mma.sync result 28 times over the budget (#1648). A GH200
        # wgmma exceeds it by as much on such operands, so h100@v0 refuses them too.
        # The only subnormal is the last word of right.
        left = [0x06ff, 0x2b7f, 0xe37f, 0xcd7f, 0xa3ff, 0x657f, 0x19ff, 0x0f7f, 0xdeff, 0x607f, 0xe47f, 0x39ff, 0x8f7f, 0xc5ff, 0xaf7f, 0xf580]
        right = [0xe37f, 0xbe7f, 0x86ff, 0x9cff, 0xc67f, 0x04ff, 0xd07f, 0xdaff, 0x8aff, 0x09ff, 0x857f, 0x307f, 0xda7f, 0xa3ff, 0xba7f, 0x0001]
        normal = right[:15] + [0x0080]
        for target, pass_name, columns, accepted in (
            ("a100@v0", MMA, 8, False), ("a100@v0", LINEAR, 1, True), ("a100@v0", TREE, 1, True),
            ("h100@v0", MMA, 8, False), ("h100@v0", LINEAR, 1, True), ("h100@v0", TREE, 1, True),
        ):
            with self.subTest(target=target, pass_name=pass_name):
                caller = tile_caller(target, columns, active_rows=1)
                lowered = open_tile(target, caller, columns).lower(STAGE, pass_name, at=SITE, policy=POLICY)
                for lhs, rhs, expected in ((left, normal, True), (left, right, accepted), (right, left, accepted)):
                    for allocation, words in ((0, lhs), (1, rhs)):
                        caller["allocations"][allocation]["bytes"][:32] = list(struct.pack("<16H", *words))
                    self.assertEqual(lowered.validate_caller(caller), expected)
                    if expected:
                        self.assertEqual(len(prepare_stage(lowered, STAGE, caller)), 4 * columns)
                    else:
                        with self.assertRaises(Rejected):
                            prepare_stage(lowered, STAGE, caller)


if __name__ == "__main__":
    unittest.main()
