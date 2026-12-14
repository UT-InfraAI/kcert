"""Replay the score-scale and broadcast mask in one register-resident softmax."""
from pathlib import Path
import re
import unittest

from bench.export.l1 import export_l1_kernel
from bench.kernelbench.l3.warp_row_softmax_cases import contract, single_source
from kcert import Rejected, Session
from kcert.session import DEFAULT_CORE


def masked_source(packet):
    # Two mask rows repeat across eight score rows, with padding between rows.
    rows, width, lanes = 8, 32, 4
    source = single_source(rows, width, lanes, width // (lanes * packet), packet).decode()
    source = source.replace("%rows: index) kernel", "%rows: index, %mask: memref<128xf32>) kernel")
    root = ("      %scale = arith.constant 0x3DD105EC : f32\n"
            "      %mask_rows = arith.constant 2 : index\n"
            "      %mask_stride = arith.constant 64 : index\n")
    source = source.replace("      %zero =", root + "      %zero =", 1)

    def prologue(match):
        indent, name, index = match.groups()
        operations = [
            f"%score_{name} = memref.load %x[{index}] : memref<256xf32>",
            f"%scaled_{name} = arith.mulf %score_{name}, %scale : f32",
            f"%row_{name} = arith.divui {index}, %columns : index",
            f"%mr_{name} = arith.remui %row_{name}, %mask_rows : index",
            f"%mb_{name} = arith.muli %mr_{name}, %mask_stride : index",
            f"%mc_{name} = arith.remui {index}, %columns : index",
            f"%mi_{name} = arith.addi %mb_{name}, %mc_{name} : index",
            f"%m_{name} = memref.load %mask[%mi_{name}] : memref<128xf32>",
            f"%le_{name} = arith.cmpf ole, %m_{name}, %positive_zero : f32",
            f"%ge_{name} = arith.cmpf ole, %positive_zero, %m_{name} : f32",
            f"%zero_{name} = arith.andi %le_{name}, %ge_{name} : i1",
            f"%{name} = arith.select %zero_{name}, %negative_infinity, %scaled_{name} : f32",
        ]
        return "\n".join(indent + op for op in operations)

    source, copies = re.subn(r"^( +)%(\w+) = memref.load %x\[(%\w+)\] : memref<256xf32>$",
                             prologue, source, flags=re.M)
    assert copies == 2 * lanes * packet + 1
    schema = contract(rows, width)
    schema["buffers"].append({"argument": 3, "alignment": 4, "readable": True, "writable": False,
                              "initialized": [{"start": ["view_offset", 3], "length": ["constant", 512]}]})
    schema["separations"].append([1, 3])
    return source, schema


def lower(source, schema):
    exported = export_l1_kernel(source.encode(), schema, name="masked", stage_id="row")
    session = exported.open_session(target="a100@v0", executable=DEFAULT_CORE)
    return exported, session.lower("row", "loop.warp_row_softmax", at=[], integers=[4, 2], strings=["single"])


@unittest.skipUnless(Path(DEFAULT_CORE).is_file(), "public source core required")
class GatheredSoftmax(unittest.TestCase):
    def test_scalar_and_packet_gathers_survive_replay(self):
        for packet in (1, 4):
            with self.subTest(packet=packet):
                exported, scheduled = lower(*masked_source(packet))
                replayed = Session.replay(exported.mlir, exported.contract, scheduled.recipe(), executable=DEFAULT_CORE)
                native = replayed.emit_one("row")
                self.assertEqual(native, scheduled.emit_one("row"))
                self.assertIn(b"nvvm.shfl.sync bfly", native)
                self.assertEqual(native.count(b'"memref.load"'), 16)
                self.assertEqual(native.count(b'"memref.store"'), 8)

    def test_disagreement_between_gather_copies(self):
        source, schema = masked_source(4)
        source = source.replace("arith.cmpf ole", "arith.cmpf ogt", 1)
        with self.assertRaises(Rejected):
            lower(source, schema)

    def test_mask_output_separation(self):
        source, schema = masked_source(1)
        schema["separations"].remove([1, 3])
        with self.assertRaises(Rejected):
            exported, session = lower(source, schema)
            session.emit_one("row")
