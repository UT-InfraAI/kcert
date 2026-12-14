"""The TF32 Conv1d source and the host mirror of its declared contract (#366)."""
import random
import struct
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv1d.workload import fixture, KERNEL
from bench.kernelbench.l1.conv.conv1d.tf32_workload import tf32_fixture, rna, device_budget_factor
from runtime.numerics import mma_tf32_contract as contract


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


class Conv1dTf32Tests(unittest.TestCase):
    def test_source_differs_from_the_strict_source_only_by_the_declared_rounding(self):
        strict, strict_contract, strict_witness = fixture(8, 2, 4, 9)
        tf32, tf32_contract, tf32_witness = tf32_fixture(8, 2, 4, 9)
        self.assertEqual((strict_contract, strict_witness), (tf32_contract, tf32_witness))
        added = [line for line in tf32.decode().splitlines() if line not in strict.decode().splitlines()]
        self.assertEqual(len(added), 5 + 14 + 1)
        self.assertIn('            %next = math.fma %wr, %xr, %acc : f32', added)
        self.assertIn('      %half = arith.constant 4096 : i32', added)

    def test_rounding_matches_the_mirror_and_ties_away(self):
        rng = random.Random(366)
        samples = [rng.getrandbits(32) for _ in range(20000)] + [0x7FC00001, 0xFF800000, 0x3F801000, 0xBF801000,
                                                                 0x7F7FF000, 0x00001000, 0x80001FFF]
        for raw in samples:
            self.assertEqual(rna(raw), contract.tf32_rna_word(raw))
        self.assertEqual(rna(0x3F801000), 0x3F802000)
        self.assertEqual(rna(0xBF801000), 0xBF802000)
        self.assertEqual(rna(0x7F7FF000), 0x7F800000)
        self.assertEqual(rna(0x7FC00001), 0x7FC00000)

    def test_device_budget_factor_covers_the_integer_budget(self):
        factor, noise = device_budget_factor(192)
        rng = random.Random(7)
        for _ in range(200):
            norm = rng.getrandbits(rng.randrange(1, 420))
            exact = contract.output_budget(192, norm)
            real = (norm * 2.0 ** -298) * factor + noise
            self.assertLessEqual(exact * 2.0 ** -149, real * (1 + 2.0 ** -40))

    def test_source_chain_mirror_on_a_small_conv(self):
        oc, ic, length = 16, 8, 12
        rng = random.Random(5)
        x = [word(rng.uniform(0, 1)) for _ in range(2 * ic * length)]
        w = [word(rng.uniform(-0.1, 0.1)) for _ in range(oc * ic * KERNEL)]
        for b in range(2):
            for o in (0, 7, 15):
                for j in range(length - KERNEL + 1):
                    source = contract.conv1d_source_word(x, w, (oc, ic, KERNEL, length), b, o, j)
                    ratio = contract.conv1d_check_output(x, w, (oc, ic, KERNEL, length), b, o, j, source)
                    self.assertLessEqual(ratio, 1.0)
        bad = list(x)
        bad[3] = word(2.0 ** 60)   # tile 0 of batch 0 is unguarded: only the exact source word is accepted
        source = contract.conv1d_source_word(bad, w, (oc, ic, KERNEL, length), 0, 0, 1)
        self.assertEqual(contract.conv1d_check_output(bad, w, (oc, ic, KERNEL, length), 0, 0, 1, source), 0.0)
        with self.assertRaises(AssertionError):
            contract.conv1d_check_output(bad, w, (oc, ic, KERNEL, length), 0, 0, 1, source ^ 1)
        # #1116: the guard checks the operand class (tc_okb): a tile with a subnormal word takes the exact fallback,
        # so only the exact source word is accepted for its outputs.
        sub = list(x)
        sub[1] = 0x00012345   # subnormal and small
        self.assertFalse(contract.conv1d_tile_guard(sub, w, (oc, ic, KERNEL, length), 0, 0))
        source = contract.conv1d_source_word(sub, w, (oc, ic, KERNEL, length), 0, 0, 0)
        self.assertEqual(contract.conv1d_check_output(sub, w, (oc, ic, KERNEL, length), 0, 0, 0, source), 0.0)
        with self.assertRaises(AssertionError):
            contract.conv1d_check_output(sub, w, (oc, ic, KERNEL, length), 0, 0, 0, source ^ 1)
        self.assertFalse(contract.wgmma_operand_supported(0x00012345))
        self.assertTrue(contract.wgmma_operand_supported(word(1.5)))


if __name__ == '__main__':
    unittest.main()
