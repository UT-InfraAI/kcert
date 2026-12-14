"""CPU checks of the softmax family's wide-row defaults (bench/kernelbench/l3/family_softmax.py).

The single plan keeps every lane's words in registers only up to RESIDENT_WORDS words per lane; wider rows spill
and run slower than torch (warp-row-wide/HANDOFF.md), so they get no default and the 512-word plan is a move.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'bench/kernelbench/l3'))
import family_softmax as F  # noqa: E402


class WideDefault(unittest.TestCase):
    def test_resident_widths_default_to_single(self):
        for width in (128, 512, 768, 2048, 4096):
            plan = F.row_default(width)
            self.assertEqual(plan['order'], 'single', width)
            self.assertLessEqual(width // plan['lanes'], F.RESIDENT_WORDS)

    def test_4096_uses_packet_4(self):
        self.assertEqual(F.row_default(4096)['packet'], 4)

    def test_spilling_widths_have_no_default(self):
        for width in (8192, 16384):
            self.assertIsNone(F.row_default(width))
            self.assertIsNone(F.whole_plan({'length': width}))

    def test_spilling_widths_remain_moves(self):
        for width in (8192, 16384):
            plan = F.wide_row_plan(width, 512)
            self.assertEqual((plan['lanes'], plan['packet']), (32, 4))
            self.assertEqual(plan['steps'] * plan['packet'] * plan['lanes'], width)


class JoinBeforePlan(unittest.TestCase):
    def test_is_cell_accepts_a_group_without_a_plan(self):
        # engine.join asks whole_info of the joined group before it has a plan; is_cell used to raise KeyError,
        # which broke every two-part join (softmax_row, layernorm_row) on main.
        import engine
        self.assertFalse(engine.is_cell({'first': 0, 'count': 2}))


if __name__ == '__main__':
    unittest.main()
