"""CPU checks of the OC-block conv_tf32 moves (bench/kernelbench/l3/family_conv.py, issue #1361), the
blocked narrow move and the packed row-run gate (issue #1446).

Since #820 the TF32 direct convolution printer runs OC > 128 (a multiple of 64) as one launch over channel blocks.
The tuner offers that launch (and, for other OC > 128, the widest multiple of 64 plus a remainder chunk) as moves
only: the default plan is the per-chunk one it was before, and KCERT_CONV_TF32_OCBLOCK=0 withholds the moves.
"""
import importlib
import os
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'bench/kernelbench/l3'))
import family_conv as F  # noqa: E402


def geometry(oc, kernel=(3, 3)):
    padding = (1, 1) if kernel == (3, 3) else (0, 0)
    return F.Geometry(10, 64, oc, (28, 28), kernel, (1, 1), padding, (1, 1), 1, True)


# tf32_plan's chunk before #1361 (the widest uniform chunk of at most 128 channels, else the widest one)
BEFORE = {64: 64, 96: 96, 128: 128, 160: 128, 192: 64, 208: 128, 256: 128, 384: 128, 512: 128, 1000: 128}


class DefaultUnchanged(unittest.TestCase):
    def test_default_chunk_is_the_pre_1361_one(self):
        for oc, chunk in BEFORE.items():
            for kernel in ((3, 3), (1, 1)):
                self.assertEqual(F.tf32_plan(geometry(oc, kernel))['chunk'], chunk, (oc, kernel))

    def test_default_is_never_a_blocked_launch(self):
        for oc in range(129, 1025):
            self.assertLessEqual(F.tf32_plan(geometry(oc))['chunk'], F.TF32_OC, oc)


class Moves(unittest.TestCase):
    def test_blocked_launch_is_offered(self):
        for oc, widths in {192: [192], 256: [256], 384: [384], 512: [512], 208: [192, 16], 1000: [960, 40]}.items():
            g = geometry(oc)
            self.assertEqual(F.tf32_widths(g, F.tf32_chunks(g)[-1]), widths, oc)
            self.assertTrue(all(F.tf32_admitted(w) for w in widths), oc)

    def test_blocked_entries_reach_other_lowerings(self):
        plans = F.moves(F.info_of(geometry(512), {'storage': 'x', 'storage_offset': 0},
                                  {'storage': 'w', 'storage_offset': 0}, {'storage': 'b', 'storage_offset': 0},
                                  {'storage': 'o', 'storage_offset': 0}),
                        {'kind': 'conv_direct', 'tile': F.direct_tiles(geometry(512))[0], 'block': 256}, True)
        blocked = [p for p in plans if p['kind'] == 'conv_tf32' and p.get('chunk') == 512]
        self.assertEqual({p['pass'] for p in blocked},
                         {'contraction.tf32_mma', 'contraction.tf32_window_prerounded', 'contraction.tf32_window_narrow'})

    def test_blocked_narrow_is_one_move_from_a_chunked_launch(self):
        # #1446: a chunked plain or pre-rounded launch reaches the blocked narrow launch in one move
        g = geometry(512)
        info = F.info_of(g, {'storage': 'x', 'storage_offset': 0}, {'storage': 'w', 'storage_offset': 0},
                         {'storage': 'b', 'storage_offset': 0}, {'storage': 'o', 'storage_offset': 0})
        for p in ('contraction.tf32_mma', 'contraction.tf32_window_prerounded'):
            plan = {'kind': 'conv_tf32', 'pass': p, 'grid': 216, 'block': 256, 'chunk': 128}
            moves = F.moves(info, plan, True)
            self.assertIn(dict(plan, chunk=512, **{'pass': 'contraction.tf32_window_narrow'}), moves, p)


class RowRunGate(unittest.TestCase):
    """#1446: the packed row-run move is offered on the measured geometries only, at any batch."""
    def test_measured_geometries(self):
        for ic, oc, hw, k, pad, batch in ((96, 256, 27, 5, 2, 1024), (256, 384, 13, 3, 1, 1024), (384, 384, 13, 3, 1, 1024),
                                          (384, 256, 13, 3, 1, 1024), (128, 256, 56, 3, 1, 8), (256, 256, 56, 3, 1, 8)):
            g = F.Geometry(batch, ic, oc, (hw, hw), (k, k), (1, 1), (pad, pad), (1, 1), 1, True)
            self.assertTrue(F.nhwc_row_run_ok(g), (ic, oc, hw))

    def test_other_geometries(self):
        for ic, oc, hw in ((512, 512, 28), (512, 512, 14), (64, 256, 63), (96, 208, 224), (256, 512, 28)):
            g = F.Geometry(10, ic, oc, (hw, hw), (3, 3), (1, 1), (1, 1), (1, 1), 1, True)
            self.assertFalse(F.nhwc_row_run_ok(g), (ic, oc, hw))

    def test_one_block_shapes_have_no_new_moves(self):
        for oc in (16, 64, 96, 128):
            g = geometry(oc)
            self.assertEqual(F.tf32_chunks(g), F.tf32_base_chunks(g), oc)
            self.assertEqual(F.tf32_blocked_plans(g), [], oc)


class OptOut(unittest.TestCase):
    def test_env_withholds_the_moves(self):
        saved = os.environ.get('KCERT_CONV_TF32_OCBLOCK')
        os.environ['KCERT_CONV_TF32_OCBLOCK'] = '0'
        try:
            G = importlib.reload(F)
            g = G.Geometry(10, 64, 512, (28, 28), (3, 3), (1, 1), (1, 1), (1, 1), 1, True)
            self.assertEqual(G.tf32_chunks(g), [64, 128])
            self.assertEqual(G.tf32_blocked_plans(g), [])
        finally:
            if saved is None:
                os.environ.pop('KCERT_CONV_TF32_OCBLOCK')
            else:
                os.environ['KCERT_CONV_TF32_OCBLOCK'] = saved
            importlib.reload(F)


if __name__ == '__main__':
    unittest.main()
