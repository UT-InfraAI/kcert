"""CPU checks of the #13 tuner fixes (maintainer, 2026-11-30; l3-autotune DESIGN.md, A100 TF32 catch-up).

- family_pool.moves: the plane-group counts also include the exact divisors outer/2, outer/4, outer/8 (fitted), so a
  stage of 8192 planes, which fit() clamps to 4095 groups at 16 tiles (a 2-plane straggler wave), reaches 2048
  groups at 16 tiles in one move and 4096 at 8 tiles in two. The baseline plan is unchanged.
- family_conv.TF32_GRIDS: conv_tf32 grid moves up to 3456 (moves only; tf32_plan's default grid stays 216).
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'bench/kernelbench/l3'))
import family_conv as F  # noqa: E402
import family_pool as P  # noqa: E402

# #13's average pool: 128 x 64 planes of 256 x 256, 2 x 2 window, stride 2 -> 128 x 128 outputs per plane
POOL13 = {'op': 'avg', 'n': 128, 'c': 64, 'h': 256, 'w': 256, 'oh': 128, 'ow': 128, 'window': [2, 2]}
RECORD = {'kind': 'pool', 'layout': 'plane', 'map': 'tiled', 'groups': 4095, 'block': 1024, 'tiles': 16,
          'launch': 'static_launch', 'narrow': True, 'omax': False, 'unroll': 4, 'out_unroll': 0}


def group_moves(info, plan):
    return {(p['groups'], p['tiles']) for p in P.moves(info, plan, True)
            if p['layout'] == plan['layout'] and p['map'] == 'tiled' and
            {k: v for k, v in p.items() if k not in ('groups', 'tiles')} ==
            {k: v for k, v in plan.items() if k not in ('groups', 'tiles')}}


class PoolDivisorGroups(unittest.TestCase):
    def test_baseline_unchanged(self):
        # baseline_plan is untouched: block 256 for 16,384 outputs, tiles min(64, 64), groups min(8192, 65535 // 64,
        # 8192 // 64) = 128 (the record's 4095 x 16 at block 1024 came from the search)
        base = P.baseline_plan(POOL13)
        self.assertEqual((base['groups'], base['tiles'], base['block']), (128, 64, 256))

    def test_divisors_offered(self):
        moves = group_moves(POOL13, RECORD)
        self.assertIn((2048, 16), moves)            # outer // 4, one move
        self.assertIn((1024, 16), moves)            # outer // 8
        self.assertNotIn((4096, 16), moves)         # fitted: GRID_LIMIT // 16 = 4095 (already the plan)

    def test_4096_at_8_tiles_in_two_moves(self):
        at8 = next(p for p in P.moves(POOL13, RECORD, True) if p['tiles'] == 8 and p['layout'] == 'plane'
                   and p['map'] == 'tiled' and p['block'] == RECORD['block'] and p['unroll'] == RECORD['unroll'])
        self.assertIn((4096, 8), group_moves(POOL13, at8))

    def test_every_move_fits_the_grid(self):
        for p in P.moves(POOL13, RECORD, True):
            if p.get('map') == 'tiled':
                self.assertLessEqual(p['groups'] * p['tiles'], P.GRID_LIMIT, p)

    def test_no_divisor_moves_when_outer_is_odd(self):
        # 3 x 5 = 15 planes: no exact halves, quarters or eighths, so the list is the pre-#13 one
        odd = dict(POOL13, n=3, c=5)
        plan = P.baseline_plan(odd)
        groups = {p['groups'] for p in P.moves(odd, plan, True) if p.get('layout') == plan['layout']
                  and p.get('map') == 'tiled' and p['tiles'] == plan['tiles'] and p['block'] == plan['block']}
        self.assertFalse(groups & {7, 3, 1}, groups)


class ConvTf32Grids(unittest.TestCase):
    def geometry(self):
        return F.Geometry(128, 32, 64, (256, 256), (1, 1), (1, 1), (0, 0), (1, 1), 1, False)

    def test_default_grid_unchanged(self):
        self.assertEqual(F.tf32_plan(self.geometry())['grid'], 216)

    def test_wide_grids_are_moves(self):
        g = self.geometry()
        info = F.info_of(g, {'storage': 'x', 'storage_offset': 0}, {'storage': 'w', 'storage_offset': 0}, None,
                         {'storage': 'o', 'storage_offset': 0})
        plan = dict(F.tf32_plan(g), grid=108)
        grids = {p['grid'] for p in F.moves(info, plan, True) if p['kind'] == 'conv_tf32' and
                 p['pass'] == plan['pass'] and p['chunk'] == plan['chunk']}
        self.assertTrue({216, 432, 864, 1728, 3456} <= grids, grids)
        self.assertTrue(all(1 <= x <= 65535 for x in F.TF32_GRIDS))


class ConvNarrowEntry(unittest.TestCase):
    """#1446 C (2026-11-30): a group on another conv lowering reaches the chunked launch on the narrow request in one
    move; the default plan and the plain chunked entry are unchanged."""

    def test_one_move_from_conv_gemm(self):
        g = F.Geometry(10, 64, 64, (56, 56), (3, 3), (1, 1), (1, 1), (1, 1), 1, True)
        info = F.info_of(g, {'storage': 'x', 'storage_offset': 0}, {'storage': 'w', 'storage_offset': 0},
                         {'storage': 'b', 'storage_offset': 0}, {'storage': 'o', 'storage_offset': 0})
        moves = F.moves(info, F.gemm_plan(g), True)
        self.assertIn(dict(F.tf32_plan(g), **{'pass': F.NARROW_PASS}), moves)
        self.assertIn(F.tf32_plan(g), moves)
        self.assertEqual(F.tf32_plan(g)['pass'], 'contraction.tf32_mma')

    def test_not_in_the_strict_track(self):
        g = F.Geometry(10, 64, 64, (56, 56), (3, 3), (1, 1), (1, 1), (1, 1), 1, True)
        info = F.info_of(g, {'storage': 'x', 'storage_offset': 0}, {'storage': 'w', 'storage_offset': 0},
                         {'storage': 'b', 'storage_offset': 0}, {'storage': 'o', 'storage_offset': 0})
        self.assertFalse(any(m['kind'] == 'conv_tf32' for m in F.moves(info, F.gemm_plan(g), False)))


import os  # noqa: E402

import family_bn as BN  # noqa: E402
import lower  # noqa: E402


def bn_info(n, c, h, w):
    notes = {'op': 'batch_norm', 'role': 'stats', 'n': n, 'c': c, 'h': h, 'w': w, 'momentum': 0.1, 'eps': 1e-5}
    return BN.make_info(notes, {k: (k, 0) for k in ('x', 'weight', 'bias', 'running_mean', 'running_var', 'out',
                                                    'save_mean', 'save_invstd')}, ['out', 'save_mean', 'save_invstd'])


BN_RECORD = {'kind': 'bn_stats', 'base': [256, 'two_pass', 'contiguous'], 'split': 2048, 'moments': 'shifted',
             'chunking': 'strided', 'map': 'tiled', 'block': 64, 'unroll': 0, 'reduce_unroll': 0}


class BnStrided4(unittest.TestCase):
    """'strided4' partials: quad q of every S quads, four adjacent words per fold step (one address computation per
    four words). The backend still emits four 32-bit loads (no 128-bit load: that needs a compiler change)."""

    def test_offered_for_13_with_both_unrolls(self):
        q = [m for m in BN.moves(bn_info(128, 32, 256, 256), BN_RECORD, True) if m.get('chunking') == 'strided4']
        self.assertEqual(sorted(m['unroll'] for m in q), [0, 4])
        self.assertTrue(all(BN.numerics(m) == 'reordered' for m in q))

    def test_not_offered_when_quads_do_not_tile(self):
        info = bn_info(10, 32, 7, 7)                     # H*W = 49
        plan = dict(BN_RECORD, split=10, base=[0, 'two_pass', 'contiguous'])
        self.assertFalse(any(m.get('chunking') == 'strided4' for m in BN.moves(info, plan, True)))
        with self.assertRaises(lower.Unsupported):
            BN.partials_source(info, 10, 'shifted', 'strided4')

    def test_flag_withholds(self):
        os.environ['KCERT_BN_STRIDED4'] = '0'
        try:
            self.assertFalse(any(m.get('chunking') == 'strided4'
                                 for m in BN.moves(bn_info(128, 32, 256, 256), BN_RECORD, True)))
        finally:
            del os.environ['KCERT_BN_STRIDED4']

    def test_baseline_unchanged(self):
        info = bn_info(128, 32, 256, 256)
        self.assertNotEqual(BN.baseline(info).get('chunking'), 'strided4')

    def test_quad_fold_order(self):
        # the four elements of a quad are folded in element order into each carry
        text = BN.partials_source(bn_info(128, 32, 256, 256), 2048, 'shifted', 'strided4')[0]
        order = [line.strip().split(' = ')[0] for line in text.splitlines() if 'arith.addf' in line]
        self.assertEqual(order, ['%p_s0', '%p_t0', '%p_s1', '%p_t1', '%p_s2', '%p_t2', '%p_next', '%p_next2'])
        for j in range(4):
            self.assertIn(f'%p_v{j} = memref.load %x[%p_a{j}]', text)

    def test_split_moves_from_strided4_fall_back_when_quads_do_not_tile(self):
        plan = dict(BN_RECORD, chunking='strided4')
        for m in BN.moves(bn_info(128, 32, 256, 256), plan, True):
            if m.get('chunking') == 'strided4':
                self.assertTrue(BN.quad_ok(bn_info(128, 32, 256, 256), m['split']), m)


if __name__ == '__main__':
    unittest.main()
