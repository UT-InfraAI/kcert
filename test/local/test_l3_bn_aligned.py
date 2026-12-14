"""CPU checks of the #1502 changes. (1) strided4 at the nearest quad-tiling split in one move, where the plan's split
does not tile into quads (#8: S = 1024, chunks of 490). (2) The hook: a 'strided4' BN-statistics plan with 'aligned': 16 declares x 16-byte aligned in the
partials kernel's caller contract (the contract-facts emission then assumes it and the backend merges each quad's four
loads into one 128-bit load), and the launch checks the actual pointer (lower.check_alignment). No move offers it:
the study (l3-autotune DESIGN.md, Issue #1502) measured no gain worth a move. Default plans and contracts unchanged.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'bench/kernelbench/l3'))
import os  # noqa: E402

import family_bn as BN  # noqa: E402
import lower  # noqa: E402


def bn_info(n, c, h, w, x_offset=0):
    notes = {'op': 'batch_norm', 'role': 'stats', 'n': n, 'c': c, 'h': h, 'w': w, 'momentum': 0.1, 'eps': 1e-5}
    buffers = {k: (k, 0) for k in ('x', 'weight', 'bias', 'running_mean', 'running_var', 'out', 'save_mean',
                                   'save_invstd')}
    buffers['x'] = ('x', x_offset)
    return BN.make_info(notes, buffers, ['out', 'save_mean', 'save_invstd'])


PLAN = {'kind': 'bn_stats', 'base': [256, 'two_pass', 'contiguous'], 'split': 2048, 'moments': 'shifted',
        'chunking': 'strided4', 'map': 'tiled', 'block': 64, 'unroll': 4, 'reduce_unroll': 0}


def alignments(kernel):
    return [b['alignment'] for b in kernel.contract['buffers']]


class Aligned(unittest.TestCase):
    def test_default_contract_unchanged(self):
        kernels, _ = BN.kernels(bn_info(128, 32, 256, 256), PLAN, [], ('out', 0))
        self.assertTrue(all(a == 4 for k in kernels for a in alignments(k)))

    def test_aligned_declares_x_only_on_the_partials(self):
        plain, _ = BN.kernels(bn_info(128, 32, 256, 256), PLAN, [], ('out', 0))
        kernels, _ = BN.kernels(bn_info(128, 32, 256, 256), dict(PLAN, aligned=16), [], ('out', 0))
        self.assertEqual(alignments(kernels[0])[0], 16)
        self.assertTrue(all(a == 4 for a in alignments(kernels[0])[1:]))
        for k, p in zip(kernels[1:], plain[1:]):
            self.assertEqual(k.key(), p.key())                            # the reduce and update are untouched
        self.assertEqual(kernels[0].source, plain[0].source)             # same fold, same order
        self.assertNotEqual(kernels[0].key(), plain[0].key())
        self.assertEqual(BN.numerics(dict(PLAN, aligned=16)), BN.numerics(PLAN))

    def test_refusals(self):
        with self.assertRaises(lower.Unsupported):                       # not strided4
            BN.kernels(bn_info(128, 32, 256, 256), dict(PLAN, chunking='strided', aligned=16), [], ('out', 0))
        with self.assertRaises(lower.Unsupported):                       # x at an odd element offset
            BN.kernels(bn_info(128, 32, 256, 256, x_offset=2), dict(PLAN, aligned=16), [], ('out', 0))
        with self.assertRaises(lower.Unsupported):                       # only 16 is a declared width
            BN.kernels(bn_info(128, 32, 256, 256), dict(PLAN, aligned=8), [], ('out', 0))

    def test_no_move_offers_it(self):
        for plan in (PLAN, dict(PLAN, chunking='strided')):
            self.assertFalse(any(m.get('aligned') for m in BN.moves(bn_info(128, 32, 256, 256), plan, True)))


# #8's BN statistics record (A100 and GH200): S = 1024 strided, 501,760 values per channel -> chunks of 490
REC8 = {'kind': 'bn_stats', 'base': [256, 'two_pass', 'contiguous'], 'split': 1024, 'moments': 'shifted',
        'chunking': 'strided', 'map': 'tiled', 'block': 32, 'unroll': 0, 'reduce_unroll': 0, 'fused_update': True}


class QuadSplitMove(unittest.TestCase):
    def test_strided4_at_the_nearest_quad_split(self):
        info = bn_info(10, 64, 224, 224)
        self.assertFalse(BN.quad_ok(info, 1024))
        q = [m for m in BN.moves(info, REC8, True) if m.get('chunking') == 'strided4']
        self.assertEqual(q, [dict(REC8, split=512, chunking='strided4')])
        self.assertEqual(BN.numerics(q[0]), 'reordered')
        BN.kernels(info, q[0], [], ('out', 0))                          # it lowers

    def test_withheld_and_unchanged_elsewhere(self):
        info = bn_info(10, 64, 224, 224)
        os.environ['KCERT_BN_STRIDED4'] = '0'
        try:
            self.assertFalse(any(m.get('chunking') == 'strided4' for m in BN.moves(info, REC8, True)))
        finally:
            del os.environ['KCERT_BN_STRIDED4']
        # a quad-tiling split keeps the same-split strided4 moves (#13) and gets no other split for it
        q = [m for m in BN.moves(bn_info(128, 32, 256, 256), dict(PLAN, chunking='strided', unroll=0), True)
             if m.get('chunking') == 'strided4']
        self.assertEqual(sorted((m['split'], m['unroll']) for m in q), [(2048, 0), (2048, 4)])
        self.assertNotEqual(BN.baseline(info).get('chunking'), 'strided4')


class LaunchCheck(unittest.TestCase):
    def test_check_alignment(self):
        kernels, _ = BN.kernels(bn_info(128, 32, 256, 256), dict(PLAN, aligned=16), [], ('out', 0))
        k = kernels[0]
        lower.check_alignment(k, 0, 0x7f0000001000, 4)                    # aligned: passes
        with self.assertRaises(AssertionError):
            lower.check_alignment(k, 0, 0x7f0000001004, 4)                # 4-byte aligned only
        lower.check_alignment(k, 1, 0x7f0000001004, 4)                    # argument 1 declares 4: not checked
        plain, _ = BN.kernels(bn_info(128, 32, 256, 256), PLAN, [], ('out', 0))
        lower.check_alignment(plain[0], 0, 0x7f0000001004, 4)            # the default contract never raises


if __name__ == '__main__':
    unittest.main()
