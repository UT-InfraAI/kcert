"""CPU checks of the Hopper strict FP32 GEMM moves of the Level 3 tuner (#1425, bench/kernelbench/l3).

On the h100@v0 bench profile the tuner offers the GH200 L2 FP32 GEMM schedules that the compiler admits at Level 3
(hopper_fp32): the 128 x 128 x 8 register tiles for the fused-epilogue tile GEMM and the split-K partials, and the
unbatched TN stagger-K8 ordered GEMM with the S = 1 reduce ('gemm_stagger'). On every other profile, and with
KCERT_L3_HOPPER_FP32=0, the moves and kernels are exactly the ones without the module, and the default plans are the
same everywhere. No CUDA import, build or execution.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))
import hopper_fp32  # noqa: E402
import lower  # noqa: E402
import plans  # noqa: E402


class Profile:
    """The bench profile (bench.common.target.PROFILE) and the module switches; WGMMA moves off throughout."""

    def __init__(self, name, fp32='1'):
        self.patches = (mock.patch.multiple(hopper_fp32.bench_target, PROFILE=name),
                        mock.patch.dict(os.environ, {'KCERT_L3_HOPPER_FP32': fp32, 'KCERT_L3_WGMMA': '0'}))

    def __enter__(self):
        for p in self.patches:
            p.__enter__()

    def __exit__(self, *exc):
        for p in reversed(self.patches):
            p.__exit__(*exc)


def gemm_info(m, n, k, b_transposed=True):
    return {'family': 'gemm', 'm': m, 'n': n, 'k': k, 'b_transposed': b_transposed, 'a': ('sa', 0), 'b': ('sb', 0),
            'out': ('sc', 0), 'bias': ('sbias', 0), 'out_elements': m * n}


# the L3 GEMM layers of #1 / #2 / #33 / #3 (M = 128 / 256 / 1024), #5's classifier, a skinny one, a row-major B
CASES = [gemm_info(128, 16384, 16384), gemm_info(128, 8192, 16384), gemm_info(128, 32768, 32768),
         gemm_info(256, 16384, 32768), gemm_info(1024, 1024, 1024), gemm_info(1024, 4096, 9216),
         gemm_info(10, 1000, 4096), gemm_info(1024, 1024, 1024, False)]
BASE = {'kind': 'gemm_tiles', 'tile': list(lower.GEMM_TILE)}
STAGGER = {'kind': 'gemm_stagger', 'tile': [128, 128, 8, 64, 64, 4, 2], 'block': 256}
NEW_TILES = [[128, 128, 8, 32, 64, 4, 2], [128, 128, 8, 64, 64, 4, 2]]


def starts(info):
    """The moves of the baseline and of a split-K plan (both tracks)."""
    split = {'kind': 'gemm_splitk', 'body': 'fma', 'slices': 2, 'partials': [64, 64, 16, 32, 32, 4, 1],
             'reduce': [2, 256]}
    return {f'{name}-{tf32}': plans.plan_moves(info, plan, tf32=tf32)
            for name, plan in (('base', BASE), ('split', split)) for tf32 in (False, True)}


def added(moves):
    """A move this module adds: a gemm_stagger plan, or a tile / partials tile of NEW_TILES."""
    return (moves['kind'] == 'gemm_stagger' or moves.get('tile') in NEW_TILES or moves.get('partials') in NEW_TILES)


class OffH100Unchanged(unittest.TestCase):
    def test_disabled(self):
        for name, fp32 in (('a100@v0', '1'), ('h100@v0', '0')):
            with Profile(name, fp32):
                self.assertFalse(hopper_fp32.enabled())
                self.assertEqual(hopper_fp32.tiles(), [])
                for info in CASES:
                    for moves in starts(info).values():
                        self.assertFalse([p for p in moves if added(p)], (name, info))

    def test_a100_moves_are_the_h100_moves_without_the_module(self):
        for info in CASES:
            with Profile('a100@v0'):
                a100 = starts(info)
            with Profile('h100@v0', fp32='0'):
                off = starts(info)
            with Profile('h100@v0'):
                on = starts(info)
            # the #1472 S2 move (small-64x64w2) is an sm_80 schedule, offered on a100@v0 only (plans.small_ok)
            self.assertFalse([p for moves in (*off.values(), *on.values()) for p in moves
                              if p.get('schedule') == plans.SMALL])
            a100 = {key: [p for p in moves if p.get('schedule') != plans.SMALL] for key, moves in a100.items()}
            self.assertEqual(json.dumps(a100, sort_keys=True), json.dumps(off, sort_keys=True))
            for key in on:                    # the module only adds moves, after the existing ones
                self.assertEqual([p for p in on[key] if not added(p)], off[key], (info['m'], info['n'], key))

    def test_default_plans_unchanged(self):
        for info in CASES:
            with Profile('a100@v0'):
                a100 = plans.baseline(info)
            with Profile('h100@v0'):
                h100 = plans.baseline(info)
            self.assertEqual(a100, h100)
            self.assertEqual(h100, BASE)

    def test_existing_kernels_unchanged(self):
        info = CASES[0]
        with Profile('a100@v0'):
            candidates = plans.plan_moves(info, BASE, tf32=False)[:16]
            keys_a = [[k.key() for k in plans.kernels(info, p, ['relu'], info['out'])[0]] for p in candidates]
        with Profile('h100@v0'):
            keys_h = [[k.key() for k in plans.kernels(info, p, ['relu'], info['out'])[0]] for p in candidates]
        self.assertEqual(keys_a, keys_h)


class H100Moves(unittest.TestCase):
    def test_tiles_after_the_existing_ones(self):
        info = gemm_info(128, 16384, 16384)
        with Profile('h100@v0'):
            moves = plans.plan_moves(info, BASE, tf32=False)
            split = plans.plan_moves(info, {'kind': 'gemm_splitk', 'body': 'fma', 'slices': 2,
                                            'partials': [64, 64, 16, 32, 32, 4, 1], 'reduce': [2, 256]}, tf32=False)
        tiles = [p['tile'] for p in moves if p['kind'] == 'gemm_tiles']
        self.assertEqual(tiles[-2:], NEW_TILES)
        partials = [p['partials'] for p in split if p['kind'] == 'gemm_splitk' and p['slices'] == 2]
        for tile in NEW_TILES:
            self.assertIn(tile, partials)        # the 2-slice split-K of the #1382 proxy (256 CTAs on 132 SMs)
        # the first split-K move still starts at the first admissible existing tile; the 2-slice 128 x 128 x 8
        # split-K at each new tile is a start of its own (from any plan that is not a strict split-K)
        fma = [p for p in moves if p['kind'] == 'gemm_splitk' and p['body'] == 'fma']
        self.assertEqual(fma[0]['partials'], [64, 64, 16, 32, 32, 4, 1])
        self.assertEqual([p for p in fma if p['partials'] in NEW_TILES],
                         [{'kind': 'gemm_splitk', 'body': 'fma', 'slices': 2, 'partials': t, 'reduce': [2, 256]}
                          for t in NEW_TILES])
        with Profile('h100@v0'):
            self.assertFalse([p for p in plans.plan_moves(gemm_info(1024, 1024, 1024, False), BASE, tf32=False)
                              if p['kind'] == 'gemm_splitk' and p.get('partials') in NEW_TILES])
            self.assertFalse([p for p in plans.plan_moves(gemm_info(128, 16384, 16383), BASE, tf32=False)
                              if p['kind'] == 'gemm_splitk' and p.get('slices') == 2 and p.get('partials') in NEW_TILES])

    def test_stagger_offered_for_linear_layers(self):
        with Profile('h100@v0'):
            for info in CASES[:6]:
                for tf32 in (False, True):
                    self.assertIn(STAGGER, plans.plan_moves(info, BASE, tf32=tf32))
            for info in (gemm_info(10, 1000, 4096), gemm_info(1024, 1024, 1024, False), gemm_info(128, 64, 512)):
                self.assertNotIn('gemm_stagger', {p['kind'] for p in plans.plan_moves(info, BASE, tf32=False)})
            moves = plans.plan_moves(CASES[0], STAGGER, tf32=False)
        self.assertEqual(sorted(p['block'] for p in moves if p['kind'] == 'gemm_stagger'), [128, 512, 1024])
        self.assertIn(BASE['kind'], {p['kind'] for p in moves})          # and back out to the other GEMM plans

    def test_stagger_kernels(self):
        info = gemm_info(256, 16384, 32768)                               # #33's i2h layer
        with Profile('h100@v0'):
            (gemm, reduce), workspaces = plans.kernels(info, STAGGER, ['relu'], info['out'])
        (name, words), = workspaces.items()
        self.assertEqual(words, 256 * 16384)
        self.assertEqual(gemm.steps, [('contraction.ordered_fp32_tiles', [], [128, 128, 8, 64, 64, 4, 2], ['stagger-k8'])])
        self.assertEqual(gemm.policy, 'exact')
        self.assertEqual(gemm.arguments, [('buffer', 'sa', 0), ('buffer', 'sb', 0), ('buffer', name, 0),
                                          ('integer', 256), ('integer', 16384), ('integer', 32768)])
        # an unbatched transposed-B ordered GEMM: gt_stagger_k8_validb needs batch_rows = 0
        source = gemm.source.decode()
        self.assertNotIn('%rb', source)
        self.assertIn('%pb = arith.constant 32768 : index', source)
        self.assertIn('math.fma %av, %bv, %carry', source)
        self.assertEqual(gemm.contract['schema'], 'kcert.source-contract/v1')
        self.assertEqual(reduce.arguments[:3], [('buffer', name, 0), ('buffer', 'sc', 0), ('buffer', 'sbias', 0)])
        self.assertIn('arith.cmpf ole', reduce.source.decode())           # the fused ReLU tail
        self.assertEqual(plans.numerics(STAGGER), 'ordered')
        with Profile('h100@v0'):
            other = plans.kernels(info, dict(STAGGER, block=512), ['relu'], info['out'])[0]
            self.assertRaises(lower.Unsupported, plans.kernels, info, dict(STAGGER, tile=NEW_TILES[0]), [], info['out'])
            self.assertRaises(lower.Unsupported, plans.kernels, gemm_info(1024, 1024, 1024, False), STAGGER, [],
                              info['out'])
        self.assertEqual(other[0].key(), gemm.key())                      # the reduce block only moves the reduce
        self.assertNotEqual(other[1].key(), reduce.key())


if __name__ == '__main__':
    unittest.main()
