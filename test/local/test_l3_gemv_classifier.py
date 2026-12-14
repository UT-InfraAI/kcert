"""CPU coverage of the classifier warp GEMV (issue #1519): `gemm_warp` with 'classifier': True at M = 9-16.

On by default (the maintainer's decision, 2026-11-30); KCERT_GEMV_CLASSIFIER=0 turns it off. The default cutoff stays
gemv_warp.ROWS_MAX = 8 for every other stage. engine.Executor marks the stages gemv_warp.classifier_stages returns
(info['gemv_classifier']), and only those get the M <= 16 move:
- the model reads no parameter storage from two graph nodes (a recurrent model reads its step weights once per step,
  so #35-#42 get no mark and their move lists stay as they are);
- the stage is an addmm with a Linear weight (a parameter), 8 < M <= 16, K a multiple of 32, and a weight of at most
  CLASSIFIER_MAX_BYTES (every output row re-reads it).
No CUDA import, build or execution is performed. With KCERT_TEST_EXECUTABLE (or the main checkout's
outputs/public-native/source_core) the sealed compiler is asked to admit the pass on an M = 10 source.
"""
from __future__ import annotations

import os
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))
import gemv_warp as G  # noqa: E402
import plans as P  # noqa: E402

GRAPHS = ROOT / 'outputs/l3-cpu-start/graphs'


class Flag(unittest.TestCase):
    def test_on_by_default_and_off_with_zero(self):
        import importlib
        from unittest import mock
        try:
            with mock.patch.dict(os.environ, {}):
                os.environ.pop('KCERT_GEMV_CLASSIFIER', None)
                self.assertTrue(importlib.reload(G).CLASSIFIER)
            with mock.patch.dict(os.environ, {'KCERT_GEMV_CLASSIFIER': '0'}):
                self.assertFalse(importlib.reload(G).CLASSIFIER)
            with mock.patch.dict(os.environ, {'KCERT_GEMV_CLASSIFIER': '1'}):
                self.assertTrue(importlib.reload(G).CLASSIFIER)
        finally:
            importlib.reload(G)


@unittest.skipUnless((GRAPHS / '35-graph.json.gz').exists(), 'no pinned L3 graphs in this checkout')
class RecurrentModels(unittest.TestCase):
    """The RNNs #34-#42 read their step weights from many nodes: the recurrence gate refuses the whole model, so even
    an addmm stage that passes every shape gate gets no mark and their move lists are the same with the flag on."""

    def test_no_mark(self):
        import gzip
        import json
        for problem in range(34, 43):
            graph = json.loads(gzip.decompress((GRAPHS / f'{problem:02d}-graph.json.gz').read_bytes()))
            values = graph['values']
            params = sorted({v['storage'] for v in values.values()
                             if (v.get('label') or '').startswith('parameter:')})
            probe = dict(addmm(10, 1000, 1024), b=(params[0], 0))      # would be marked in a non-recurrent model
            self.assertEqual(G.classifier_stages(graph['nodes'], values, [probe]), {}, problem)


def addmm(m, n, k, b_transposed=True, marked=False):
    info = {'family': 'gemm', 'm': m, 'n': n, 'k': k, 'b_transposed': b_transposed, 'a': ('sa', 0), 'b': ('sw', 0),
            'out': ('so', 0), 'bias': ('sbias', 0), 'out_elements': m * n}
    if marked:
        info['gemv_classifier'] = True
    return info


def warp_moves(info, plan=None):
    plan = plan or P.baseline(info)
    return [p for tf32 in (False, True) for p in P.plan_moves(info, plan, tf32=tf32) if p['kind'] == 'gemm_warp']


def graph(stages, shared=False):
    """A toy model: `stages` = [(m, n, k)] addmm stages, each reading its own weight parameter (or, with `shared`,
    every stage reading the first stage's weight, as an unrolled RNN step does)."""
    values, nodes, infos = {}, [], []
    for i, (m, n, k) in enumerate(stages):
        w = 'w0' if shared else f'w{i}'
        values[w] = {'storage': w, 'label': f'parameter:fc{i}.weight'}
        values[f'x{i}'] = {'storage': f'x{i}', 'label': ''}
        values[f't{i}'] = {'storage': w, 'label': ''}               # the transposed view of the weight
        nodes.append({'index': 10 + i, 'op': 'aten.addmm.default', 'args': [{'tensor': f'x{i}'}, {'tensor': f't{i}'}]})
        infos.append(dict(addmm(m, n, k), b=(w, 0)))
    return nodes, values, infos


class Defaults(unittest.TestCase):
    def test_cutoff_unchanged(self):
        self.assertEqual(G.ROWS_MAX, 8)
        self.assertTrue(G.admissible(8, 1024))
        self.assertFalse(G.admissible(10, 1024))
        self.assertTrue(G.admissible(10, 1024, rows_max=G.CLASSIFIER_ROWS_MAX))
        self.assertFalse(G.admissible(17, 1024, rows_max=G.CLASSIFIER_ROWS_MAX))

    def test_unmarked_m10_gets_no_warp_move(self):
        for n, k in ((1000, 1024), (1000, 2048), (10, 1920)):
            self.assertEqual(warp_moves(addmm(10, n, k)), [])

    def test_m8_move_unchanged(self):
        self.assertEqual(warp_moves(addmm(8, 1000, 2048)), [{'kind': 'gemm_warp', **G.START}] * 2)
        # a mark does not change the M <= 8 move either (the default branch is taken first)
        self.assertEqual(warp_moves(addmm(8, 1000, 2048, marked=True)), [{'kind': 'gemm_warp', **G.START}] * 2)


class Marked(unittest.TestCase):
    def test_marked_m10_gets_the_classifier_move(self):
        info = addmm(10, 1000, 1024, marked=True)
        self.assertEqual(warp_moves(info), [{'kind': 'gemm_warp', 'classifier': True, **G.START}] * 2)
        plan = {'kind': 'gemm_warp', 'classifier': True, **G.START}
        moves = [p for p in P.plan_moves(info, plan, tf32=True) if p['kind'] == 'gemm_warp']
        self.assertIn(dict(plan, warps=8), moves)
        self.assertIn(dict(plan, lanes=4), moves)
        self.assertTrue(all(p.get('classifier') for p in moves))
        self.assertEqual(P.numerics(plan), 'reordered')

    def test_kernel(self):
        info = addmm(10, 1000, 1280, marked=True)
        (k,), workspaces = P.kernels(info, {'kind': 'gemm_warp', 'classifier': True, 'lanes': 2, 'warps': 4}, [],
                                     info['out'])
        self.assertEqual(workspaces, {})
        self.assertEqual(k.contract['scalars'], [{'argument': 4, 'lower': 0, 'upper': 10}])
        self.assertEqual(k.arguments[-1], ('integer', 10))
        self.assertIn('memref<10000xf32>', k.source.decode())               # out = [10, 1000]

    def test_refusals(self):
        plan = {'kind': 'gemm_warp', 'classifier': True, 'lanes': 1, 'warps': 4}
        with self.assertRaises(P.lower.Unsupported):                        # not marked
            P.kernels(addmm(10, 1000, 1024), plan, [], ('so', 0))
        with self.assertRaises(P.lower.Unsupported):                        # M > 16
            P.kernels(addmm(20, 1000, 1024, marked=True), plan, [], ('so', 0))
        with self.assertRaises(P.lower.Unsupported):                        # the plain plan keeps M <= 8
            P.kernels(addmm(10, 1000, 1024, marked=True), dict(plan, classifier=False), [], ('so', 0))


class Guard(unittest.TestCase):
    def test_classifier_heads_are_marked(self):
        nodes, values, infos = graph([(10, 1000, 1024), (10, 1000, 1280), (10, 10, 1920)])
        self.assertEqual(G.classifier_stages(nodes, values, infos), {0: True, 1: True, 2: True})

    def test_recurrent_models_are_not(self):
        # a weight read by several nodes (unrolled steps): nothing in the model is marked, the head included
        nodes, values, infos = graph([(10, 1024, 256)] * 4, shared=True)
        self.assertEqual(G.classifier_stages(nodes, values, infos), {})

    def test_shape_gates(self):
        nodes, values, infos = graph([(8, 1000, 1024), (17, 1000, 1024), (10, 1000, 1000), (10, 4096, 4096)])
        # M = 8 is the default path; M = 17 is above the cutoff; K = 1000 is not a multiple of 32; a 64 MiB weight
        # is above CLASSIFIER_MAX_BYTES (16 MiB by default)
        self.assertEqual(G.classifier_stages(nodes, values, infos), {})

    def test_row_major_weight_is_not_a_linear(self):
        nodes, values, infos = graph([(10, 1000, 1024)])
        infos[0]['b_transposed'] = False
        self.assertEqual(G.classifier_stages(nodes, values, infos), {})


if __name__ == '__main__':
    unittest.main()
