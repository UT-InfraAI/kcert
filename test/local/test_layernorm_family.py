"""CPU coverage of LayerNorm graph liveness, joins, source domains and ABI.

No CUDA import, build or execution is performed. Compiler admission/native
results are separate gates and are not implied by these generator tests.
"""
from __future__ import annotations

import copy
import gzip
import json
import os
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))
import extensions
import family_layernorm as F
import lower
import plans
from engine import Executor, graph_stage_info
import warp_row_layernorm_cases as cases


def fixture(rows=5, width=128):
    def value(shape, storage, offset=0):
        stride, pitch = [], 1
        for size in reversed(shape):
            stride.insert(0, pitch)
            pitch *= size
        return {'shape': shape, 'stride': stride, 'storage': storage, 'storage_offset': offset,
                'dtype': 'torch.float32', 'label': None}
    values = {'x': value([rows, width], 'sx', 3), 'gamma': value([width], 'sg', 2),
              'beta': value([width], 'sb', 4), 'y': value([rows, width], 'sy', 7),
              'mean': value([rows, 1], 'sm', 1), 'inverse': value([rows, 1], 'si', 5)}
    node = {'index': 4, 'op': F.OP, 'args': [{'tensor': 'x'}, [width], {'tensor': 'gamma'}, {'tensor': 'beta'}, 1e-5],
            'kwargs': {}, 'outputs': [{'tensor': name} for name in ('y', 'mean', 'inverse')]}
    graph = {'nodes': [node], 'values': values, 'outputs': [{'tensor': 'y'}], 'state_after': {}}
    return node, values, graph


class LayerNormFamilyTests(unittest.TestCase):
    def setUp(self):
        self.registry = patch.object(extensions, '_loaded', [F])
        self.registry.start()
        self.environment = patch.dict(os.environ, {}, clear=False)
        self.environment.start()
        os.environ.pop('KCERT_LAYERNORM_ROLE', None)

    def tearDown(self):
        self.environment.stop()
        self.registry.stop()

    def stage(self, graph=None, role='stats', width=128):
        node, values, original = fixture(width=width)
        if graph is not None:
            original = graph
        with patch.dict(os.environ, {'KCERT_LAYERNORM_ROLE': role}):
            result = F.info(F.layer_norm(node, values))
        return result, original

    def test_default_context_refuses_output_only_row_plan(self):
        stage, _ = self.stage()
        whole = F.whole_info(stage)
        self.assertFalse(whole['row_safe'])
        self.assertIsNone(F.whole_plan(whole))
        with self.assertRaises(lower.Unsupported):
            F.kernels(whole, F.row_default(128), [], whole['out'])

    def test_unused_auxiliaries_enable_nonempty_row_candidates_and_preserve_offsets(self):
        stage, graph = self.stage(role='whole')
        annotated = graph_stage_info(stage, graph)
        for key in ('family', 'out', 'out_elements', 'buffers', 'values'):
            self.assertEqual(annotated[key], stage[key])
        self.assertTrue(annotated['row_safe'])
        self.assertEqual(annotated['unwritten'], ['mean', 'inverse'])
        candidates = [plan for plan in F.moves(annotated, F.baseline(annotated), False)
                      if plan['kind'] == 'layernorm_row']
        self.assertTrue(candidates, 'row check must never pass vacuously')
        kernels, workspaces = F.kernels(annotated, candidates[0], [], annotated['out'])
        self.assertEqual(workspaces, {})
        self.assertEqual(kernels[0].arguments,
                         [('buffer', 'sx', 3), ('buffer', 'sg', 2), ('buffer', 'sb', 4),
                          ('buffer', 'sy', 7), ('integer', 5)])
        self.assertEqual(kernels[0].steps, [('loop.warp_row_layernorm', [], [32, 4], [])])
        self.assertEqual(F.numerics(candidates[0]), 'reordered')

    def test_auxiliary_reader_or_kwarg_refuses_join(self):
        for key in ('args', 'kwargs'):
            stage, graph = self.stage()
            consumer = {'index': 5, 'op': 'aten.add.Tensor', 'args': [], 'kwargs': {}}
            consumer[key] = [{'tensor': 'mean'}] if key == 'args' else {'input': {'tensor': 'inverse'}}
            graph['nodes'].append(consumer)
            safe = F.graph_info(stage, graph)
            self.assertFalse(safe['row_safe'])
            self.assertIsNone(F.whole_plan(F.whole_info(safe)))

    def test_model_output_or_persistent_state_refuses_join(self):
        for key in ('outputs', 'state_after'):
            for name in ('mean', 'inverse'):
                stage, graph = self.stage()
                graph[key] = {'tuple': [{'tensor': 'y'}, {'tensor': name}]}
                self.assertFalse(F.graph_info(stage, graph)['row_safe'])

    def test_storage_alias_observation_refuses_join(self):
        for observation in ('consumer', 'output', 'state', 'label'):
            stage, graph = self.stage()
            graph['values']['alias'] = dict(graph['values']['mean'], storage_offset=2)
            if observation == 'consumer':
                graph['nodes'].append({'index': 8, 'op': 'aten.sum.default', 'args': [{'tensor': 'alias'}]})
            elif observation == 'output':
                graph['outputs'] = [{'tensor': 'alias'}]
            elif observation == 'state':
                graph['state_after'] = {'cached': {'tensor': 'alias'}}
            else:
                graph['values']['alias']['label'] = 'state:cached'
            self.assertFalse(F.graph_info(stage, graph)['row_safe'], observation)

    def test_incomplete_or_mismatched_graph_context_refuses_join(self):
        stage, graph = self.stage()
        for context in (None, {}, {'nodes': []}, dict(graph, nodes=[])):
            self.assertFalse(F.graph_info(stage, context)['row_safe'])
        graph['values']['mean']['storage_offset'] += 1
        self.assertFalse(F.graph_info(stage, graph)['row_safe'])

    def test_generic_hook_cannot_change_stage_abi(self):
        stage, graph = self.stage()
        with patch.object(F, 'graph_info', lambda info, graph: dict(info, out=('wrong', 0))):
            with self.assertRaisesRegex(ValueError, 'out'):
                graph_stage_info(stage, graph)

    def executor(self, graph):
        executor = Executor.__new__(Executor)
        executor.sequence = [{'node': 4}, {'node': 4}]
        executor.graph = graph
        node, values = graph['nodes'][0], graph['values']
        executor.infos = [graph_stage_info(plans.stage_info(F.layer_norm(node, values, part=p)), graph) for p in (0, 1)]
        return executor

    def test_engine_join_requires_both_parts_and_auxiliary_liveness(self):
        _, _, graph = fixture()
        executor = self.executor(graph)
        config = [{'first': i, 'count': 1, 'plan': F.baseline(stage)} for i, stage in enumerate(executor.infos)]
        joined = executor.join(config, 0)
        self.assertIsNotNone(joined)
        self.assertEqual(len(joined), 1)
        self.assertEqual(joined[0]['count'], 2)
        self.assertEqual(joined[0]['plan']['kind'], 'layernorm_row')
        self.assertEqual(executor.group_out(joined[0]), (('sy', 7), 640))
        self.assertEqual(len(executor.group_kernels(joined[0])), 1)
        self.assertIsNone(executor.join(config[:1], 0))
        graph['outputs'].append({'tensor': 'inverse'})
        executor = self.executor(graph)
        self.assertIsNone(executor.join(config, 0))

    def test_serial_fallback_writes_saved_outputs_and_keeps_construction_order(self):
        stage, _ = self.stage(role='whole')
        baseline = F.baseline(stage)
        self.assertEqual(F.numerics(baseline), 'ordered')
        kernels, _ = F.kernels(stage, baseline, [], stage['out'])
        self.assertEqual(len(kernels), 2)
        self.assertEqual(kernels[0].arguments,
                         [('buffer', 'sx', 3), ('buffer', 'sm', 1), ('buffer', 'si', 5), ('integer', 5)])
        self.assertEqual(kernels[1].arguments[-2:], [('buffer', 'sy', 7), ('integer', 640)])
        self.assertEqual([a['writable'] for a in kernels[0].witness['allocations']], [False, True, True])
        self.assertIn(b'math.sqrt %shifted : f32', kernels[0].source)
        self.assertNotIn(b'rsqrt', b''.join(kernel.source for kernel in kernels))

    def test_shape_and_layout_refusals(self):
        self.assertEqual(F.row_shapes(768), [(16, 48), (32, 24)])
        stage, graph = self.stage(role='whole', width=768)
        stage = F.graph_info(stage, graph)
        with self.assertRaises(lower.Unsupported):
            F.kernels(stage, {'kind': 'layernorm_row', 'lanes': 8, 'steps': 96, 'warps': 4}, [], stage['out'])
        for mutation in ('layout', 'alias', 'affine', 'dtype', 'epsilon', 'offset', 'huge'):
            node, values, _ = fixture()
            # padded rows: neither contiguous nor a dense permutation (a dense permuted input such as
            # stride [1, 5] is packed row-major first; see test_dense_permuted_input_is_packed)
            if mutation == 'layout': values['x']['stride'] = [129, 1]
            elif mutation == 'alias': values['y']['storage'] = values['x']['storage']
            elif mutation == 'affine': values['gamma']['shape'] = [127]
            elif mutation == 'dtype': values['x']['dtype'] = 'torch.float16'
            elif mutation == 'epsilon': node['args'][4] = 1e-50
            elif mutation == 'offset': values['x']['storage_offset'] = -1
            else: values['x']['shape'] = [2**24, 128]
            with self.assertRaises(lower.Unsupported, msg=mutation):
                F.layer_norm(node, values)

    def test_dense_permuted_input_is_packed(self):
        node, values, _ = fixture()
        values['x']['stride'] = [1, 5]
        self.assertEqual(F.layer_norm(node, values).notes['pack'], {'shape': [5, 128], 'stride': [1, 5]})
        values['y']['stride'] = [1, 5]
        with self.assertRaises(lower.Unsupported):
            F.layer_norm(node, values)

    def test_raw_and_shifted_row_plans_are_explicit_reordered_neighbours(self):
        stage, graph = self.stage(role='whole')
        stage = F.graph_info(stage, graph)
        shifted = F.row_default(stage['width'])
        self.assertEqual(shifted['mean_order'], 'shifted')
        raw = dict(shifted, mean_order='raw')
        # raw fails the torch gate on well-conditioned inputs: offered only with KCERT_LAYERNORM_RAW=1
        self.assertNotIn(raw, F.moves(stage, shifted, False))
        old = F.RAW_ALLOWED
        F.RAW_ALLOWED = True
        try:
            self.assertIn(shifted, F.moves(stage, raw, False))
            self.assertIn(raw, F.moves(stage, shifted, False))
        finally:
            F.RAW_ALLOWED = old
        for plan in (raw, shifted):
            self.assertEqual(F.numerics(plan), 'reordered')
            kernels, _ = F.kernels(stage, plan, [], stage['out'])
            self.assertEqual(kernels[0].notes['mean_order'], plan['mean_order'])
            self.assertEqual(b'%anchor = memref.load' in kernels[0].source, plan['mean_order'] == 'shifted')
        legacy = dict(raw)
        legacy.pop('mean_order')
        self.assertEqual(F.kernels(stage, raw, [], stage['out'])[0][0].source,
                         F.kernels(stage, legacy, [], stage['out'])[0][0].source)


class LayerNormSourceTests(unittest.TestCase):
    def test_source_domains_and_guards(self):
        for lanes in (1, 2, 4, 8, 16, 32):
            source = cases.source(3, lanes * 2, lanes)
            self.assertIn(b'%rows: index', source)
            self.assertIn(b'math.sqrt %shifted : f32', source)
        for args in ((3, 768, 8), (3, 128, 3), (2**24, 128, 32), (0, 128, 32)):
            with self.assertRaises(ValueError): cases.source(*args)
        for epsilon in (0, -1, float('nan'), float('inf'), 1e-50, 1e100):
            with self.assertRaises(ValueError): cases.source(3, 128, 32, epsilon=epsilon)
        for active in (0, 1, 2, 3):
            caller = cases.caller(3, 128, active=active)
            self.assertEqual(caller['arguments'][-1], {'integer': active})
            self.assertEqual(caller['allocations'][3]['bytes'][-cases.GUARD:], [cases.POISON] * cases.GUARD)
        contract = cases.contract(3, 128)
        self.assertEqual(contract['separations'], [[0, 3], [1, 3], [2, 3]])
        self.assertEqual(cases.witness(3, 128)['arguments'][-1], {'integer': 0})

    def test_real_captured_graphs_have_safe_supported_layernorm_joins(self):
        # Captured artifacts are mutable outputs and may be absent on other
        # checkouts; when present, inspect every LayerNorm, not just one sample.
        artifact_root = ROOT / 'outputs'
        paths = [artifact_root / f'l3-cpu-start/graphs/{p:02d}-graph.json.gz' for p in (28, 31, 32, 44)]
        if not all(path.exists() for path in paths):
            self.skipTest('captured L3 graphs unavailable')
        expected = {28: (394, 512), 31: (32768, 128), 32: (20, 128), 44: (65536, 768)}
        with patch.object(extensions, '_loaded', [F]):
            for problem, path in zip(expected, paths):
                graph = json.load(gzip.open(path))
                nodes = [node for node in graph['nodes'] if node['op'] == F.OP]
                self.assertTrue(nodes)
                for node in nodes:
                    stage = F.info(F.layer_norm(node, graph['values']))
                    self.assertEqual((stage['rows'], stage['width']), expected[problem])
                    whole = F.whole_info(F.graph_info(stage, graph))
                    self.assertTrue(whole['row_safe'], (problem, node['index'], whole.get('row_refusal')))
                    plan = F.whole_plan(whole)
                    self.assertIsNotNone(plan)
                    self.assertTrue(F.kernels(whole, plan, [], whole['out'])[0])

    def test_shifted_source_is_explicit_and_raw_default_stays_raw(self):
        raw = cases.source(3, 128, 32)
        self.assertEqual(raw, cases.source(3, 128, 32, mean_order='raw'))
        self.assertNotIn(b'%anchor', raw)
        shifted = cases.source(3, 128, 32, mean_order='shifted')
        self.assertIn(b'%anchor_index = arith.addi %base, %zero : index', shifted)
        self.assertIn(b'%anchor = memref.load %x[%anchor_index]', shifted)
        self.assertIn(b'%sdelta0 = arith.subf %svalue0, %anchor : f32', shifted)
        self.assertIn(b'%mean = arith.addf %anchor, %mean_delta : f32', shifted)
        with self.assertRaises(ValueError):
            cases.source(3, 128, 32, mean_order='hidden')


if __name__ == '__main__':
    unittest.main()
