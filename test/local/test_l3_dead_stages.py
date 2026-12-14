"""Level 3 tuner: dead-stage elimination (lower.eliminate_dead_stages, #1377) and the remap of configurations saved
before it (lower.remap_groups).

#31 (VisionAttention) calls nn.MultiheadAttention with need_weights=True: the construction computes the head mean of
the attention weights (aten.mean.dim, 7.46 ms of a 174 ms route) and the model discards it. A stage is dropped only
when no other stage touches what it writes and the model neither returns nor binds it.
"""
import gzip
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TUNER = ROOT / 'bench/kernelbench/l3'
for path in (str(ROOT), str(TUNER)):
    if path not in sys.path:
        sys.path.insert(0, path)

import lower  # noqa: E402

CONSTRUCTIONS = ROOT / 'outputs/l3-source-constructions/models'
GRAPHS = ROOT / 'outputs/l3-cpu-start/graphs'


def value(storage, label=None, n=4):
    return {'shape': [n], 'stride': [1], 'storage_offset': 0, 'storage': storage, 'dtype': 'torch.float32',
            'label': label}


def node(index, op, args, out, **extra):
    outputs = [{'tensor': o} for o in out] if isinstance(out, list) else {'tensor': out}
    return dict({'index': index, 'op': op, 'args': [{'tensor': a} if isinstance(a, str) else a for a in args],
                 'kwargs': {}, 'outputs': outputs, 'writes_arguments': []}, **extra)


def model(extra_nodes=(), outputs='z', state_after=None, scratch=False):
    """x (input) -> y = relu(x) -> z = relu(y) (output); y -> m = mean(y) -> r = relu(m), which nothing reads."""
    values = {'x': value('sx', 'input:0'), 'y': value('sy'), 'z': value('sz'), 'm': value('sm', n=1),
              'r': value('sr', n=1)}
    nodes = [node(1, 'aten.relu.default', ['x'], 'y'), node(2, 'aten.mean.dim', ['y', [0]], 'm'),
             node(3, 'aten.relu.default', ['m'], 'r'), node(4, 'aten.relu.default', ['y'], 'z'), *extra_nodes]
    for n in extra_nodes:
        for name in lower.refs_of(n['outputs']):
            values.setdefault(name, value('s' + name))
    sequence = []
    for n in nodes:
        storages = sorted({values[a['tensor']]['storage'] for a in n['args'] if isinstance(a, dict) and 'tensor' in a} |
                          {values[o]['storage'] for o in lower.refs_of(n['outputs'])})
        sequence.append({'node': n['index'], 'kernel': None, 'count': 4, 'offsets': [], 'storages': storages})
    if scratch:      # a two-part node (statistics, then apply) sharing a scratch storage, as softmax
        sequence[1:2] = [dict(sequence[1], storages=sequence[1]['storages'] + ['stats']),
                         dict(sequence[1], storages=sequence[1]['storages'] + ['stats'])]
    storages = {s: {'dtype': 'torch.float32', 'elements': 4} for s in {v['storage'] for v in values.values()} | {'stats'}}
    record = {'sequence': sequence, 'storages': storages, 'outputs': {'tensor': outputs} if outputs else {},
              'state_after': state_after or {}, 'values': {}}
    return record, {n['index']: n for n in nodes}, values


def ops(record, nodes):
    return [nodes[s['node']]['op'] for s in record['sequence']]


class DeadStages(unittest.TestCase):
    def test_drops_unread_chain(self):
        record, nodes, values = model()
        self.assertEqual(lower.eliminate_dead_stages(record, nodes, values), 2)
        self.assertEqual([s['node'] for s in record['sequence']], [1, 4])
        self.assertNotIn('sm', record['storages'])
        self.assertNotIn('sr', record['storages'])
        self.assertIn('sy', record['storages'])

    def test_keeps_model_output(self):
        record, nodes, values = model(outputs='r')       # then z is the unread one
        self.assertEqual(lower.eliminate_dead_stages(record, nodes, values), 1)
        self.assertEqual([s['node'] for s in record['sequence']], [1, 2, 3])

    def test_keeps_returned_state_and_bound_values(self):
        record, nodes, values = model(state_after={'buffer': {'tensor': 'r'}})
        self.assertEqual(lower.eliminate_dead_stages(record, nodes, values), 0)
        record, nodes, values = model()
        values['r']['label'] = 'buffer:running'          # r is bound, and the mean is r's input
        self.assertEqual(lower.eliminate_dead_stages(record, nodes, values), 0)
        self.assertEqual([s['node'] for s in record['sequence']], [1, 2, 3, 4])

    def test_keeps_in_place_and_self_reading(self):
        record, nodes, values = model([node(5, 'aten.relu_.default', ['m'], 'm', writes_arguments=[0])])
        dropped = lower.eliminate_dead_stages(record, nodes, values)
        self.assertIn(5, [s['node'] for s in record['sequence']])      # in place: never dropped
        self.assertIn(2, [s['node'] for s in record['sequence']])      # its storage is touched by the in-place stage
        self.assertEqual(dropped, 1)                                   # r = relu(m) only

    def test_shared_storage_is_live(self):
        # another stage writing a different view of r's storage keeps r's producer
        record, nodes, values = model()
        values['r2'] = dict(value('sr', n=1))
        extra = node(6, 'aten.relu.default', ['z'], 'r2')
        nodes[6] = extra
        record['sequence'].append({'node': 6, 'kernel': None, 'count': 1, 'offsets': [], 'storages': ['sz', 'sr']})
        lower.eliminate_dead_stages(record, nodes, values)
        self.assertIn(3, [s['node'] for s in record['sequence']])

    def test_two_part_node(self):
        record, nodes, values = model(scratch=True)
        self.assertEqual(lower.eliminate_dead_stages(record, nodes, values), 3)
        self.assertEqual([s['node'] for s in record['sequence']], [1, 4])
        self.assertNotIn('stats', record['storages'])
        record, nodes, values = model(outputs='m', scratch=True)
        self.assertEqual(lower.eliminate_dead_stages(record, nodes, values), 2)
        self.assertEqual([s['node'] for s in record['sequence']], [1, 2, 2])
        self.assertIn('stats', record['storages'])

    def test_external_rng_kept(self):
        record, nodes, values = model([node(7, 'aten.randn.default', [[4]], 'q')])
        record['external_rng'] = [{'node': 7}]
        record['values'] = {'random_samples_7': {'storage': 'sq'}}
        lower.eliminate_dead_stages(record, nodes, values)
        self.assertIn(7, [s['node'] for s in record['sequence']])

    def test_remap(self):
        record, nodes, values = model()
        before = lower.stages(record['sequence'], nodes)[0]
        lower.eliminate_dead_stages(record, nodes, values)
        after = lower.stages(record['sequence'], nodes)[0]
        groups = [{'first': 0, 'count': 1, 'plan': 'a'}, {'first': 1, 'count': 1, 'plan': 'b'},
                  {'first': 2, 'count': 1, 'plan': 'c'}, {'first': 3, 'count': 1, 'plan': 'd'}]
        self.assertEqual(lower.remap_groups(groups, before, after),
                         [{'first': 0, 'count': 1, 'plan': 'a'}, None, None, {'first': 1, 'count': 1, 'plan': 'd'}])
        self.assertEqual(lower.remap_groups([{'first': 1, 'count': 2, 'plan': 'b'}], before, after), [None])
        with self.assertRaises(ValueError):          # a group fusing a live stage with dead ones
            lower.remap_groups([{'first': 2, 'count': 2, 'plan': 'c'}], before, after)


@unittest.skipUnless((CONSTRUCTIONS / '31-sources.json.gz').exists(), 'no Level 3 construction records')
class VisionAttention(unittest.TestCase):
    def load(self, dead):
        record = json.load(gzip.open(CONSTRUCTIONS / '31-sources.json.gz'))
        graph = json.loads(gzip.decompress((GRAPHS / '31-graph.json.gz').read_bytes()))
        nodes = {n['index']: n for n in graph['nodes']}
        rewrites = lower.rewrite_record(record, nodes, graph['values'], dead=dead)
        return record, nodes, rewrites, lower.stages(record['sequence'], nodes, graph['values'])[0]

    def test_drops_the_weight_mean_only(self):
        record, nodes, rewrites, after = self.load(True)
        _, _, _, before = self.load(False)
        self.assertEqual(rewrites['dead'], 1)
        dropped = [s for s in before if (s['node'], 0) not in set(lower.stage_keys(after))]
        self.assertEqual([nodes[s['node']]['op'] for s in dropped], ['aten.mean.dim'])
        self.assertEqual(len(after), len(before) - 1)
        self.assertNotIn(dropped[0]['storages'][-1], record['storages'])     # the 2 GiB [2, 16384, 16384] mean
        self.assertIn('aten.bmm.default', [nodes[s['node']]['op'] for s in after])
        # the saved 15-group configuration loses its stage-11 group; the later ones move down by one
        config = [{'first': i, 'count': 1} for i in range(13)] + [{'first': 13, 'count': 2}]
        mapped = lower.remap_groups(config, before, after)
        self.assertEqual(mapped[11], None)
        self.assertEqual([g['first'] for g in mapped if g], list(range(11)) + [11, 12])
        self.assertEqual(mapped[-1]['count'], 2)


if __name__ == '__main__':
    unittest.main()
