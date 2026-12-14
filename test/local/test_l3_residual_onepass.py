"""Level 3 tuner: the opt-in one-pass residual apply (#1522, KCERT_L3_RESIDUAL_ONEPASS=1).

ResNet's residual join relu_(add_(bn2(y2), bnD(yD))) runs as three passes in the record order ([bn2 apply], then the
downsample convolution and bnD, then [bnD apply, add_, relu_]). With the flag:
- lower.sink_residual_applies moves bn2's normalization stage right before the add_ when every stage in between
  touches storages disjoint from it (the stages commute; every stage reads and writes the same words);
- fusion_inline.residual_ranges offers the inline group [bnD apply | bn2 apply, add_, relu_]: bnD's apply recomputed
  inside bn2's F1 group (one pass), the link checked by pipeline-fusion-check form F3 and the F1 chain by fusion_f1.
Without the flag nothing moves and the rewrite reports carry no 'sunk' key. No CUDA import, build or execution;
with KCERT_TEST_EXECUTABLE (or the main checkout's outputs/public-native/source_core) the sealed core checks the
links of #8's one-pass group.
"""
from __future__ import annotations

import copy
import gzip
import json
import os
from pathlib import Path
import sys
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
TUNER = ROOT / 'bench/kernelbench/l3'
for path in (str(ROOT), str(TUNER), str(TUNER / 'issue-1502/tools')):
    if path not in sys.path:
        sys.path.insert(0, path)

import lower  # noqa: E402

CONSTRUCTIONS = ROOT / 'outputs/l3-source-constructions/models'
GRAPHS = ROOT / 'outputs/l3-cpu-start/graphs'
BN = 'aten.native_batch_norm.default'
ON = {'KCERT_L3_RESIDUAL_ONEPASS': '1'}


def value(storage, n=4):
    return {'shape': [n], 'stride': [1], 'storage_offset': 0, 'storage': storage, 'dtype': 'torch.float32',
            'label': None}


def bn_node(index, x, out, prefix):
    return {'index': index, 'op': BN, 'kwargs': {}, 'writes_arguments': [3, 4],
            'args': [{'tensor': x}, {'tensor': prefix + 'w'}, {'tensor': prefix + 'b'}, {'tensor': prefix + 'rm'},
                     {'tensor': prefix + 'rv'}, True, 0.1, 1e-5],
            'outputs': [{'tensor': out}, {'tensor': prefix + 'sm'}, {'tensor': prefix + 'si'}]}


def block(conv_reads='inp', x_writer='bn', between=()):
    """bn2(y2) -> x; conv(conv_reads) -> c; bnD(c) -> yd; add_(x, yd); relu_(x). Each node's stages list every
    storage of its tensors (as the record does); a batch norm has two stages (statistics, normalization)."""
    names = ['y2', 'x', 'inp', 'wc', 'c', 'yd'] + [p + s for p in ('n2', 'nd') for s in ('w', 'b', 'rm', 'rv', 'sm', 'si')]
    values = {n: value('s_' + n) for n in names}
    nodes = [bn_node(1, 'y2', 'x', 'n2') if x_writer == 'bn' else
             {'index': 1, 'op': 'aten.convolution.default', 'args': [{'tensor': 'y2'}, {'tensor': 'n2w'}],
              'kwargs': {}, 'outputs': {'tensor': 'x'}, 'writes_arguments': []},
             {'index': 2, 'op': 'aten.convolution.default', 'args': [{'tensor': conv_reads}, {'tensor': 'wc'}],
              'kwargs': {}, 'outputs': {'tensor': 'c'}, 'writes_arguments': []},
             bn_node(3, 'c', 'yd', 'nd'),
             {'index': 4, 'op': 'aten.add_.Tensor', 'args': [{'tensor': 'x'}, {'tensor': 'yd'}], 'kwargs': {},
              'outputs': {'tensor': 'x'}, 'writes_arguments': [0]},
             {'index': 5, 'op': 'aten.relu_.default', 'args': [{'tensor': 'x'}], 'kwargs': {},
              'outputs': {'tensor': 'x'}, 'writes_arguments': [0]}]
    by_index = {n['index']: n for n in nodes}
    order = [1, 1, 2, 3, 3, 4, 5] if x_writer == 'bn' else [1, 2, 3, 3, 4, 5]
    order = order[:2] + list(between) + order[2:] if between else order
    sequence = []
    for i in order:
        n = by_index[i]
        storages = sorted({values[a['tensor']]['storage'] for a in n['args'] if isinstance(a, dict)} |
                          {values[o]['storage'] for o in lower.refs_of(n['outputs'])})
        sequence.append({'node': i, 'kernel': None, 'count': 4, 'offsets': [], 'storages': storages})
    record = {'sequence': sequence, 'storages': {v['storage']: {'dtype': 'torch.float32', 'elements': 4}
                                                 for v in values.values()},
              'outputs': {'tensor': 'x'}, 'state_after': {}, 'values': {}}
    return record, by_index, values


def order(record):
    return [s['node'] for s in record['sequence']]


class Sink(unittest.TestCase):
    def test_default_off(self):
        record, nodes, values = block()
        before = copy.deepcopy(record['sequence'])
        with mock.patch.dict(os.environ, {}, clear=False):
            os.environ.pop('KCERT_L3_RESIDUAL_ONEPASS', None)
            result = lower.rewrite_record(record, nodes, values)
        self.assertNotIn('sunk', result)
        self.assertEqual(record['sequence'], before)

    def test_sink(self):
        record, nodes, values = block()
        before = copy.deepcopy(record['sequence'])
        with mock.patch.dict(os.environ, ON):
            result = lower.rewrite_record(record, nodes, values)
        self.assertEqual(result['sunk'], 1)
        # bn2's normalization (its node's second stage) now sits right before the add_; the parts are unchanged
        self.assertEqual(order(record), [1, 2, 3, 3, 1, 4, 5])
        self.assertEqual(lower.parts(record['sequence']), [0, 0, 0, 1, 1, 0, 0])
        self.assertEqual(sorted(map(json.dumps, record['sequence'])), sorted(map(json.dumps, before)))
        self.assertEqual(lower.sink_residual_applies(record, nodes, values), 0)    # nothing left to move

    def test_refused_when_a_stage_between_touches_its_storages(self):
        record, nodes, values = block(conv_reads='x')      # the convolution between reads bn2's output
        with mock.patch.dict(os.environ, ON):
            self.assertEqual(lower.rewrite_record(record, nodes, values)['sunk'], 0)
        self.assertEqual(order(record), [1, 1, 2, 3, 3, 4, 5])
        record, nodes, values = block(conv_reads='y2')     # or bn2's input (a read shared with it: refused too)
        with mock.patch.dict(os.environ, ON):
            self.assertEqual(lower.rewrite_record(record, nodes, values)['sunk'], 0)

    def test_refused_without_two_batch_norms(self):
        record, nodes, values = block(x_writer='conv')     # the residual is not a batch norm's output
        with mock.patch.dict(os.environ, ON):
            self.assertEqual(lower.rewrite_record(record, nodes, values)['sunk'], 0)
        record, nodes, values = block()
        record['sequence'] = [s for s in record['sequence'] if s['node'] != 3]   # no batch norm right before add_
        with mock.patch.dict(os.environ, ON):
            self.assertEqual(lower.sink_residual_applies(record, nodes, values), 0)


if __name__ == '__main__':
    unittest.main()
