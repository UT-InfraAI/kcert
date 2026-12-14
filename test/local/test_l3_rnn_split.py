"""Level 3 tuner: the concat-recurrence split of #34 (lower.split_concat_recurrence) and its step family
(family_rnnstep), issue #1368. CPU only: the rewrite on a synthetic three-step record, its refusals, and the two step
sources' loop forms (the warp form loads only inside the fold, as loop.warp_fold_tree requires)."""
import copy
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TUNER = ROOT / 'bench/kernelbench/l3'
for path in (str(ROOT), str(TUNER)):
    if path not in sys.path:
        sys.path.insert(0, path)

import family_rnnstep  # noqa: E402
import lower  # noqa: E402

T, B, I, H, O = 3, 2, 4, 3, 5


def view(storage, offset, shape, stride, label=None):
    v = {'dtype': 'torch.float32', 'storage': storage, 'storage_offset': offset, 'shape': shape, 'stride': stride}
    if label:
        v['label'] = label
    return v


def record():
    """A T-step VanillaRNN record shaped like #34's (cat, i2h addmm, tanh, h2o addmm per step, then the stack)."""
    values = {'w': view('sw', 0, [I + H, H], [1, I + H], 'parameter:i2h.weight'),
              'b': view('sb', 0, [H], [1], 'parameter:i2h.bias'),
              'wo': view('swo', 0, [H, O], [1, H], 'parameter:h2o.weight'),
              'bo': view('sbo', 0, [O], [1], 'parameter:h2o.bias'),
              'h0': view('sh0', 0, [B, H], [H, 1], 'input:1'),
              'y': view('sy', 0, [T, B, O], [B * O, O, 1])}
    storages = {'sw': H * (I + H), 'sb': H, 'swo': O * H, 'sbo': O, 'sh0': B * H, 'sx': T * B * I, 'sy': T * B * O}
    nodes, sequence, h = [], [], 'h0'
    for t in range(T):
        values[f'x{t}'] = view('sx', t * B * I, [B, I], [I, 1])
        for name, shape in ((f'c{t}', [B, I + H]), (f'p{t}', [B, H]), (f'n{t}', [B, H]), (f'o{t}', [B, O])):
            values[name] = view(f's{name}', 0, shape, [shape[1], 1])
            storages[f's{name}'] = shape[0] * shape[1]
        base = 10 * t + 1
        nodes += [{'index': base, 'op': 'aten.cat.default', 'args': [[{'tensor': f'x{t}'}, {'tensor': h}], 1],
                   'kwargs': {}, 'outputs': {'tensor': f'c{t}'}},
                  {'index': base + 1, 'op': 'aten.addmm.default',
                   'args': [{'tensor': 'b'}, {'tensor': f'c{t}'}, {'tensor': 'w'}], 'kwargs': {},
                   'outputs': {'tensor': f'p{t}'}},
                  {'index': base + 2, 'op': 'aten.tanh.default', 'args': [{'tensor': f'p{t}'}], 'kwargs': {},
                   'outputs': {'tensor': f'n{t}'}},
                  {'index': base + 3, 'op': 'aten.addmm.default',
                   'args': [{'tensor': 'bo'}, {'tensor': f'n{t}'}, {'tensor': 'wo'}], 'kwargs': {},
                   'outputs': {'tensor': f'o{t}'}}]
        sequence += [{'node': base, 'count': B * I, 'offsets': [], 'storages': []},
                     {'node': base, 'count': B * H, 'offsets': [], 'storages': []}]
        sequence += [{'node': base + k, 'count': 1, 'offsets': [], 'storages': []} for k in (1, 2, 3)]
        h = f'n{t}'
    nodes.append({'index': 999, 'op': 'aten.stack.default', 'args': [[{'tensor': f'o{t}'} for t in range(T)]],
                  'kwargs': {}, 'outputs': {'tensor': 'y'}})
    sequence += [{'node': 999, 'count': B * O, 'offsets': [], 'storages': []} for _ in range(T)]
    rec = {'sequence': sequence, 'outputs': {'tensor': 'y'}, 'state_after': {},
           'storages': {k: {'dtype': 'torch.float32', 'elements': v} for k, v in storages.items()}}
    return rec, {n['index']: n for n in nodes}, values


class SplitConcatRecurrence(unittest.TestCase):
    def test_rewrite(self):
        rec, nodes, values = record()
        self.assertEqual(lower.split_concat_recurrence(rec, nodes, values), 1)
        ops = [nodes[s['node']]['op'] for s in rec['sequence']]
        self.assertEqual(ops, ['aten.clone.default', 'aten.addmm.default'] + [family_rnnstep.RNN_STEP_OP] * T +
                         ['aten.addmm.default'])
        steps = [nodes[s['node']] for s in rec['sequence'][2:2 + T]]
        # step t reads h_t (h0, then row block t - 1), W_h^T at offset I with row pitch I + H, gx row block t
        self.assertEqual(steps[0]['args'][0], {'tensor': 'h0'})
        for t, step in enumerate(steps):
            h, w, g = (values[a['tensor']] for a in step['args'])
            out = values[step['outputs']['tensor']]
            if t:
                self.assertEqual((h['storage'], h['storage_offset']), (out['storage'], (t - 1) * B * H))
            self.assertEqual((w['storage'], w['storage_offset'], w['shape'], w['stride']), ('sw', I, [H, H], [1, I + H]))
            self.assertEqual(g['storage_offset'], t * B * H)
            self.assertEqual(out['storage_offset'], t * B * H)
        h2o = nodes[rec['sequence'][-1]['node']]
        self.assertEqual(values[h2o['outputs']['tensor']]['storage'], 'sy')
        kernel = lower.lower(steps[0], values, log={})
        self.assertEqual(kernel.family, 'rnn_step')
        self.assertEqual(kernel.notes['shape'], [B, H, H, I + H])

    def test_refusals(self):
        rec, nodes, values = record()
        values['n1']['label'] = 'state:hidden'           # a step's h is bound state: not fresh
        self.assertEqual(lower.split_concat_recurrence(rec, nodes, values), 0)
        rec, nodes, values = record()
        nodes[22]['args'][0] = {'tensor': 'bo'}             # step 2's i2h uses another bias
        self.assertEqual(lower.split_concat_recurrence(rec, nodes, values), 0)
        rec, nodes, values = record()
        values['x1'] = dict(values['x1'], storage_offset=0)   # x_t not consecutive row blocks
        self.assertEqual(lower.split_concat_recurrence(rec, nodes, values), 0)
        rec, nodes, values = record()
        before = copy.deepcopy(rec)
        nodes[999]['op'] = 'aten.cat.default'
        self.assertEqual(lower.split_concat_recurrence(rec, nodes, values), 0)
        self.assertEqual(rec, before)


class StepSources(unittest.TestCase):
    shape = (8, 256, 256, 1280)

    def test_serial_form(self):
        text = family_rnnstep.source(self.shape, 'serial').decode()
        fold = text.index('scf.for %step')
        self.assertLess(text.index('memref.load %g'), fold)           # gx in the column prefix
        self.assertEqual(len(re.findall(r'math\.fma', text)), 1)
        self.assertIn('fp32-exp-approx/v1', text)

    def test_warp_form(self):
        for lanes in family_rnnstep.LANES:
            text = family_rnnstep.source(self.shape, 'warp', lanes).decode()
            fold, end = text.index('scf.for %step'), text.index('scf.yield')
            loads = [m.start() for m in re.finditer(r'memref\.load', text)]
            self.assertTrue(all(fold < p < end for p in loads))     # every load inside the fold
            self.assertEqual(len(re.findall(r'math\.fma', text)), 32 * lanes)
            self.assertEqual(len(re.findall(r'%tree_acc', text)), 2 * 31)    # 31 tree nodes, each defined and used
            self.assertEqual(len(re.findall(r'= arith\.addf %tree_gacc|= arith\.addf %res_gacc', text)), 31)

    def test_moves(self):
        info = {'shape': list(self.shape)}
        moves = family_rnnstep.moves(info, family_rnnstep.baseline(info), False)
        self.assertIn({'kind': 'rnn_step_warp', 'lanes': 1, 'warps': 4}, moves)
        self.assertEqual(family_rnnstep.numerics({'kind': 'rnn_step_warp', 'lanes': 1, 'warps': 4}), 'reordered')
        self.assertEqual(family_rnnstep.numerics(family_rnnstep.baseline(info)), 'ordered')


if __name__ == '__main__':
    unittest.main()
