"""Level 3 tuner: masked_fill as a fused elementwise tail (lower.fused_pointwise) and the mask hoist (lower.hoist_masks).

#43/#50 (attention): `att * scale`, `eq.Scalar` of the causal buffer, `masked_fill(att, mask, -inf)` (then ReLU on #50).
The mask stage is hoisted before the scale, and the scale, masked_fill and ReLU run as one flat loop with the mask
byte loaded at its broadcast index. The fused source is run by a serial interpreter of the flat-loop MLIR and
compared word for word with the unfused stages run one after another.
"""
import math
import re
import struct
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TUNER = ROOT / 'bench/kernelbench/l3'
for path in (str(ROOT), str(TUNER)):
    if path not in sys.path:
        sys.path.insert(0, path)

import lower  # noqa: E402
import plans  # noqa: E402


def f32(x):
    return struct.unpack('<f', struct.pack('<f', x))[0] if math.isfinite(x) else x


def bits(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]


def word(w):
    return struct.unpack('<f', struct.pack('<I', w))[0]


FLOAT = {'addf': lambda a, b: f32(a + b), 'subf': lambda a, b: f32(a - b), 'mulf': lambda a, b: f32(a * b)}
INDEX = {'addi': lambda a, b: a + b, 'muli': lambda a, b: a * b, 'divui': lambda a, b: a // b,
         'remui': lambda a, b: a % b, 'andi': lambda a, b: a and b}


def run(source, buffers, count):
    text = source.decode()
    params = re.search(r'gpu\.func @\w+\((.*?)\) kernel', text).group(1)
    names = [p.split(':')[0].strip() for p in params.split(', ') if 'memref' in p]
    memory = dict(zip(names, buffers))
    env = {'%count': count}
    lines = [l.strip() for l in text.splitlines()]
    start = next(k for k, l in enumerate(lines) if l.startswith('scf.for %i'))
    body = lines[start + 1:lines.index('}', start)]

    def step(line):
        m = re.match(r'(%\w+) = arith\.constant (\S+) : (\w+)', line)
        if m:
            name, literal, ty = m.groups()
            env[name] = word(int(literal, 16)) if ty == 'f32' else int(literal)
            return
        m = re.match(r'(%\w+) = memref\.load (%\w+)\[(%\w+)\]', line)
        if m:
            env[m.group(1)] = memory[m.group(2)][env[m.group(3)]]
            return
        m = re.match(r'memref\.store (%\w+), (%\w+)\[(%\w+)\]', line)
        if m:
            memory[m.group(2)][env[m.group(3)]] = env[m.group(1)]
            return
        m = re.match(r'(%\w+) = arith\.cmpf (\w+), (%\w+), (%\w+)', line)
        if m:
            a, b = env[m.group(3)], env[m.group(4)]
            env[m.group(1)] = not (math.isnan(a) or math.isnan(b)) and {'ole': a <= b, 'ogt': a > b}[m.group(2)]
            return
        m = re.match(r'(%\w+) = arith\.cmpi (\w+), (%\w+), (%\w+)', line)
        if m:
            a, b = env[m.group(3)], env[m.group(4)]
            env[m.group(1)] = {'ne': a != b, 'eq': a == b}[m.group(2)]
            return
        m = re.match(r'(%\w+) = arith\.extui (%\w+)', line)
        if m:
            env[m.group(1)] = int(env[m.group(2)])
            return
        m = re.match(r'(%\w+) = arith\.select (%\w+), (%\w+), (%\w+)', line)
        if m:
            env[m.group(1)] = env[m.group(3)] if env[m.group(2)] else env[m.group(4)]
            return
        m = re.match(r'(%\w+) = arith\.(\w+) (%\w+), (%\w+) : (\w+)', line)
        if m:
            name, op, a, b, ty = m.groups()
            env[name] = (FLOAT[op] if ty == 'f32' else INDEX[op])(env[a], env[b])
            return
        raise AssertionError(f'not interpreted: {line}')
    for line in lines[:start]:
        if line.startswith('%'):
            step(line)
    for i in range(count):
        env['%i'] = i
        for line in body:
            step(line)
    return [memory[n] for n in names]


def view(storage, shape, dtype='torch.float32', stride=None):
    if stride is None:
        stride, pitch = [], 1
        for size in reversed(shape):
            stride.insert(0, pitch)
            pitch *= size
    return {'storage': storage, 'storage_offset': 0, 'shape': list(shape), 'stride': list(stride), 'dtype': dtype}


def node(op, args, out, index=0):
    return {'index': index, 'op': op, 'args': args, 'kwargs': {}, 'outputs': {'tensor': out}}


class MaskedChainTests(unittest.TestCase):
    def setUp(self):
        # att [2, 1, 3, 3]; the causal buffer [1, 1, 3, 3] (the mask broadcast over the batch)
        self.values = {'att': view('s9', [2, 1, 3, 3]), 'scaled': view('s10', [2, 1, 3, 3]),
                       'bias': view('s4', [1, 1, 3, 3]), 'mask': view('s11', [1, 1, 3, 3], 'torch.bool'),
                       'filled': view('s12', [2, 1, 3, 3]), 'act': view('s13', [2, 1, 3, 3])}
        self.att = [f32(0.37 * v - 2.1) for v in range(18)]
        self.bias = [1.0 if c <= r else 0.0 for r in range(3) for c in range(3)]
        self.mul = lower.pointwise(node('aten.mul.Tensor', [{'tensor': 'att'}, 0.125], 'scaled'), self.values)
        self.eq = lower.masked_ops(node('aten.eq.Scalar', [{'tensor': 'bias'}, 0], 'mask'), self.values)
        self.fill = lower.masked_ops(node('aten.masked_fill.Scalar', [{'tensor': 'scaled'}, {'tensor': 'mask'},
                                                                      {'scalar_float': '-inf'}], 'filled'), self.values)
        self.relu = lower.pointwise(node('aten.relu.default', [{'tensor': 'filled'}], 'act'), self.values)

    def unfused(self):
        mask = run(self.eq.source, [list(self.bias), [None] * 9], 9)[-1]
        scaled = run(self.mul.source, [list(self.att), [None] * 18], 18)[-1]
        filled = run(self.fill.source, [scaled, mask, [None] * 18], 18)[-1]
        return mask, filled, run(self.relu.source, [filled, [None] * 18], 18)[-1]

    def test_mul_masked_fill_relu_equals_unfused(self):
        mask, filled, act = self.unfused()
        info = plans.stage_info(self.mul)
        self.assertIn('masked_fill', plans.tail_ops(info))
        tail = [('masked_fill', ('s11', 0), 0, self.fill.masked), 'relu']
        k = lower.fused_pointwise(self.mul, tail, ('s13', 0))
        self.assertEqual(k.arguments, [('buffer', 's9', 0), ('buffer', 's11', 0), ('buffer', 's13', 0), ('integer', 18)])
        self.assertEqual(k.source.decode().count('memref.store'), 1)
        self.assertEqual(k.contract['buffers'][1]['alignment'], 1)
        self.assertEqual(k.witness['allocations'][1]['size'], 9 + 16)       # 9 mask bytes and the guard
        fused = run(k.source, [list(self.att), mask, [None] * 18], 18)[-1]
        self.assertEqual([bits(v) for v in fused], [bits(v) for v in act])
        k2 = lower.fused_pointwise(self.mul, tail[:1], ('s12', 0))
        fused = run(k2.source, [list(self.att), mask, [None] * 18], 18)[-1]
        self.assertEqual([bits(v) for v in fused], [bits(v) for v in filled])
        self.assertTrue(any(math.isinf(v) for v in fused))

    def test_mask_aliasing_the_output_is_refused(self):
        with self.assertRaises(lower.Unsupported):
            lower.fused_pointwise(self.mul, [('masked_fill', ('s13', 0), 0, self.fill.masked)], ('s13', 0))

    def test_mask_hoist(self):
        nodes = {0: node('aten.mul.Tensor', [{'tensor': 'att'}, 0.125], 'scaled', 0),
                 1: node('aten.eq.Scalar', [{'tensor': 'bias'}, 0], 'mask', 1),
                 2: node('aten.masked_fill.Scalar', [{'tensor': 'scaled'}, {'tensor': 'mask'}, -1.0], 'filled', 2)}
        entries = [{'node': k, 'storages': []} for k in range(3)]
        hoisted, parts = lower.hoist_masks(entries, [0, 0, 0], nodes, self.values)
        self.assertEqual([e['node'] for e in hoisted], [1, 0, 2])
        # not past a stage that writes what the mask reads
        nodes[0] = node('aten.mul.Tensor', [{'tensor': 'att'}, 0.125], 'bias', 0)
        hoisted, _ = lower.hoist_masks(entries, [0, 0, 0], nodes, self.values)
        self.assertEqual([e['node'] for e in hoisted], [0, 1, 2])


if __name__ == '__main__':
    unittest.main()
