"""Level 3 tuner, generic-fusion milestone 0: bounded tails (ReLU6), the counter batch, elementwise chains.

The fused sources are run by a small serial interpreter of the flat-loop MLIR the tuner writes (FP32 add, sub,
mul and div rounded from binary64, which is exact for one binary32 operation; ordered compares; select; index and
int64 integer ops) and compared word for word with the unfused stages run one after another.
"""
import copy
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

import family_bn  # noqa: E402
import family_conv  # noqa: E402
import lower  # noqa: E402
import plans  # noqa: E402
import splitk  # noqa: E402


def f32(x):
    return struct.unpack('<f', struct.pack('<f', x))[0] if math.isfinite(x) or math.isnan(x) else x


def bits(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]


def word(w):
    return struct.unpack('<f', struct.pack('<I', w))[0]


def divide(a, b):
    if b == 0.0:
        if a == 0.0 or math.isnan(a):
            return math.nan
        return math.copysign(math.inf, a) * math.copysign(1.0, b)
    return f32(a / b)


FLOAT = {'addf': lambda a, b: f32(a + b), 'subf': lambda a, b: f32(a - b), 'mulf': lambda a, b: f32(a * b),
         'divf': divide}
INDEX = {'addi': lambda a, b: a + b, 'subi': lambda a, b: a - b, 'muli': lambda a, b: a * b,
         'divui': lambda a, b: a // b, 'remui': lambda a, b: a % b}


def run(source, buffers, count):
    """Serially interpret a flat `scf.for %i = %zero to %count` source over `buffers` (lists, in argument order)."""
    text = source.decode() if isinstance(source, bytes) else source
    params = re.search(r'gpu\.func @\w+\((.*?)\) kernel', text).group(1)
    names = [p.split(':')[0].strip() for p in params.split(', ') if 'memref' in p]
    memory = dict(zip(names, buffers))
    env = {'%count': count}
    lines = [l.strip() for l in text.splitlines()]
    start = next(k for k, l in enumerate(lines) if l.startswith('scf.for %i'))
    body = lines[start + 1:lines.index('}', start)]

    def value(token):
        return env[token]

    def step(line):
        m = re.match(r'(%\w+) = arith\.constant (\S+) : (\w+)', line)
        if m:
            name, literal, ty = m.groups()
            env[name] = word(int(literal, 16)) if ty == 'f32' else int(literal)
            return
        m = re.match(r'(%\w+) = memref\.load (%\w+)\[(%\w+)\]', line)
        if m:
            env[m.group(1)] = memory[m.group(2)][value(m.group(3))]
            return
        m = re.match(r'memref\.store (%\w+), (%\w+)\[(%\w+)\]', line)
        if m:
            memory[m.group(2)][value(m.group(3))] = value(m.group(1))
            return
        m = re.match(r'(%\w+) = arith\.cmpf (\w+), (%\w+), (%\w+)', line)
        if m:
            a, b = value(m.group(3)), value(m.group(4))
            ordered = not (math.isnan(a) or math.isnan(b))
            env[m.group(1)] = ordered and {'ole': a <= b, 'ogt': a > b, 'olt': a < b, 'oge': a >= b}[m.group(2)]
            return
        m = re.match(r'(%\w+) = arith\.select (%\w+), (%\w+), (%\w+)', line)
        if m:
            env[m.group(1)] = value(m.group(3)) if value(m.group(2)) else value(m.group(4))
            return
        m = re.match(r'(%\w+) = arith\.(\w+) (%\w+), (%\w+) : (\w+)', line)
        if m:
            name, op, a, b, ty = m.groups()
            env[name] = (FLOAT[op] if ty == 'f32' else INDEX[op])(value(a), value(b))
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


def view(storage, shape, offset=0, dtype='torch.float32'):
    stride, pitch = [], 1
    for size in reversed(shape):
        stride.insert(0, pitch)
        pitch *= size
    return {'storage': storage, 'storage_offset': offset, 'shape': list(shape), 'stride': stride, 'dtype': dtype}


SPECIAL = [0.0, -0.0, 6.0, -1.0, 7.5, 3.25, math.nan, math.inf, -math.inf, 5.9999995, 1e-45, -1e-45]


class BoundedTailTests(unittest.TestCase):
    def test_tail_name_round_trips_bounds(self):
        self.assertEqual(lower.tail_name({'op': 'hardtanh', 'args': [0.0, 6.0]}), 'hardtanh:0.0:6.0')
        self.assertEqual(lower.tail_kind('hardtanh:0.0:6.0'), ('hardtanh', [0.0, 6.0]))
        self.assertEqual(lower.tail_kind('hardtanh:-0.1:0.30000001192092896'), ('hardtanh', [-0.1, 0.30000001192092896]))
        self.assertEqual(lower.tail_name({'op': 'hardtanh', 'args': []}), 'hardtanh:-1.0:1.0')
        self.assertEqual(lower.tail_name({'op': 'relu'}), 'relu')
        self.assertEqual(lower.tail_kind('relu'), ('relu', None))

    def test_hardtanh_tail_is_the_stage_body_with_clamp_semantics(self):
        lines, consts, result = lower.tail_lines(['hardtanh:0.0:6.0'], '%v')
        self.assertEqual(sorted(w for _, w in consts), [bits(0.0), bits(6.0)])
        source = ('gpu.func @t(%a: memref<12xf32>, %y: memref<12xf32>, %count: index) kernel {\n'
                  + ''.join(f'%{n} = arith.constant 0x{w:08X} : f32\n' for n, w in consts)
                  + 'scf.for %i = %zero to %count step %one {\n%v = memref.load %a[%i] : memref<12xf32>\n'
                  + '\n'.join(lines) + f'\nmemref.store {result}, %y[%i] : memref<12xf32>\n}}\n')
        _, out = run(source, [list(map(f32, SPECIAL)), [None] * 12], 12)
        for x, y in zip(SPECIAL, out):
            if math.isnan(x):
                self.assertTrue(math.isnan(y))                   # NaN propagates, as in ATen's clamp
            else:
                self.assertEqual(y, min(max(f32(x), 0.0), 6.0))
                if x == 0.0:
                    self.assertEqual(bits(y), bits(0.0))         # -0.0 -> +0.0 (ATen keeps -0.0; allclose-equal)
        # the same operations as the unfused stage's body (lower.unary_body), renamed
        body, _ = lower.unary_body('hardtanh', [0.0, 6.0])
        def shape(line):          # the operation with every SSA name erased
            return re.sub(r'%[A-Za-z_][A-Za-z0-9_]*', '%', line)
        self.assertEqual([shape(l) for l in lines], [shape(l) for l in body])
        self.assertEqual(len(lines), len(body))

    def test_bn_apply_relu_tail_text_unchanged(self):
        lines, consts, result = family_bn.tail_lines(['relu'], '%affine')
        self.assertEqual(lines, ['%t0_r_p = arith.cmpf ole, %affine, %k0_f0 : f32',
                                 '%tail0 = arith.select %t0_r_p, %k0_f0, %affine : f32'])
        self.assertEqual(consts, [('k0_f0', '0x00000000')])

    def test_bn_apply_with_relu6_equals_apply_then_hardtanh(self):
        info = family_bn.make_info({'op': 'batch_norm', 'role': 'apply', 'n': 2, 'c': 3, 'h': 1, 'w': 2,
                                    'momentum': 0.1, 'eps': 1e-5},
                                   {k: (k, 0) for k in ('x', 'weight', 'bias', 'running_mean', 'running_var', 'out',
                                                        'save_mean', 'save_invstd')}, ['o', 'm', 'v'])
        self.assertIn('hardtanh', family_bn.TAIL_OPS)
        x = [f32(v) for v in (-3.0, 0.5, 9.0, 2.0, -0.25, 7.0, 1.0, 100.0, -7.0, 0.0, 3.5, 4.0)]
        mean, invstd, w, b = [0.5, -1.0, 2.0], [f32(1.5), f32(0.75), f32(3.0)], [1.0, f32(-2.5), 0.5], [0.25, 1.0, -0.5]
        text, _, _, _ = family_bn.apply_source(info, [], ('out', 0))
        _, _, _, _, _, unfused = run(text, [x, mean, invstd, w, b, [None] * 12], 12)
        body, constants = lower.unary_body('hardtanh', [0.0, 6.0])
        stage, _ = lower.elementwise_source(12, body, constants, True)
        expected = run(stage, [list(unfused)], 12)[0]
        fused_text, _, _, _ = family_bn.apply_source(info, ['hardtanh:0.0:6.0'], ('out', 0))
        fused = run(fused_text, [x, mean, invstd, w, b, [None] * 12], 12)[-1]
        self.assertEqual([bits(v) for v in fused], [bits(v) for v in expected])
        self.assertTrue(any(v == 6.0 for v in fused) and any(v == 0.0 for v in fused))

    def test_conv_and_splitk_tails_take_hardtanh(self):
        body = family_conv.Body()
        lines, value = family_conv.tail_lines(body, '%acc', ['relu', 'hardtanh:0.0:6.0'])
        self.assertEqual(value, '%er1')
        self.assertIn(f'%f{bits(6.0):08x} = arith.constant 0x{bits(6.0):08X} : f32', body.constants)
        with self.assertRaises(lower.Unsupported):
            family_conv.tail_lines(family_conv.Body(), '%acc', ['sigmoid'])
        self.assertIn('hardtanh', family_conv.TAIL_OPS)
        s = splitk.LinearSplit(64, 64, 64, 2, tail=('bias', 'hardtanh:0.0:6.0'))
        lines, value, bias = s.tail_lines()
        self.assertTrue(bias)
        self.assertEqual(value, '%t1')
        self.assertTrue(any(f'0x{bits(6.0):08X}' in l for l in lines))
        # the ordered tile epilogue (Tier M) keeps ReLU only
        with self.assertRaises(ValueError):
            plans.epilogue(['hardtanh:0.0:6.0'])


def pointwise_node(op, args, out, kwargs=None):
    return {'index': 0, 'op': op, 'args': args, 'kwargs': kwargs or {}, 'outputs': {'tensor': out}}


class ElementwiseChainTests(unittest.TestCase):
    def setUp(self):
        self.values = {'a': view('sa', [3, 4]), 'b': view('sb', [3, 4]), 'c': view('sc', [3, 4]),
                       'y': view('sy', [3, 4]), 'z': view('sz', [3, 4]), 'row': view('sr', [4])}
        self.x = {'sa': [f32(v * 0.75 - 4.0) for v in range(12)], 'sb': [f32(1.5 - v * 0.5) for v in range(12)],
                  'sc': [f32(v * 0.125) for v in range(12)], 'sr': [f32(v - 1.5) for v in range(4)]}

    def test_add_then_relu_in_place_equals_unfused(self):
        add = lower.pointwise(pointwise_node('aten.add.Tensor', [{'tensor': 'a'}, {'tensor': 'b'}], 'y'), self.values)
        relu = lower.pointwise(pointwise_node('aten.relu_.default', [{'tensor': 'y'}], 'y'), self.values)
        info = plans.stage_info(add)
        self.assertEqual(plans.tail_ops(info), set(lower.TAIL_UNARY) | set(lower.TAIL_BINARY) | set(lower.TAIL_MASKED))
        a, b, y = run(add.source, [list(self.x['sa']), list(self.x['sb']), [None] * 12], 12)
        expected = run(relu.source, [list(y)], 12)[0]
        kernels, workspaces = plans.kernels(info, {'kind': 'elementwise', 'block': 128, 'grid': 1}, ['relu'], ('sy', 0))
        self.assertEqual((len(kernels), workspaces), (1, {}))
        k = kernels[0]
        self.assertEqual(k.arguments, [('buffer', 'sa', 0), ('buffer', 'sb', 0), ('buffer', 'sy', 0), ('integer', 12)])
        self.assertEqual(k.steps, [('loop.parallelize', [k.steps[0][1][0]], [1, 128], [])])
        self.assertEqual(k.source.decode().count('memref.store'), 1)
        fused = run(k.source, [list(self.x['sa']), list(self.x['sb']), [None] * 12], 12)[-1]
        self.assertEqual([bits(v) for v in fused], [bits(v) for v in expected])
        self.assertEqual(k.contract['separations'], [[0, 2], [1, 2]])

    def test_relu_then_residual_add_and_relu6(self):
        # z = relu(a) (new buffer z); z += c (in place); hardtanh_(z): the chain stores z once
        relu = lower.pointwise(pointwise_node('aten.relu.default', [{'tensor': 'a'}], 'z'), self.values)
        add = lower.pointwise(pointwise_node('aten.add_.Tensor', [{'tensor': 'z'}, {'tensor': 'c'}], 'z'), self.values)
        six = lower.pointwise(pointwise_node('aten.hardtanh_.default', [{'tensor': 'z'}, 0.0, 6.0], 'z'), self.values)
        z = run(relu.source, [list(self.x['sa']), [None] * 12], 12)[-1]
        z = run(add.source, [z, list(self.x['sc'])], 12)[0]
        expected = run(six.source, [z], 12)[0]
        tail = [('addf', ('sc', 0), 0), lower.tail_name(plans.stage_info(six))]
        k = lower.fused_pointwise(relu, tail, ('sz', 0))
        self.assertEqual(k.arguments[:3], [('buffer', 'sa', 0), ('buffer', 'sc', 0), ('buffer', 'sz', 0)])
        fused = run(k.source, [list(self.x['sa']), list(self.x['sc']), [None] * 12], 12)[-1]
        self.assertEqual([bits(v) for v in fused], [bits(v) for v in expected])

    def test_broadcast_operand_and_other_on_output(self):
        # y = a * row (broadcast); y.add_(a) reuses the anchor's operand a; the add reading y in place
        mul = lower.pointwise(pointwise_node('aten.mul.Tensor', [{'tensor': 'a'}, {'tensor': 'row'}], 'y'), self.values)
        add = lower.pointwise(pointwise_node('aten.add_.Tensor', [{'tensor': 'y'}, {'tensor': 'a'}], 'y'), self.values)
        y = run(mul.source, [list(self.x['sa']), list(self.x['sr']), [None] * 12], 12)[-1]
        expected = run(add.source, [y, list(self.x['sa'])], 12)[0]
        k = lower.fused_pointwise(mul, [('addf', ('sa', 0), 0)], ('sy', 0))
        self.assertEqual(len([a for a in k.arguments if a[0] == 'buffer']), 3)          # a reused, not added
        fused = run(k.source, [list(self.x['sa']), list(self.x['sr']), [None] * 12], 12)[-1]
        self.assertEqual([bits(v) for v in fused], [bits(v) for v in expected])

    def test_refusals(self):
        add = lower.pointwise(pointwise_node('aten.add.Tensor', [{'tensor': 'a'}, {'tensor': 'b'}], 'y'), self.values)
        with self.assertRaises(lower.Unsupported):            # an operand aliasing the output
            lower.fused_pointwise(add, ['relu'], ('sb', 0))
        # the output on the first operand is an in-place store after the loads at the same index
        k = lower.fused_pointwise(add, ['relu'], ('sa', 0))
        self.assertEqual(k.arguments[:2], [('buffer', 'sa', 0), ('buffer', 'sb', 0)])
        self.assertTrue(k.contract['buffers'][0]['writable'] and k.contract['buffers'][0]['readable'])
        with self.assertRaises(lower.Unsupported):            # an op no flat tail carries
            lower.fused_pointwise(add, ['copy'], ('sy', 0))
        with self.assertRaises(lower.Unsupported):            # the other operand is the (separate) output
            lower.fused_pointwise(add, [('addf', ('sy', 0), 1)], ('sy', 0))
        counters = lower.counter_batch({'kwargs': {'nodes': [
            pointwise_node('aten.add_.Tensor', [{'tensor': 'n0'}, 1], 'n0')]}},
            {'n0': view('n0', [], dtype='torch.int64')})
        with self.assertRaises(lower.Unsupported):            # no pointwise anchor (the counter batch)
            plans.kernels(plans.stage_info(counters), {'kind': 'elementwise', 'block': 32, 'grid': 1}, ['relu'],
                          ('n0', 0))


class CounterBatchTests(unittest.TestCase):
    def record(self, extra_reader=False):
        values = {f'n{j}': view(f'sn{j}', [], dtype='torch.int64') for j in range(3)}
        values.update({'x': view('sx', [8]), 'y': view('sy', [8])})
        nodes = {}
        sequence = []
        for j in range(3):
            nodes[2 * j] = pointwise_node('aten.add_.Tensor', [{'tensor': f'n{j}'}, 1], f'n{j}')
            nodes[2 * j]['index'] = 2 * j
            nodes[2 * j + 1] = pointwise_node('aten.relu.default', [{'tensor': 'x'}], 'y')
            nodes[2 * j + 1]['index'] = 2 * j + 1
            sequence += [{'node': 2 * j, 'count': 1, 'kernel': None, 'offsets': [], 'storages': [f'sn{j}']},
                         {'node': 2 * j + 1, 'count': 8, 'kernel': None, 'offsets': [], 'storages': ['sx', 'sy']}]
        if extra_reader:                                     # a later stage reading counter 1
            nodes[9] = pointwise_node('aten.add.Tensor', [{'tensor': 'n1'}, 1], 'n1')
            nodes[9]['index'] = 9
            sequence.append({'node': 9, 'count': 1, 'kernel': None, 'offsets': [], 'storages': ['sn1']})
        return {'sequence': sequence}, nodes, values

    def test_batch_runs_every_counter_once_at_the_first_position(self):
        record, nodes, values = self.record()
        self.assertEqual(lower.batch_counters(record, nodes, values), 3)
        self.assertEqual([s['node'] for s in record['sequence']], ['counters:0', 1, 3, 5])
        self.assertEqual(record['sequence'][0]['storages'], ['sn0', 'sn1', 'sn2'])
        node = nodes['counters:0']
        self.assertEqual(lower.written_arguments(node), [0, 1, 2])
        kernel = lower.lower(node, values, log={})
        self.assertEqual(kernel.arguments, [('buffer', 'sn0', 0), ('buffer', 'sn1', 0), ('buffer', 'sn2', 0),
                                            ('integer', 1)])
        self.assertEqual(kernel.contract['separations'], [[0, 1], [0, 2], [1, 2]])
        self.assertEqual(kernel.steps[0][0], 'loop.parallelize')
        counts = run(kernel.source, [[5], [0], [2 ** 40]], 1)
        self.assertEqual(counts, [[6], [1], [2 ** 40 + 1]])
        info = plans.stage_info(kernel)
        self.assertEqual((info['out'], info['out_elements'], plans.tail_ops(info)), (('sn0', 0), 1, set()))

    def test_counter_touched_elsewhere_stays(self):
        record, nodes, values = self.record(extra_reader=True)
        self.assertEqual(lower.batch_counters(record, nodes, values), 2)
        self.assertEqual(nodes['counters:0']['kwargs']['nodes'][1]['args'][0], {'tensor': 'n2'})
        self.assertEqual([s['node'] for s in record['sequence']], ['counters:0', 1, 2, 3, 5, 9])

    def test_switch_off(self):
        import os
        record, nodes, values = self.record()
        saved = os.environ.get('KCERT_L3_COUNTERS')
        os.environ['KCERT_L3_COUNTERS'] = '0'
        try:
            self.assertEqual(lower.rewrite_record(copy.deepcopy(record), nodes, values)['counters'], 0)
        finally:
            if saved is None:
                del os.environ['KCERT_L3_COUNTERS']
            else:
                os.environ['KCERT_L3_COUNTERS'] = saved


if __name__ == '__main__':
    unittest.main()
