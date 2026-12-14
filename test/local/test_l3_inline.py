"""Level 3 tuner, producer inlining (fusion_inline, #1419): fused text of a flat producer inlined into a consumer
that reads its output across a transpose (the NetVLAD shapes of #46/#47 stages 7 -> 9 and 12 -> 13, small).

The fused kernel is run by test_l3_fusion_m0's interpreter against the two stages one after the other: equal on
the consumer's output, word for word. The sealed check (form F3 of pipeline-fusion-check) is exercised by
test/compiler/test_pipeline_inline_api.py with a compiler built from this tree.
"""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test_l3_fusion_m0 import run, f32, pointwise_node  # noqa: E402

import fusion_inline  # noqa: E402
import lower  # noqa: E402

B, D, K = 2, 3, 4


def strided(storage, shape, stride, offset=0):
    return {'storage': storage, 'storage_offset': offset, 'shape': list(shape), 'stride': list(stride),
            'dtype': 'torch.float32'}


def values():
    return {
        'asum': strided('s14', [B, 1, K], [K, K, 1]), 'c2': strided('s1', [1, D, K], [D * K, K, 1]),
        'a': strided('s15', [B, D, K], [D * K, K, 1]),
        'vlad_t': strided('s16', [B, D, K], [D * K, 1, D]), 'v': strided('s17', [B, D, K], [D * K, 1, D]),
        'n1': strided('s19', [B, D, K], [K, 0, 1]), 'w': strided('s20', [B, D, K], [D * K, 1, D]),
        'u': strided('s21', [B, D, K], [D * K, K, 1]),
    }


def stage(op, args, out):
    return lower.pointwise(pointwise_node(op, [{'tensor': a} for a in args], out), values())


ASUM = [f32(0.5 + 0.25 * i) for i in range(B * K)]
C2 = [f32(-1.0 + 0.125 * i) for i in range(D * K)]
VLAD = [f32(3.0 - 0.375 * i) for i in range(B * D * K)]
N1 = [f32(1.5 + 0.5 * i) for i in range(B * K)]
N = B * D * K


class InlineTests(unittest.TestCase):
    def test_mul_into_transposed_sub(self):
        a_stage = stage('aten.mul.Tensor', ['asum', 'c2'], 'a')
        sub = stage('aten.sub.Tensor', ['vlad_t', 'a'], 'v')
        a = run(a_stage.source, [list(ASUM), list(C2), [None] * N], N)[-1]
        v = run(sub.source, [list(VLAD), list(a), [None] * N], N)[-1]
        fused = fusion_inline.inline_kernel(a_stage, sub, ('s15', 0))
        text = fused.source.decode()
        self.assertNotIn('memref.load %buf1[', text.split('scf.for')[1].split('memref.store')[0].replace('_in', 'X'))
        out = run(fused.source, [list(ASUM), list(C2), [None] * N, list(VLAD), [None] * N, [None] * N], N)
        self.assertEqual(out[-1], v)
        self.assertEqual(out[2], [None] * N)           # the intermediate is not written
        # parameters: the producer's, then the consumer's; the schedule's site moved past the producer's prefix
        self.assertEqual([a[1] if a[0] == 'buffer' else 'n' for a in fused.arguments],
                         ['s14', 's1', 's15', 'n', 's16', 's15', 's17', 'n'])
        self.assertEqual(fused.steps[0][1][0], sub.steps[0][1][0] + fusion_inline.producer_parts(a_stage.source)[1].__len__())
        ts = [b for b in fused.contract['buffers'] if b['argument'] in (2, 5)]
        self.assertTrue(all(not b['readable'] and not b['writable'] for b in ts))
        separated = {tuple(p) for p in fused.contract['separations']}
        self.assertIn((0, 2), separated)               # a producer input and the intermediate
        self.assertIn((4, 6), separated)               # a consumer input and its output

    def test_chain_div_into_clone_with_sub_inlined(self):
        a_stage = stage('aten.mul.Tensor', ['asum', 'c2'], 'a')
        sub = stage('aten.sub.Tensor', ['vlad_t', 'a'], 'v')
        div = stage('aten.div.Tensor', ['v', 'n1'], 'w')
        clone = stage('aten.clone.default', ['w'], 'u')
        a = run(a_stage.source, [list(ASUM), list(C2), [None] * N], N)[-1]
        v = run(sub.source, [list(VLAD), list(a), [None] * N], N)[-1]
        w = run(div.source, [list(v), list(N1), [None] * N], N)[-1]
        u = run(clone.source, [list(w), [None] * N], N)[-1]
        f9 = fusion_inline.inline_kernel(a_stage, sub, ('s15', 0))
        f12 = fusion_inline.inline_kernel(f9, div, ('s17', 0))
        f13 = fusion_inline.inline_kernel(f12, clone, ('s20', 0))
        buffers = {'s14': ASUM, 's1': C2, 's16': VLAD, 's19': N1}
        args = [list(buffers[a[1]]) if a[1] in buffers else [None] * N for a in f13.arguments if a[0] == 'buffer']
        out = run(f13.source, args, N)
        self.assertEqual(out[-1], u)
        self.assertEqual(f13.source.decode().count('memref.store'), 1)

    def test_refusals(self):
        a_stage = stage('aten.mul.Tensor', ['asum', 'c2'], 'a')
        sub = stage('aten.sub.Tensor', ['vlad_t', 'a'], 'v')
        with self.assertRaises(lower.Unsupported):          # the consumer does not read this storage
            fusion_inline.inline_kernel(a_stage, sub, ('s99', 0))
        with self.assertRaises(lower.Unsupported):          # a consumer is not a flat straight-line producer
            fusion_inline.producer_parts(b'gpu.func @f(%x: index) kernel {\n scf.for %i = %a to %b step %c {\n'
                                         b' scf.for %j = %a to %b step %c {\n }\n memref.store %r, %t[%i] : memref<1xf32>\n'
                                         b' }\n}\n')

    def test_transcendental_producer(self):
        """#1445 E1: a producer body with declared software arithmetic (tanh's `math.exp ... {kcert.arithmetic =
        "fp32-exp-approx/v1"}`) is straight-line: the attribute dictionary is not a region."""
        tanh = stage('aten.tanh.default', ['vlad_t'], 'v')
        clone = stage('aten.clone.default', ['v'], 'u')
        self.assertIn('{kcert.arithmetic = ', tanh.source.decode())
        body = fusion_inline.producer_parts(tanh.source)[3]
        self.assertTrue(any('math.exp' in line for line in body))
        fused = fusion_inline.inline_kernel(tanh, clone, ('s17', 0))
        text = fused.source.decode()
        self.assertEqual(text.count('memref.store'), 1)
        self.assertIn('math.exp', text)
        self.assertIn('{kcert.arithmetic = "fp32-exp-approx/v1"}', text)
        with self.assertRaises(lower.Unsupported):      # a brace outside a declared-arithmetic attribute still refuses
            fusion_inline.producer_parts(tanh.source.replace(b'{kcert.arithmetic = "fp32-exp-approx/v1"}',
                                                             b'{kcert.other = 1}'))


class JoinedConsumer(unittest.TestCase):
    """#1445 E2-LN: an inline range may end at a joined LayerNorm node in the raw mean order (or its serial
    fallback), and a saved group with `counts` decodes with KCERT_LAYERNORM_RAW unset."""

    class Ex:
        def whole_info(self, group):
            return {} if group['count'] > 1 else None

    def test_joined_consumer_kinds(self):
        ex = self.Ex()
        row = {'kind': 'layernorm_row', 'lanes': 32, 'steps': 4, 'warps': 4}
        self.assertTrue(fusion_inline.joined_consumer(ex, {'first': 3, 'count': 4, 'plan': dict(row, mean_order='raw')}))
        self.assertTrue(fusion_inline.joined_consumer(ex, {'first': 3, 'count': 4, 'plan': row}))   # saved: raw
        self.assertFalse(fusion_inline.joined_consumer(ex, {'first': 3, 'count': 4,
                                                            'plan': dict(row, mean_order='shifted')}))
        self.assertTrue(fusion_inline.joined_consumer(ex, {'first': 3, 'count': 4, 'plan': {'kind': 'layernorm_whole'}}))
        self.assertFalse(fusion_inline.joined_consumer(ex, {'first': 3, 'count': 4, 'plan': {'kind': 'softmax_row'}}))
        self.assertFalse(fusion_inline.joined_consumer(ex, {'first': 3, 'count': 1, 'plan': dict(row, mean_order='raw')}))

    def test_raw_order_decodes_without_the_flag(self):
        import family_layernorm
        self.assertFalse(family_layernorm.RAW_ALLOWED)   # the suite runs without KCERT_LAYERNORM_RAW
        stage_ = {'role': 'whole', 'row_safe': True, 'rows': 8, 'width': 128, 'epsilon': 1e-5,
                  'buffers': {'x': ('s1', 0), 'gamma': ('s2', 0), 'beta': ('s3', 0)}}
        plan = family_layernorm.row_default(128, mean_order='raw')
        kernels, _ = family_layernorm.kernels(stage_, plan, [], ('s4', 0))
        self.assertEqual(kernels[0].notes['mean_order'], 'raw')
        # the search offers no order flip without the flag
        self.assertFalse(any(m.get('mean_order') == 'shifted' for m in family_layernorm.moves(stage_, plan, False)
                             if m.get('kind') == 'layernorm_row' and (m['lanes'], m['steps'], m['warps']) ==
                             (plan['lanes'], plan['steps'], plan['warps'])))


if __name__ == '__main__':
    unittest.main()
