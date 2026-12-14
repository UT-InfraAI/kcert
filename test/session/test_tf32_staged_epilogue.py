"""The checked C3 scalar epilogue at the shared-memory staging writes."""
import re
import unittest

from bench.export.l1 import L1StageSpec, export_l1_kernel, export_l1_stages
from bench.kernelbench.l1.conv.conv_standard import workload
from kcert import Rejected


def conv_shape(ic, oc, width):
    return workload.Conv(10 * oc, oc, ic, (width, width), (3, 3), padding=(1, 1), bias=True)


def relu_source(shape):
    text = workload.source(shape).decode()
    anchor = '          %out_index = arith.addi %out_base, %position : index\n'
    store = 'memref.store %biased, %output[%out_index]'
    assert text.count(anchor) == text.count(store) == 1
    relu = ('          %nonpositive = arith.cmpf ole, %biased, %zero_float : f32\n'
            '          %activated = arith.select %nonpositive, %zero_float, %biased : f32\n')
    return text.replace(anchor, relu + anchor).replace(store, store.replace('%biased', '%activated')).encode()


def stage_session(source, contract):
    exported = export_l1_kernel(source, contract, name='vgg_conv_bias_relu',
                                stage_id='conv', policy=workload.POLICY)
    return exported.open_session(target='a100@v0', device='a100')


def lower(session):
    return session.lower('conv', 'contraction.tf32_row_conv_epilogue', grid=216, policy=workload.POLICY)


class StagedEpilogueTests(unittest.TestCase):
    def test_real_bias_precedes_staging(self):
        shape = conv_shape(64, 128, 112)
        session = lower(stage_session(relu_source(shape), workload.premised_contract(shape, power=54)))
        emission = session.emit_one('conv').decode()
        self.assertEqual(session.emission_assurance('conv')['label'], 'async-sync-proved')
        self.assertRegex(emission, r'"memref\.load"\(%v2, %v\d+\) : \(memref<128xf32>, index\) -> \(f32\)')
        self.assertIn('"arith.addf"', emission)
        self.assertIn('"arith.cmpf"', emission)
        self.assertIn('vector.from_elements', emission)
        self.assertIn('vector.store', emission)
        self.assertNotIn('bar.warp', emission)
        self.assertNotIn('%ktg_pfast', emission)

    def test_aligned_staging_and_scalar_fallback(self):
        shape = conv_shape(64, 128, 128)
        session = lower(stage_session(relu_source(shape), workload.premised_contract(shape)))
        emission = session.emit_one('conv').decode()
        self.assertEqual(session.emission_assurance('conv')['label'], 'async-sync-proved')
        self.assertIn('vector.from_elements', emission)
        self.assertIn('vector.store', emission)
        self.assertIn('"memref.store"', emission)
        self.assertNotIn('bar.warp', emission)

    def test_partial_rows_read_only_initialized_bias(self):
        shape = conv_shape(64, 128, 112)
        contract = workload.premised_contract(shape, power=54)
        contract['scalars'][0].update(lower=0, upper=1)
        contract['buffers'][shape.arguments['bias']]['initialized'][0]['length'] = ['constant', 4]
        session = lower(stage_session(relu_source(shape), contract))
        emission = session.emit_one('conv').decode()
        self.assertEqual(session.emission_assurance('conv')['label'], 'async-sync-proved')
        # Safe-selected channel index falls back to 0 (%v8) for inactive rows before loading bias (%v2)
        m = re.search(r'(%v\d+) = "arith\.select"\(%v\d+, %v\d+, %v\d+\) : \(i1, index, index\) -> \(index\)\n(?:.*\n){0,8}.*"memref\.load"\(%v2, \1\) : \(memref<128xf32>, index\) -> \(f32\)', emission)
        self.assertIsNotNone(m)

    def test_missing_operand_premise_refused(self):
        shape = conv_shape(64, 128, 112)
        for missing in ('finite-magnitude', 'no-subnormal'):
            with self.subTest(missing=missing):
                contract = workload.premised_contract(shape, power=54)
                contract['values'] = [v for v in contract['values'] if not (v['argument'] == 0 and v['kind'] == missing)]
                with self.assertRaises(Rejected):
                    lower(stage_session(relu_source(shape), contract)).emit_one('conv')

    def test_internal_vgg_activation_requires_operand_evidence(self):
        # VGG16's first conv, bias and ReLU produce the 224² input of s2.
        stem, second = conv_shape(3, 64, 224), conv_shape(64, 64, 224)
        program = export_l1_stages([
            L1StageSpec('stem', relu_source(stem), workload.contract(stem),
                        ['x', 'w0', 'b0', 'hidden', ('const', stem.rows)]),
            L1StageSpec('conv', relu_source(second), workload.premised_contract(second, power=54),
                        ['hidden', 'w2', 'b2', 'y', ('const', second.rows)], policy=workload.POLICY),
        ], name='vgg16_prefix')
        self.assertIn('memref.alloc()', program.mlir)
        session = program.open_session(target='a100@v0', device='a100')
        with self.assertRaises(Rejected):
            lower(session).emit_one('conv')

    def test_column_load_cannot_be_hoisted_as_channel_load(self):
        shape = conv_shape(64, 128, 112)
        original = relu_source(shape).decode()
        source = original.replace(f'memref<{shape.oc}xf32>', f'memref<{shape.out_plane}xf32>')
        source = source.replace('%bias[%channel]', '%bias[%position]')
        contract = workload.premised_contract(shape, power=54)
        contract['buffers'][shape.arguments['bias']]['initialized'][0]['length'] = ['constant', 4 * shape.out_plane]
        session = stage_session(source, contract)
        with self.assertRaises(Rejected):
            lower(session).emit_one('conv')

    def test_multirow_shape_refused(self):
        shape = conv_shape(256, 256, 28)
        with self.assertRaises(Rejected):
            lower(stage_session(relu_source(shape), workload.premised_contract(shape))).emit_one('conv')
