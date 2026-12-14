"""Original GPT source and deployment refusals for the external pitched mask."""
from dataclasses import replace
from pathlib import Path
import os
import unittest

from bench.kernelbench.l1.gemm.sdpa import gpt_capture, materialized
from kcert import Rejected, discover_subgraphs
from kcert.contract import synthesize_witness
from kcert.program import parse_program_mlir

ROOT = Path(__file__).resolve().parents[2]
CORE = Path(os.getenv('KCERT_SOURCE_CORE', ROOT / 'outputs/public-native/source_core'))


@unittest.skipUnless(CORE.is_file(), 'requires the public extracted compiler')
class CapturedGpt(unittest.TestCase):
    def test_decoded_schedule_and_pitched_mask_refusal(self):
        from bench.export.l3 import export_l3_model

        for model in (43, 44):
            for variant, policy in (('strict', materialized.POLICY), ('tf32_mma', materialized.MMA_POLICY),
                                    ('tf32_qk', materialized.TF32_WIDE_POLICY)):
                with self.subTest(model=model, variant=variant):
                    exported = export_l3_model(model, target_profile='h100@v0', attention_cut=variant,
                                               wide_attention_inputs=True)
                    source = exported.open_session(executable=CORE)
                    match, = [m for m in discover_subgraphs(source) if m.stages == gpt_capture.STAGES[model]]
                    self.assertEqual(match.inferred_params, dict(pairs=1024, length=512, dim=96,
                                                                causal=True, scale_word=gpt_capture.SCALE_WORD))
                    fused = source.lower(match.stages, match.family, names=['attention'], variant=variant, wide_inputs=True)
                    stage, = fused.stages()
                    self.assertEqual((stage.launch.grid, stage.policy), ((8192, 1, 1), policy))
                    self.assertIn('llvm.intr.trap', fused.mlir('attention'))
                    self.assertIn('memref<523776xf32>', fused.mlir('attention'))
                    ir, _ = parse_program_mlir(exported.mlir)
                    witness = synthesize_witness(ir, exported.contract)
                    for pattern in ([0], [0, 0, 128, 63]):
                        # All zeros fails at (0,0); all ones fails at (0,1).
                        witness['allocations'][4]['buffer']['bytes'] = pattern
                        witness['allocations'][3]['buffer']['bytes'] = [0xA7]
                        self.assertFalse(fused.validate_caller(witness))
                        self.assertEqual(witness['allocations'][3]['buffer']['bytes'], [0xA7])

    def test_refuses_mutated_pitched_mask_or_reciprocal(self):
        for model in (43, 44):
            prepared = gpt_capture.prepared_source(model, executable=CORE)
            exported = gpt_capture.program(model, prepared, wide_inputs=True)
            self.assertEqual(sum(s['op'] == 'reorder' for s in prepared.recipe()['steps']), 5)
            for old, new in [('arith.constant 1024 : index', 'arith.constant 512 : index'),
                             ('arith.divf', 'arith.mulf')]:
                with self.subTest(model=model, op=old):
                    changed = exported.mlir.replace(old, new, 1)
                    self.assertNotEqual(changed, exported.mlir)
                    source = replace(exported, mlir=changed).open_session(executable=CORE, allowed_policies=('exact', materialized.POLICY))
                    with self.assertRaises(Rejected) as refusal:
                        source.lower(gpt_capture.STAGES[model], 'attention.fused_online_sdpa', variant='strict',
                                     names=['attention'], wide_inputs=True)
                    self.assertEqual(refusal.exception.code, 'template_refused')

    def test_original_rna_and_split_product_source(self):
        from bench.export.l3 import export_l3_model
        for model in (43,44):
            exported = export_l3_model(model, target_profile='h100@v0', attention_cut='tf32_mma_pruned',
                                       tf32=True, norm_attention_inputs=True)
            original = exported.open_session(executable=CORE)
            match, = [m for m in discover_subgraphs(original) if m.stages == gpt_capture.STAGES[model]]
            self.assertTrue(match.inferred_params['source_tf32'])
            lowered = original.lower(match.stages, match.family, variant='tf32_mma_pruned', wide_inputs=True,
                                     norm_inputs=True, names=['attention'])
            self.assertEqual(lowered.stages()[0].policy, materialized.MMA_NORM_POLICY)
            ir, _ = parse_program_mlir(exported.mlir)
            for index, old, new in [(0, 'arith.cmpi ugt,', 'arith.cmpi uge,'),
                                    (-1, 'arith.subf', 'arith.addf')]:
                # Mutate the QK rounding gate or the low PV residual in its own function.
                symbol = ir['stages'][index]['symbol']
                start = exported.mlir.index(f'func.func @{symbol}(')
                stop = exported.mlir.find('func.func @', start + 1)
                stop = len(exported.mlir) if stop < 0 else stop
                body = exported.mlir[start:stop]
                self.assertIn(old, body)
                changed = exported.mlir[:start] + body.replace(old, new, 1) + exported.mlir[stop:]
                s = replace(exported, mlir=changed).open_session(executable=CORE)
                with self.assertRaises(Rejected):
                    s.lower(match.stages, match.family, variant='tf32_mma_pruned', wide_inputs=True,
                            norm_inputs=True, names=['attention'])
