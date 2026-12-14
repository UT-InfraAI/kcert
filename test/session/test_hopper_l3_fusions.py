"""Replay the exact rewrites against the full public L3 model contracts."""
from pathlib import Path
import unittest

from bench.export.l3 import export_l3_model
from bench.export.l3_fusions import apply_fusion
from kcert import Session
from kcert.session import DEFAULT_CORE


ROOT = Path(__file__).resolve().parents[2]


@unittest.skipUnless(DEFAULT_CORE.is_file(), 'requires extracted public compiler')
@unittest.skipUnless((ROOT/'outputs/l3-source-constructions/models/08-sources.json.gz').is_file(),
                     'requires archived L3 graph constructions')
class HopperFusions(unittest.TestCase):
    def test_source_and_recipe(self):
        cases = {8:(1,3), 18:(1,1), 47:(2,2)}
        for model,(groups,removed) in cases.items():
            for fast in (False,True):
                with self.subTest(model=model,tf32=fast):
                    options = {"hopper_cat_convolution": True} if model == 18 else {"hopper_l3_fusion": True}
                    exp = export_l3_model(model, target_profile='h100@v0', **options,
                                          tf32=fast, prefer_wgmma=fast)
                    s = exp.open_session(target='h100@v0', device='fusion-regression')
                    initial = {st.id for st in s.stages()}
                    for hint in exp.stage_hints:
                        s = apply_fusion(s, hint)
                    fused = [st for st in s.stages() if st.id not in initial]
                    self.assertEqual(len(fused), groups)
                    self.assertEqual(len(s.stages()), len(initial)-removed)
                    for stage in fused:
                        self.assertEqual(stage.state, 'lowered')
                        self.assertIn(b'gpu.func',s.emit_one(stage.id))
                    replay = Session.replay(exp.mlir,exp.contract,s.recipe(),device='fusion-regression')
                    self.assertEqual(s.candidate_identity, replay.candidate_identity)


    def test_general_schedule_preserves_both_original_cat_plans(self):
        for tf32 in (False, True):
            options = dict(target_profile="h100@v0", tf32=tf32, prefer_wgmma=tf32)
            original = export_l3_model(18, **options)
            general = export_l3_model(18, hopper_l3_fusion=True, **options)
            self.assertEqual(general.mlir, original.mlir)
            self.assertEqual(general.stage_hints, original.stage_hints)
            self.assertFalse(any("cat_convolution" in hint.notes for hint in general.stage_hints))
