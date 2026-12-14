"""Register-A stores use source coordinates for NN, TT and batched NN."""
from pathlib import Path
import os
import json
import tempfile
from dataclasses import replace
import unittest

from bench.export.l1 import export_l1_kernel
from bench.kernelbench.l1.gemm.gemm_epilogue.workload import BIAS_SCALE_RESIDUAL, EpilogueShape
from kcert import Rejected, Session
from runtime.launch.tensor_map import TensorMapRejected, described_maps

ROOT = Path(__file__).resolve().parents[2]
EXE = Path(os.environ.get('KCERT_SOURCE_CORE', ROOT/'outputs/public-native/source_core'))


def launch_description(stage):
    # The description kcert.launch passes to tensor_map_parameters when it prepares this stage.
    return {'entry_point': stage['symbol'], 'argument_abi': stage['argument_abi'],
            'block_dim': stage['launch']['block'], 'grid_dim': stage['launch']['grid'],
            'dynamic_smem_bytes': stage['launch']['dynamic_smem'], 'tensor_maps': stage['tensor_maps'],
            'tensor_map_passing': stage['tensor_map_passing']}


def source(shape, *, premises=True):
    contract = shape.contract()
    if premises:
        contract['values'] = [clause for i in (0,1) for clause in (
            {'argument':i, 'kind':'finite-magnitude', 'format':'f32', 'magnitude_below_power':54},
            {'argument':i, 'kind':'no-subnormal', 'format':'f32'})]
    return export_l1_kernel(shape.source(), contract, stage_id='gemm')


def rne_stage(program):
    sess = Session(program.mlir, program.contract, target='h100@v0', executable=EXE,
                   allowed_policies=('exact','tf32-rne/v1'))
    return sess.lower('gemm', 'contraction.ordered_fp32_tiles_epilogue', integers=[128,128,16,32,64,4,2])


@unittest.skipUnless(EXE.is_file(), 'requires the extracted compiler')
class RegisterAPublication(unittest.TestCase):
    def test_register_a_pairs_and_operand_maps(self):
        views, steps = BIAS_SCALE_RESIDUAL
        for m,n,k,at,bt,batch in [(256,512,128,False,False,0), (512,256,128,True,True,0),
                                   (512,256,128,False,False,256), (256,512,32,False,False,0)]:
            with self.subTest(m=m,n=n,k=k,at=at,batch=batch):
                shape = EpilogueShape(m,n,k,'gemm', views=views, steps=steps, a_transposed=at,
                                      b_transposed=bt, batch_rows=batch)
                program = source(shape)
                scheduled = rne_stage(program)
                selected = scheduled.lower('gemm','contraction.strided_leaf',variant='direct_rne_epilogue',grid=4)
                self.assertEqual([s.id for s in selected.stages()], ['gemm'])
                emitted = selected.emit_one('gemm', argument_metadata='none')
                self.assertIn(b'@wide_tma_rne_gemm_rs_epilogue', emitted)
                with tempfile.TemporaryDirectory() as dest:
                    manifest = json.loads(selected.build(dest).manifest_path.read_text())
                launch, = manifest['stages']
                self.assertEqual([(m['operand'],m['element'],m['view']) for m in launch['tensor_maps']['maps']],
                                 [('X','f32',0),('B','tf32-rne',1)])
                # The runtime admits the epilogue entry's maps at prepare() and still refuses a moved B box.
                description = launch_description(launch)
                self.assertEqual(len(described_maps(description)), 2)
                shifted = json.loads(json.dumps(description))
                shifted['tensor_maps']['maps'][1]['shared_offset_bytes'] += 1024
                with self.assertRaises(TensorMapRejected):
                    described_maps(shifted)
                self.assertEqual([a['buf'] for a in launch['args'][:3]], [0,1,2] if at else [1,0,2])
                self.assertIn(b'vector.store', emitted)
                self.assertIn(b'epb_', emitted)
                self.assertIn(b'arith.mulf', emitted)
                self.assertIn(b'm64n256k8.f32.tf32.tf32', emitted)
                checked = scheduled.lower('gemm','contraction.strided_leaf',variant='direct_rne_epilogue',
                                          operand_path='register-a',grid=4)
                self.assertEqual(emitted, checked.emit_one('gemm',argument_metadata='none'))
                replay = Session.replay(program.mlir,program.contract,checked.recipe(),executable=EXE)
                self.assertEqual(replay.candidate_identity,checked.candidate_identity)

    def test_refused_incompatible_layout_or_domains(self):
        views,steps = BIAS_SCALE_RESIDUAL
        for bt,premises in ((True,True),(False,False)):
            with self.subTest(bt=bt,premises=premises):
                shape = EpilogueShape(256,512,128,'gemm',views=views,steps=steps,b_transposed=bt)
                tile=rne_stage(source(shape,premises=premises))
                with self.assertRaises(Rejected):
                    tile.lower('gemm','contraction.strided_leaf',variant='direct_rne_epilogue',
                               grid=4,operand_path='register-a')

    def test_refuses_residual_that_aliases_output(self):
        views, steps = BIAS_SCALE_RESIDUAL
        shape = EpilogueShape(256,512,128,'gemm',views=views,steps=steps,b_transposed=False)
        exported = source(shape)
        aliased = replace(exported, mlir=exported.mlir.replace('func.call @gemm(%a, %b, %c, %bias, %residual,',
                                                               'func.call @gemm(%a, %b, %c, %bias, %c,'))
        with self.assertRaises(Rejected):
            rne_stage(aliased).lower('gemm','contraction.strided_leaf',variant='direct_rne_epilogue',
                                     grid=4,operand_path='register-a')
