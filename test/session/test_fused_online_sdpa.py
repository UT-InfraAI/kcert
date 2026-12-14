"""Exercise the decoded scalar attention stage through the public Session."""
import math
import struct
import unittest

from bench.kernelbench.l1.gemm.sdpa.fused_online import session, source
from kcert.session import DEFAULT_CORE


def caller(tensors, active):
    allocations, arguments = [], []
    for i, values in enumerate(tensors):
        payload = struct.pack(f'<{len(values)}f', *values)
        address = (i + 1) * 4096
        allocations.append({'identity': i, 'size': len(payload), 'base': address, 'virtual_base': address,
                            'readable': True, 'writable': i == 3, 'live': True, 'bytes': list(payload)})
        arguments.append({'allocation': i, 'offset': 0, 'extent': len(values), 'stride': 1})
    return {'allocations': allocations, 'arguments': arguments + [{'integer': active}]}


class FusedOnlineSdpa(unittest.TestCase):
    @unittest.skipUnless(DEFAULT_CORE.is_file(), 'requires extracted public compiler')
    def test_decoded_words_and_tail(self):
        for pairs, length, dim, active, causal, scale in [(2, 3, 2, 5, True, None), (1, 65, 1, 1, False, -0.5)]:
            with self.subTest(length=length):
                size = pairs * length * dim
                q = [0.2 - (i % 4) * 0.0625 for i in range(size)]
                k = [(i % 7 - 3) * 0.0625 for i in range(size)]
                v = [(i % 13 - 6) * 0.125 for i in range(size)]
                inputs = caller((q, k, v, [-7.0] * size), active)
                s = session(pairs, length, dim, scale=scale, causal=causal)
                serial = s.execute(inputs, original=True)['allocations']
                mapped = s.execute(inputs)['allocations']
                self.assertEqual(serial, mapped)
                actual = struct.unpack(f'<{size}f', bytes(mapped[3]['bytes']))
                for row in range(active):
                    first = row // length * length
                    keys = range(first, row + 1 if causal else first + length)
                    scores = [sum(q[row * dim + d] * k[j * dim + d] for d in range(dim)) for j in keys]
                    weights = [math.exp(x * (1 if scale is None else scale)) for x in scores]
                    for d in range(dim):
                        expected = sum(w * v[j * dim + d] for w, j in zip(weights, keys)) / sum(weights)
                        self.assertAlmostEqual(actual[row * dim + d], expected, delta=1e-6)
                self.assertEqual(actual[active * dim:], (-7.0,) * ((pairs * length - active) * dim))

    def test_geometry_and_scale(self):
        for length, dim, scale in [(0, 32, 1), (16385, 32, 1), (65, 129, 1), (65, 32, math.nan)]:
            with self.subTest(length=length, dim=dim, scale=scale), self.assertRaises(ValueError):
                source(1, length, dim, scale=scale, causal=False)


@unittest.skipUnless(DEFAULT_CORE.is_file(), 'requires extracted public compiler')
class MaterializedAttention(unittest.TestCase):
    def test_packed_l3_sources_and_allocation(self):
        from tempfile import TemporaryDirectory
        from kcert import discover_subgraphs
        from kcert.launch import CompiledPipeline
        from bench.kernelbench.l1.gemm.sdpa.materialized import program, POLICY, TF32_POLICY, SCENES, STAGES

        for model, (shape, _) in SCENES.items():
            exported = program(*shape, model=model)
            original = exported.open_session(allowed_policies=('exact', POLICY, TF32_POLICY))
            match = next(m for m in discover_subgraphs(original) if m.family == 'attention.fused_online_sdpa')
            self.assertEqual(match.stages, STAGES)
            self.assertEqual(match.inferred_params, dict(zip(('pairs', 'length', 'dim'), shape)))
            for variant, policy in [('strict', POLICY), ('tf32_qk', TF32_POLICY)]:
                with self.subTest(model=model, variant=variant), TemporaryDirectory() as dest:
                    fused = original.lower(match.stages, match.family, variant=variant, names=['attention'])
                    stage, = fused.stages()
                    self.assertEqual(stage.policy, policy)
                    self.assertEqual(stage.launch.dynamic_smem, 0)
                    self.assertEqual(stage.launch.block, (64, 1, 1))
                    assur = fused.emission_assurance(stage.id)
                    self.assertEqual(assur['label'], 'async-sync-proved')
                    self.assertEqual(assur['theorem'], 'Kcert.Core.FusedSdpaCompositeEmission.sdpa_emit_proved')
                    receipt = fused.build(dest)
                    plan = CompiledPipeline.from_build(receipt.manifest_path, compile_cubins=False).plan
                    self.assertEqual(plan.total_internal_bytes, 0)
                    artifact = (receipt.manifest_path.parent / 'attention.mlir').read_text()
                    self.assertIn('gpu.barrier', artifact)
                    self.assertIn(f'// kcert.dynamic_smem_bytes = {512 * shape[2] + 17408}', artifact)
                    self.assertEqual('4096 : i32' in artifact, variant == 'tf32_qk')

    def test_refuse_changed_source_or_unbounded_operands(self):
        from dataclasses import replace
        from kcert import Rejected
        from bench.kernelbench.l1.gemm.sdpa.materialized import program, POLICY, STAGES

        exported = program(2, 65, 16)
        mutated = exported.mlir.replace('arith.divf %e, %sum', 'arith.mulf %e, %sum')
        self.assertNotEqual(mutated, exported.mlir)
        candidates = [replace(exported, mlir=mutated)]
        for i in range(3):
            contract = dict(exported.contract)
            contract['values'] = [entry for entry in contract['values'] if entry['argument'] != i]
            candidates.append(replace(exported, contract=contract))
        for candidate in candidates:
            s = candidate.open_session(allowed_policies=('exact', POLICY))
            with self.assertRaises(Rejected) as caught:
                s.lower(STAGES, 'attention.fused_online_sdpa', names=['attention'])
            self.assertEqual(caught.exception.code, 'template_refused')

    def test_concrete_caller_checks_operand_words(self):
        from bench.kernelbench.l1.gemm.sdpa.materialized import session as packed_session

        s = packed_session(1, 2, 2)
        values = [[0.125] * 4, [-0.125] * 4, [0.5] * 4, [0.0] * 4]
        concrete = caller(values, 2)
        concrete['arguments'].pop()
        self.assertTrue(s.validate_caller(concrete))
        values[0][0] = 0.25
        outside = caller(values, 2)
        outside['arguments'].pop()
        self.assertFalse(s.validate_caller(outside))

    def test_structural_prefix_bindings(self):
        from bench.kernelbench.l1.gemm.sdpa.fused_online import session as structural_session
        for causal, scale in ((True, None), (False, None), (True, -0.25), (False, 0.125)):
            for tf32 in (False, True):
                with self.subTest(causal=causal, scale=scale, tf32=tf32):
                    fused = structural_session(2, 65, 16, scale=scale, causal=causal, cooperative=True, tf32=tf32)
                    stage, = fused.stages()
                    self.assertEqual(stage.launch.grid, (4, 1, 1))
                    self.assertEqual(stage.launch.dynamic_smem, 0)
                    self.assertEqual(fused.emission_assurance(stage.id)['label'], 'async-sync-proved')
                    emitted = fused.mlir('attention')
                    self.assertIn('// kcert.dynamic_smem_bytes = 25600', emitted)
                    self.assertEqual(emitted.count('arith.minui'), 155 if causal else 153)
                    if scale is not None:
                        scale_bits = struct.unpack('<I', struct.pack('<f', scale))[0]
                        self.assertIn(f'0x{scale_bits:08X} : f32', emitted)
                    self.assertEqual('4096 : i32' in emitted, tf32)

    def test_refuse_causal_proposal_on_dense_source(self):
        from bench.kernelbench.l1.gemm.sdpa.fused_online import scalar_program
        from bench.kernelbench.l1.gemm.sdpa.materialized import POLICY
        from kcert import Rejected, Session
        dense = scalar_program(1, 4, 2, scale=None, causal=False)
        unmodified = Session(dense.mlir, dense.contract, target='h100@v0', allowed_policies=('exact', POLICY))
        with self.assertRaises(Rejected) as caught:
            unmodified.lower('attention', 'attention.fused_online_sdpa', pairs=1, length=4, dim=2,
                             causal=True, names=['attention'])
        self.assertEqual(caught.exception.code, 'template_refused')

    def test_wide_and_tensor_core_deployment_contract(self):
        from bench.kernelbench.l1.gemm.sdpa.fused_online import session as structural_session
        from bench.kernelbench.l1.gemm.sdpa.materialized import MMA_POLICY, TF32_WIDE_POLICY
        for dim, scale, magnitude in [(64, None, 0.49), (96, -0.125, 0.99), (96, 1.0, 0.24)]:
            for native_mma in (True, False):
                with self.subTest(dim=dim, scale=scale, mma=native_mma):
                    s = structural_session(1, 1, dim, scale=scale, causal=True, cooperative=True, tf32=True,
                                           native_mma=native_mma, wide_inputs=True)
                    stage, = s.stages()
                    self.assertEqual(stage.policy, MMA_POLICY if native_mma else TF32_WIDE_POLICY)
                    self.assertEqual(stage.launch.dynamic_smem, 0)
                    self.assertEqual(s.emission_assurance(stage.id)['label'], 'async-sync-proved')
                    emitted = s.mlir('attention')
                    self.assertIn(f'// kcert.dynamic_smem_bytes = {512 * dim + 17408}', emitted)
                    self.assertEqual('nvvm.mma.sync' in emitted, native_mma)
                    self.assertIn('math.fma', emitted)
                    values = [[magnitude] * dim, [-magnitude] * dim, [0.75] * dim, [0.0] * dim]
                    self.assertTrue(s.validate_caller(caller(values, 1)))
                    values[0][1] = 2.0**-149
                    self.assertEqual(s.validate_caller(caller(values, 1)), not native_mma)
                    values[0][1] = 1.0 if magnitude > 0.5 else 0.5 if magnitude > 0.25 else 0.25
                    self.assertFalse(s.validate_caller(caller(values, 1)))

    def test_pruned_strict_and_mma_keep_distinct_caller_premises(self):
        from bench.kernelbench.l1.gemm.sdpa.fused_online import session as structural
        for mma in (False, True):
            variant = 'tf32_mma_pruned' if mma else 'strict_warp'
            with self.subTest(variant=variant):
                fused = structural(1, 3, 32, scale=-0.125, causal=True, cooperative=True,
                                   tf32=mma, wide_inputs=True, native_mma=mma, pruned=True)
                launch, = fused.stages()
                self.assertEqual(launch.launch.dynamic_smem, 0)
                self.assertEqual(fused.emission_assurance(launch.id)['label'], 'async-sync-proved')
                emitted = fused.mlir('attention')
                self.assertIn(f'// kcert.dynamic_smem_bytes = {512 * 32 + 17408}', emitted)
                self.assertEqual('nvvm.mma.sync' in emitted, mma)
                self.assertIn('math.fma', emitted)
                values = [[0.25] * (3*32) for _ in range(4)]
                values[0][0] = 2.0**-149
                self.assertEqual(fused.validate_caller(caller(values, 1)), not mma)

    def test_mma_rejects_missing_normal_contract_and_partial_depth(self):
        from bench.kernelbench.l1.gemm.sdpa.materialized import MMA_POLICY, STAGES, program
        from kcert import Rejected
        for dim, has_normals in [(32, False), (16, True), (10, True)]:
            s = program(1, 2, dim, native_mma=has_normals).open_session(allowed_policies=('exact', MMA_POLICY))
            with self.subTest(dim=dim, has_normals=has_normals), self.assertRaises(Rejected) as error:
                s.lower(STAGES, 'attention.fused_online_sdpa', variant='tf32_mma', names=['attention'])
            self.assertEqual(error.exception.code, 'template_refused')
