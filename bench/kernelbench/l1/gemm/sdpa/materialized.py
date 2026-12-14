"""Four materialized L3 attention stages (archived score/value BMMs, family softmax), including the depth-major packed K."""
from pathlib import Path
import struct


POLICY = 'fp32-fused-online-sdpa/v1'
TF32_POLICY = 'tf32-rna-fused-online-sdpa/v1'
TF32_WIDE_POLICY = 'tf32-rna-fused-online-sdpa-wide/v1'
MMA_POLICY = 'tf32-mma-fused-online-sdpa/v1'
NORM_POLICY = 'fp32-norm-fused-online-sdpa/v1'
MMA_NORM_POLICY = 'tf32-mma-norm-fused-online-sdpa/v1'


def input_power(dim, scale, wide_inputs):
    if wide_inputs:
        if scale is not None and abs(struct.unpack('>f', struct.pack('>f', scale))[0]) <= 0.125:
            return 0
        if dim <= 64:
            return -1
    return -2


def input_contract(dim, scale, wide_inputs, native_mma, norm_model=None):
    power = 2 if norm_model is not None else input_power(dim, scale, wide_inputs)
    v_power = 2 if norm_model in (43,44) else 0
    clauses = [{'argument': i, 'format': 'f32', 'kind': 'finite-magnitude', 'magnitude_below_power': p}
               for i, p in enumerate((power, power, v_power))]
    if native_mma:
        clauses.extend({'argument': i, 'format': 'f32', 'kind': 'no-subnormal'} for i in (0, 1))
    return clauses


def schedule(tf32, native_mma, wide_inputs, pruned=False, norm_inputs=False):
    if norm_inputs:
        if tf32 and not native_mma:
            raise ValueError('the norm-bounded TF32 source requires the native matrix schedule')
        if native_mma:
            return ('tf32_mma_pruned' if pruned else 'tf32_mma'), MMA_NORM_POLICY
        return ('strict_warp' if pruned else 'strict'), NORM_POLICY
    if pruned:
        if native_mma:
            return 'tf32_mma_pruned', MMA_POLICY
        if tf32:
            raise ValueError('pruned TF32 requires native MMA')
        return 'strict_warp', POLICY
    if native_mma:
        return 'tf32_mma', MMA_POLICY
    if tf32:
        return 'tf32_qk', TF32_WIDE_POLICY if wide_inputs else TF32_POLICY
    return 'strict', POLICY


STAGES = ('qk', 'stats', 'normalize', 'pv')
# B/H flatten to pairs in the packed core. The L3 frontend pre-scales Q and K.
# Stage ids in the archived-standing H100 pipeline (#1608): the score and value BMMs, and
# the single fused softmax row stage between them. The archived standing replaced the
# frontend's stats/apply softmax pair with that fused row kernel, so the packed core keeps
# the family stats/apply sources (the frontend emitted the same sources, up to kcert.id
# labels) and takes only the two BMM sources from the archive.
SCENES = {
    28: ((1576, 2, 64), ('s8_archived_bmm_lanes_2', 's9_archived_softmax_row', 's11_archived_bmm_lanes_1')),
    32: ((40, 2, 32), ('s9_archived_bmm_lanes_2', 's10_archived_softmax_row', 's12_archived_bmm_lanes_1')),
}


def archived_sources(model, geometry):
    """(source, index constants) of the archived score (qk) and value (pv) BMM stages."""
    from kcert.program import format_program_mlir, parse_program_mlir

    shape, names = SCENES[model]
    if geometry != shape:
        raise ValueError(f'model {model} requires packed geometry {shape}')
    path = Path(__file__).resolve().parents[3] / 'l3' / 'kcert' / 'h100' / f'model_{model}_seg0' / 'source.mlir'
    ir, _ = parse_program_mlir(path.read_text())
    selected = [next(st for st in ir['stages'] if st['id'] == name) for name in names]
    qk, softmax, pv = [st['args'] for st in selected]
    if qk[2] != softmax[0] or softmax[1] != pv[0]:
        raise ValueError('archived attention dataflow differs from the expected score and probability edges')
    return [(format_program_mlir(ir, st['id']), tuple(arg['value'] for arg in st['args'] if arg['kind'] == 'index'))
            for st in (selected[0], selected[2])]



def program(pairs, length, dim, *, model=None, safe=True, wide_inputs=False, native_mma=False):
    from bench.export.l3 import _import_l3_modules
    from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
    from runtime.export.program_builder import ProgramBuilder

    if not (pairs > 0 and 0 < length <= 16384 and 0 < dim <= 128):
        raise ValueError('attention dimensions are outside the bounded row theorem')
    rows = pairs * length
    if rows * dim >= 2**31:
        raise ValueError('attention extent exceeds the supported index range')
    _import_l3_modules()
    from family_softmax import stats_source, apply_source

    builder = ProgramBuilder('packed_dense_attention')
    for name in ('q', 'k', 'v', 'out'):
        builder.add_public_buffer(name, rows * dim, 'f32', role='output' if name == 'out' else 'input', alignment=16)
    for argument in range(3):
        builder.add_separation(argument, 3)
    for clause in input_contract(dim, None, wide_inputs, native_mma):
        builder.add_value_premise(clause)
    for name, size in [('scores', rows * length), ('maximum', rows), ('total', rows), ('probabilities', rows * length)]:
        builder.add_internal_buffer(name, size, 'f32')

    stages = (
        (LayoutShape(rows, length, dim, 'qk', batch_rows=length).source(), ('q', 'k', 'scores'), (rows, length, dim)),
        (stats_source(rows, length)[0], ('scores', 'maximum', 'total'), (rows,)),
        (apply_source(rows, length, safe=safe)[0], ('scores', 'maximum', 'total', 'probabilities'), (rows * length,)),
        (LayoutShape(rows, dim, length, 'pv', batch_rows=length).source(), ('probabilities', 'v', 'out'), (rows, dim, length)),
    )
    if model is not None:
        (qk_source, qk_consts), (pv_source, pv_consts) = archived_sources(model, (pairs, length, dim))
        if [qk_consts, pv_consts] != [stages[0][2], stages[3][2]]:
            raise ValueError('archived attention activity has changed')
        stages = ((qk_source, *stages[0][1:]), stages[1], stages[2], (pv_source, *stages[3][1:]))
    for name, (source, buffers, constants) in zip(STAGES, stages):
        args = [('buffer', key) for key in buffers] + [('const', value) for value in constants]
        builder.add_stage(name, source, args)
    return builder.build()


def session(pairs, length, dim, *, tf32=False, model=None, safe=True, native_mma=False, wide_inputs=False, pruned=False, **session_options):
    variant, policy = schedule(tf32, native_mma, wide_inputs, pruned)
    exported = program(pairs, length, dim, model=model, safe=safe, wide_inputs=wide_inputs, native_mma=native_mma)
    initial = exported.open_session(allowed_policies=('exact', policy), **session_options)
    return initial.lower(STAGES, 'attention.fused_online_sdpa', names=['attention'], variant=variant, wide_inputs=wide_inputs)
