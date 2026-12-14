"""Captured GPT attention cut with the original pitched mask and tree softmax."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session
from kcert.program import format_program_mlir, parse_program_mlir
from runtime.export.program_builder import ProgramBuilder

from .materialized import input_contract, schedule

SCALE_WORD = 0x3DD105EC
SCALE = 1 / 96**0.5
STAGES = {
    43: ('s3_bmm', 's4_eq_Scalar', 's5_mul_Tensor', 's6_masked_fill_Scalar', 's7_softmax', 's10_bmm'),
    44: ('s5_bmm', 's6_eq_Scalar', 's7_mul_Tensor', 's8_masked_fill_Scalar', 's9_softmax', 's12_bmm'),
}


def prepared_source(model, *, archive_track='strict', **options):
    if model not in STAGES:
        raise ValueError('expected the captured #43 or #44 GPT source')
    if archive_track not in ('strict', 'tf32'):
        raise ValueError('unknown archived GPT track')
    suffix = '_wgmma' if archive_track == 'tf32' else ''
    folder = Path(__file__).resolve().parent / 'captures' / f'model_{model}{suffix}_seg0'
    mlir_path = folder / 'pipeline.mlir'
    contract_path = folder / 'pipeline_contract.json'
    if not mlir_path.is_file():
        folder = Path(__file__).resolve().parents[3] / 'l3/kcert/h100' / f'model_{model}{suffix}_seg0'
        mlir_path = folder / 'source.mlir'
        contract_path = folder / 'contract.json'
    original = Session(mlir_path, json.loads(contract_path.read_text()), **options)
    pack = 's9_clone' if model == 43 else 's11_clone'
    ordered = [s.id for s in original.stages()]
    first = ordered.index(STAGES[model][0])
    end = ordered.index(pack)
    for preceding in reversed(ordered[first:end]):
        original = original.reorder(preceding, pack)
    return original


def program(model, prepared, *, wide_inputs=False, native_mma=False, norm_inputs=False):
    ir, _ = parse_program_mlir(prepared.mlir())
    ordered = [s['id'] for s in ir['stages']]
    first = ordered.index(STAGES[model][0])
    selected = ir['stages'][first:first + 6]
    if tuple(s['id'] for s in selected) != STAGES[model]:
        raise ValueError('the captured QK, mask, scale, fill, softmax and PV stages must be adjacent')
    buffers = ir['buffers']
    qk, eq, scale, fill, norm, pv = [s['args'] for s in selected]
    if (qk[2] != scale[0] or eq[1] != fill[1] or scale[1] != fill[0] or fill[2] != norm[0] or norm[1] != pv[0]):
        raise ValueError('the captured score and mask edges do not connect to PV')
    def root(index):
        b = buffers[index]
        offset = 0
        while b['kind'] == 'subview':
            offset += b['offset']
            index = b['base']
            b = buffers[index]
        return index, offset
    bindings = [qk[0], qk[1], pv[1], pv[2], eq[0], qk[2], eq[1], scale[1], fill[2], norm[1]]
    roles = ['q', 'k', 'v', 'out', 'mask', 'scores', 'mask_bits', 'scaled', 'masked', 'probabilities']
    roots = {root(arg['buf'])[0]: name for name, arg in zip(roles, bindings)}
    if len(roots) != len(roles):
        raise ValueError('the captured mask or attention buffers alias')
    builder = ProgramBuilder(f'model_{model}_pitched_gpt_attention')
    for index, name in roots.items():
        b = buffers[index]
        if name in roles[:5]:
            builder.add_public_buffer(name, b['extent'], b['elem'], role='output' if name == 'out' else 'input', alignment=16)
        else:
            builder.add_internal_buffer(name, b['extent'], b['elem'])
    for i in (0, 1, 2, 4):
        builder.add_separation(i, 3)
    for clause in input_contract(96, SCALE, wide_inputs, native_mma, model if norm_inputs else None):
        builder.add_value_premise(clause)
    for st in selected:
        args = []
        for arg in st['args']:
            if arg['kind'] == 'index' and arg['index_kind'] == 'const':
                args.append(('const', arg['value']))
            else:
                index = arg['buf']
                base, offset = root(index)
                args.append(('subview', roots[base], offset, buffers[index]['len']) if buffers[index]['kind'] == 'subview'
                            else ('buffer', roots[base]))
        builder.add_stage(st['id'], format_program_mlir(ir, st['id']), args)
    return builder.build()


def session(model, *, tf32=False, native_mma=False, wide_inputs=False, pruned=False, norm_inputs=False, archive_track='strict', **options):
    exported = program(model, prepared_source(model, archive_track=archive_track, **options), wide_inputs=wide_inputs, native_mma=native_mma, norm_inputs=norm_inputs)
    variant, policy = schedule(tf32, native_mma, wide_inputs, pruned, norm_inputs)
    session = exported.open_session(allowed_policies=('exact', policy), **options)
    return session.lower(STAGES[model], 'attention.fused_online_sdpa', names=['attention'], variant=variant,
                         causal=True, scale_word=SCALE_WORD, wide_inputs=wide_inputs, **({"norm_inputs": True} if norm_inputs else {}))
