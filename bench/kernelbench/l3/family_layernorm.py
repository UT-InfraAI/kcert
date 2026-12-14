"""Contiguous last-axis affine LayerNorm, including a checked row-plan join.

The serial statistics and apply stages preserve the construction's FP32 order.
The row plan states its two lane folds and oriented sum trees explicitly and is
always ``reordered``.  It writes only the normalized output, so it is offered
only after ``graph_info`` proves that neither saved statistic is observable.
No graph context means no row plan.  All plans use strict sqrt plus division.
"""
from __future__ import annotations

import math
import os
from pathlib import Path
import sys

import lower
from family_bn import contract, indent, module, word

FAMILY = 'layernorm'
OP = 'aten.native_layer_norm.default'
KINDS = {'layernorm_stats', 'layernorm_apply', 'layernorm_whole', 'layernorm_row'}
TAIL_OPS: set = set()
PARTS = True
GRID_LIMIT = 65535
ROW_GROUPS = (8, 16, 32)


def _refs(tree):
    if isinstance(tree, dict):
        if 'tensor' in tree:
            return [tree['tensor']]
        return [name for value in tree.values() for name in _refs(value)]
    if isinstance(tree, (list, tuple)):
        return [name for value in tree for name in _refs(value)]
    return []


def role_of(part):
    if part not in (0, 1):
        raise lower.Unsupported(OP, f'construction stage {part}; two expected')
    role = os.environ.get('KCERT_LAYERNORM_ROLE', ('stats', 'apply')[part])
    if role not in ('stats', 'apply', 'whole'):
        raise ValueError(f'KCERT_LAYERNORM_ROLE={role}')
    return role


def layer_norm(node, values, part=0):
    args, kwargs = list(node['args']), node.get('kwargs', {})
    args += [None] * (5 - len(args))
    x = lower.tensor(values, args[0])
    normalized = kwargs.get('normalized_shape', args[1])
    weight = lower.tensor(values, kwargs.get('weight', args[2]))
    bias = lower.tensor(values, kwargs.get('bias', args[3]))
    epsilon = kwargs.get('eps', args[4])
    names = _refs(node['outputs'])
    if len(names) != 3:
        raise lower.Unsupported(OP, 'expected output, saved mean and saved inverse standard deviation')
    y, mean, inverse = (values[name] for name in names)
    lower.require_f32(OP, x, weight, bias, y, mean, inverse)
    shape = list(x['shape'])
    if not shape or normalized != [shape[-1]]:
        raise lower.Unsupported(OP, f'only one contiguous normalized dimension, got {normalized}')
    width = shape[-1]
    rows = math.prod(shape[:-1])
    if rows < 1 or width < 1 or rows * width >= 2**31:
        raise lower.Unsupported(OP, f'unsupported dimensions {rows} x {width} (2^31-element limit)')
    pack = None
    if list(x['shape']) == shape and not lower.contiguous(x['shape'], x['stride']) and lower.dense(x['shape'], x['stride']):
        # a dense permuted input (Swin's patch embedding: conv output flattened and transposed): each stage first
        # copies it row-major into a workspace (pack_kernel); the folds then read the same words
        pack = {'shape': shape, 'stride': list(x['stride'])}
    for value in ((y,) if pack else (x, y)):
        if list(value['shape']) != shape or not lower.contiguous(value['shape'], value['stride']):
            raise lower.Unsupported(OP, f"noncontiguous or mismatched input/output {value['shape']} {value['stride']}")
    for value in (weight, bias):
        if list(value['shape']) != [width] or not lower.contiguous(value['shape'], value['stride']):
            raise lower.Unsupported(OP, 'noncontiguous or mismatched affine parameter')
    for value in (mean, inverse):
        if math.prod(value['shape']) != rows or not lower.contiguous(value['shape'], value['stride']):
            raise lower.Unsupported(OP, 'noncontiguous or mismatched saved statistic')
    # Writable allocations must be separate; readonly inputs may share storage.
    reads = {value['storage'] for value in (x, weight, bias)}
    writes = [value['storage'] for value in (y, mean, inverse)]
    if len(set(writes)) != 3 or reads.intersection(writes):
        raise lower.Unsupported(OP, 'aliased writable LayerNorm operands')
    if any(type(v.get('storage_offset')) is not int or v['storage_offset'] < 0
           for v in (x, weight, bias, y, mean, inverse)):
        raise lower.Unsupported(OP, 'invalid storage offset')
    try:
        epsilon = float(epsilon)
        epsilon_word = word(epsilon)
    except (TypeError, ValueError, OverflowError):
        raise lower.Unsupported(OP, 'epsilon is not finite positive FP32') from None
    if not math.isfinite(epsilon) or epsilon <= 0 or epsilon_word in ('0x00000000', '0x7F800000'):
        raise lower.Unsupported(OP, 'epsilon is not finite positive FP32')
    buffers = {name: (value['storage'], value['storage_offset']) for name, value in
               (('x', x), ('gamma', weight), ('beta', bias), ('out', y), ('mean', mean), ('inverse', inverse))}
    notes = {'op': 'layer_norm', 'node': node['index'], 'role': role_of(part),
             'rows': rows, 'width': width, 'epsilon': epsilon, 'row_safe': False}
    if pack:
        notes['pack'] = pack
    stage = make_info(notes, buffers, names)
    result = kernels(stage, baseline(stage), [], stage['out'])[0][-1]
    result.notes = notes
    result.layernorm_buffers, result.layernorm_values = buffers, names
    return result


LOWERINGS = {OP: layer_norm}


def make_info(notes, buffers, names):
    stats = notes['role'] == 'stats'
    result = {'family': FAMILY, **notes, 'buffers': dict(buffers), 'values': list(names),
              'out': buffers['inverse'] if stats else buffers['out'],
              'out_elements': notes['rows'] if stats else notes['rows'] * notes['width']}
    result.setdefault('row_safe', False)
    if notes['role'] == 'whole':
        result['scratch'] = [buffers['mean'][0], buffers['inverse'][0]]
        if result['row_safe']:
            result['unwritten'] = list(names[1:])
    return result


def info(kernel):
    return make_info(dict(kernel.notes), kernel.layernorm_buffers, kernel.layernorm_values)


def graph_info(stage, graph):
    """Enable omission only when all saved-statistic storage aliases are dead.

    This hook is called by the executor and single-stage checker, which have
    the complete captured graph.  A caller without that context stays safe by
    default: whole_plan returns None and row_kernels refuses the plan.
    """
    result = dict(stage, row_safe=False)
    result.pop('unwritten', None)
    result['row_refusal'] = 'complete graph context required to omit saved statistics'
    if not isinstance(graph, dict) or not isinstance(graph.get('values'), dict) or not isinstance(graph.get('nodes'), list):
        return result
    values = graph['values']
    origin = next((node for node in graph['nodes'] if node.get('index') == stage.get('node')), None)
    if origin is None or origin.get('op') != OP or _refs(origin.get('outputs')) != stage['values']:
        result['row_refusal'] = 'LayerNorm origin does not match graph context'
        return result
    for key, name in zip(('out', 'mean', 'inverse'), stage['values']):
        value = values.get(name, {})
        if (value.get('storage'), value.get('storage_offset')) != tuple(stage['buffers'][key]):
            result['row_refusal'] = 'LayerNorm output binding does not match graph context'
            return result
    auxiliary = {stage['buffers'][key][0] for key in ('mean', 'inverse')}
    aliases = {name for name, value in values.items() if value.get('storage') in auxiliary}
    # Tensor-valued graph outputs and persistent state escape even without a
    # later operator. Labels on an alias likewise make the storage observable.
    escaped = set(_refs([graph.get(key, {}) for key in ('outputs', 'state_after', 'inputs', 'parameters', 'buffers')]))
    if aliases.intersection(escaped) or any(values[name].get('label') for name in aliases):
        result['row_refusal'] = 'saved statistic or storage alias is an observable graph value'
        return result
    for node in graph['nodes']:
        if node.get('index') == stage['node']:
            continue
        if aliases.intersection(_refs([node.get('args', []), node.get('kwargs', {})])):
            result['row_refusal'] = 'saved statistic or storage alias has a graph consumer'
            return result
    result['row_safe'] = True
    result.pop('row_refusal', None)
    if result['role'] == 'whole':
        result['unwritten'] = list(result['values'][1:])
    return result


def whole_info(stage):
    notes = {key: stage[key] for key in ('op', 'node', 'rows', 'width', 'epsilon', 'row_safe')}
    if 'row_refusal' in stage:
        notes['row_refusal'] = stage['row_refusal']
    return make_info(dict(notes, role='whole'), stage['buffers'], stage['values'])


def row_shapes(width):
    return [(lanes, width // lanes) for lanes in ROW_GROUPS
            if width % lanes == 0 and 1 <= width // lanes <= 64]


# Default mean order: 'shifted'. 'raw' fails the fixed 1e-4 torch gate on well-conditioned inputs (a constant
# 1e10 row, one high outlier) where torch is exact, so it is offered only with KCERT_LAYERNORM_RAW=1. 'shifted'
# passes every native-matrix row except rows alternating f32(1e10) / f32(1e10+1024), on which torch FP32 is itself
# ~1e4x the tolerance from FP64 (ill-conditioned, the #24 rule; user decision 2026-11-18).
RAW_ALLOWED = os.environ.get('KCERT_LAYERNORM_RAW') == '1'


def row_default(width, mean_order='shifted'):
    if mean_order not in ('raw', 'shifted'):
        raise ValueError('mean_order must be raw or shifted')
    choices = row_shapes(width)
    if not choices:
        return None
    lanes, steps = choices[-1]
    return {'kind': 'layernorm_row', 'lanes': lanes, 'steps': steps, 'warps': 4, 'mean_order': mean_order}


def whole_plan(stage):
    return row_default(stage['width']) if stage.get('row_safe', False) else None


def make_kernel(name, text, buffers, arguments, count, steps, notes):
    return lower.Kernel(family=FAMILY, source=text.encode() if isinstance(text, str) else text,
                        contract=contract(buffers, count),
                        witness=lower.witness([(size, writable) for size, _, writable in buffers], [0]),
                        steps=steps, arguments=[('buffer', *argument) for argument in arguments] + [('integer', count)],
                        notes=dict(notes, kernel=name))


def stats_source(rows, width, epsilon):
    """The construction's serial sum/centered-square/sqrt/divide, unchanged."""
    x, saved = f'memref<{rows * width}xf32>', f'memref<{rows}xf32>'
    consts = [('zero', 0), ('one', 1), ('columns', width), ('positive_zero', '0x00000000'),
              ('width_word', word(float(width))), ('unit', '0x3F800000'), ('epsilon', word(epsilon))]
    body = ['scf.for %row = %zero to %count step %one {', '  %base = arith.muli %row, %columns : index',
            '  scf.for %slot = %zero to %one step %one {',
            '    %sum = scf.for %k = %zero to %columns step %one iter_args(%acc = %positive_zero) -> (f32) {',
            '      %s_index = arith.addi %base, %k : index', f'      %s_value = memref.load %x[%s_index] : {x}',
            '      %s_next = arith.addf %acc, %s_value : f32', '      scf.yield %s_next : f32', '    }',
            '    %mean_word = arith.divf %sum, %width_word : f32',
            '    %squares = scf.for %k = %zero to %columns step %one iter_args(%acc = %positive_zero) -> (f32) {',
            '      %q_index = arith.addi %base, %k : index', f'      %q_value = memref.load %x[%q_index] : {x}',
            '      %q_delta = arith.subf %q_value, %mean_word : f32',
            '      %q_square = arith.mulf %q_delta, %q_delta : f32',
            '      %q_next = arith.addf %acc, %q_square : f32', '      scf.yield %q_next : f32', '    }',
            '    %variance = arith.divf %squares, %width_word : f32',
            '    %shifted = arith.addf %variance, %epsilon : f32', '    %root = math.sqrt %shifted : f32',
            '    %inverse_word = arith.divf %unit, %root : f32',
            '    %slot_index = arith.addi %row, %slot : index',
            f'    memref.store %mean_word, %mean[%slot_index] : {saved}',
            f'    memref.store %inverse_word, %inverse[%slot_index] : {saved}', '  }', '}']
    text, site = module('layernorm_stats', [f'%x: {x}', f'%mean: {saved}', f'%inverse: {saved}'],
                        consts, indent(body, 6))
    return text, site, [(rows * width * 4, True, False), (rows * 4, False, True), (rows * 4, False, True)]


def apply_source(rows, width):
    x, affine, saved = f'memref<{rows * width}xf32>', f'memref<{width}xf32>', f'memref<{rows}xf32>'
    params = [f'%x: {x}', f'%gamma: {affine}', f'%beta: {affine}', f'%mean: {saved}', f'%inverse: {saved}', f'%y: {x}']
    body = ['scf.for %i = %zero to %count step %one {', '  %row = arith.divui %i, %columns : index',
            '  %column = arith.remui %i, %columns : index', f'  %value = memref.load %x[%i] : {x}',
            f'  %mean_word = memref.load %mean[%row] : {saved}',
            '  %delta = arith.subf %value, %mean_word : f32',
            f'  %inverse_word = memref.load %inverse[%row] : {saved}',
            '  %normalized = arith.mulf %delta, %inverse_word : f32',
            f'  %weight = memref.load %gamma[%column] : {affine}',
            '  %scaled = arith.mulf %normalized, %weight : f32', f'  %bias = memref.load %beta[%column] : {affine}',
            '  %result = arith.addf %scaled, %bias : f32', f'  memref.store %result, %y[%i] : {x}', '}']
    text, site = module('layernorm_apply', params, [('zero', 0), ('one', 1), ('columns', width)], indent(body, 6))
    buffers = [(rows * width * 4, True, False), (width * 4, True, False), (width * 4, True, False),
               (rows * 4, True, False), (rows * 4, True, False), (rows * width * 4, False, True)]
    return text, site, buffers


def row_kernels(stage, plan, out):
    if stage['role'] != 'whole' or not stage.get('row_safe', False):
        raise lower.Unsupported(OP, stage.get('row_refusal', 'row plan needs a whole node with unobserved saved statistics'))
    lanes, steps, warps = plan.get('lanes'), plan.get('steps'), plan.get('warps')
    mean_order = plan.get('mean_order', 'raw')
    if mean_order not in ('raw', 'shifted'):
        raise lower.Unsupported(OP, f'unsupported mean order {mean_order}')
    if (lanes, steps) not in row_shapes(stage['width']) or type(warps) is not int or not 1 <= warps <= 32:
        raise lower.Unsupported(OP, 'unsupported row shape or warp count; at most 64 words per lane')
    import warp_row_layernorm_cases as cases
    rows, width, buffers = stage['rows'], stage['width'], stage['buffers']
    text = cases.source(rows, width, lanes, steps, epsilon=stage['epsilon'], mean_order=mean_order)
    shape = [(4 * rows * width, True, False), (4 * width, True, False), (4 * width, True, False),
             (4 * rows * width, False, True)]
    steps_ = [('loop.warp_row_layernorm', [], [lanes, warps], [])]
    return [make_kernel('row', text, shape, [buffers['x'], buffers['gamma'], buffers['beta'], out], rows,
                        steps_, {'rows': rows, 'width': width, 'epsilon': stage['epsilon'], 'lanes': lanes,
                                 'steps': steps, 'warps': warps, 'mean_order': mean_order})], {}


def pack_kernel(stage, workspace):
    view = stage['pack']
    x = stage['buffers']['x']
    shape = view['shape']
    values = {'__src': {'storage': x[0], 'storage_offset': x[1], 'shape': shape, 'stride': view['stride'],
                        'dtype': 'torch.float32'},
              '__dst': {'storage': workspace, 'storage_offset': 0, 'shape': shape,
                        'stride': [math.prod(shape[d + 1:]) for d in range(len(shape))], 'dtype': 'torch.float32'}}
    kernel = lower.pointwise({'op': 'aten.clone.default', 'args': [{'tensor': '__src'}], 'kwargs': {},
                              'outputs': {'tensor': '__dst'}}, values)
    kernel.family = 'layernorm_pack'
    return kernel


def kernels(stage, plan, tail, out):
    if tail:
        raise lower.Unsupported(OP, 'fused LayerNorm tails are not supported')
    if stage.get('pack'):
        ws = f"ws:layernorm-pack:{stage['rows'] * stage['width']}"
        packed = dict(stage, buffers=dict(stage['buffers'], x=(ws, 0)))
        packed.pop('pack')
        result, workspaces = kernels(packed, plan, tail, out)
        return [pack_kernel(stage, ws)] + result, {**workspaces, ws: stage['rows'] * stage['width']}
    buffers, rows, width = stage['buffers'], stage['rows'], stage['width']
    notes = {'rows': rows, 'width': width, 'epsilon': stage['epsilon']}
    if plan['kind'] == 'layernorm_stats':
        text, site, shape = stats_source(rows, width, stage['epsilon'])
        steps = []
        if plan.get('unroll'):
            steps += [('loop.unroll_hint', [site, 1, position], [plan['unroll']], []) for position in (2, 0)]
        steps.append(('loop.map_output_folds', [site], [plan['groups'], plan['block']], []))
        return [make_kernel('stats', text, shape, [buffers['x'], buffers['mean'], buffers['inverse']], rows, steps, notes)], {}
    if plan['kind'] == 'layernorm_apply':
        text, site, shape = apply_source(rows, width)
        steps = [('loop.parallelize', [site], [plan['grid'], plan['block']], [])]
        if plan.get('vector'):
            steps.append(('loop.vectorize', [site + 7], [4], []))
        return [make_kernel('apply', text, shape,
                            [buffers['x'], buffers['gamma'], buffers['beta'], buffers['mean'], buffers['inverse'], out],
                            rows * width, steps, notes)], {}
    if plan['kind'] == 'layernorm_row':
        return row_kernels(stage, plan, out)
    if plan['kind'] == 'layernorm_whole':
        if plan['stats'].get('kind') != 'layernorm_stats' or plan['apply'].get('kind') != 'layernorm_apply':
            raise lower.Unsupported(OP, 'whole fallback must contain the serial statistics and apply plans')
        first, ws_first = kernels(stage, plan['stats'], [], out)
        second, ws_second = kernels(stage, plan['apply'], [], out)
        return first + second, {**ws_first, **ws_second}
    raise ValueError(plan['kind'])


def baseline(stage):
    if stage['role'] == 'whole':
        return {'kind': 'layernorm_whole', 'stats': baseline(dict(stage, role='stats')),
                'apply': baseline(dict(stage, role='apply'))}
    if stage['role'] == 'stats':
        return {'kind': 'layernorm_stats', 'groups': min(GRID_LIMIT, max(1, math.ceil(stage['rows'] / 128))),
                'block': 128, 'unroll': 0}
    return {'kind': 'layernorm_apply', 'grid': min(GRID_LIMIT, max(1, math.ceil(stage['rows'] * stage['width'] / 256))),
            'block': 256, 'vector': False}


def numerics(plan):
    if plan['kind'] == 'layernorm_row':
        return 'reordered'
    if plan['kind'] == 'layernorm_whole':
        return 'reordered' if any(numerics(plan[key]) != 'ordered' for key in ('stats', 'apply')) else 'ordered'
    if plan['kind'] in ('layernorm_stats', 'layernorm_apply'):
        return 'ordered'
    raise ValueError(plan['kind'])


def moves(stage, plan, tf32):
    del tf32  # no TF32 or approximate-rsqrt plan in this family
    result = []
    if plan['kind'] == 'layernorm_row':
        if RAW_ALLOWED:
            result.append(dict(plan, mean_order='shifted' if plan.get('mean_order', 'raw') == 'raw' else 'raw'))
        for lanes, count in row_shapes(stage['width']):
            if (lanes, count) != (plan['lanes'], plan['steps']):
                result.append(dict(plan, lanes=lanes, steps=count))
        for warps in (1, 2, 4, 8):
            if warps != plan['warps']:
                result.append(dict(plan, warps=warps))
        result.append(baseline(stage))
    elif plan['kind'] == 'layernorm_whole':
        candidate = whole_plan(stage)
        if candidate is not None:
            result.append(candidate)
        for key, role in (('stats', 'stats'), ('apply', 'apply')):
            result += [dict(plan, **{key: neighbour}) for neighbour in moves(dict(stage, role=role), plan[key], False)]
    elif plan['kind'] == 'layernorm_stats':
        for block in (32, 64, 128, 256):
            if block != plan['block']:
                result.append(dict(plan, block=block, groups=min(GRID_LIMIT, max(1, math.ceil(stage['rows'] / block)))))
        for unroll in (0, 4, 8):
            if unroll != plan.get('unroll', 0):
                result.append(dict(plan, unroll=unroll))
    elif plan['kind'] == 'layernorm_apply':
        total = stage['rows'] * stage['width']
        for block in (128, 256, 512, 1024):
            if block != plan['block']:
                result.append(dict(plan, block=block,
                                   grid=min(GRID_LIMIT, max(1, math.ceil(total / (4 if plan.get('vector') else 1) / block)))))
        result.append(dict(plan, vector=not plan.get('vector', False),
                           grid=min(GRID_LIMIT, max(1, math.ceil(total / (1 if plan.get('vector') else 4) / plan['block'])))))
    else:
        raise ValueError(plan['kind'])
    return result
