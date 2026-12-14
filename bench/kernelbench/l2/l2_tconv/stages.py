"""The source pipelines of the seven Level 2 transposed-convolution chains (#496).

Every pipeline starts with the TF32 phase convolution stage (`conv`, budget stage, workload.py) into the
workspace `y` ([B*OC, OUT_PLANE], NC... layout), whose input and weight are the caller's tensors. The later
stages are exact; each op is one nearest-even FP32 operation fixed by the source, in the model's order:

| L2 | later stages |
|---|---|
| 2 | `epilogue`: `o = y + b0[c]`, `+ bias[c]`, clamp(0, 1), `* 2`, clamp(0, 1), `/ 2` |
| 20 | `epilogue`: `o = y + b0[c]`, then `((o + bias[c]) + o) * o + o` |
| 26 | `epilogue`: `v = (y + b0[c]) + add[i]`, `h = (v * clamp(v + 3, 0, 6)) / 6`, `v * h` |
| 100 | `epilogue`: `clamp(y + b0[c], min = -1) / 2` |
| 74 | `pool`: PyTorch's max over the 2x2x2 window of `leaky(leaky(y + b0[c]) * m[c])` (slope 0.2) |
| 78 | `pool`: the max over the 6x6x6 window of `y + b0[c]` (MaxPool3d(2) then MaxPool3d(3): the composed windows are the 6-windows, floor mode, and max is exact); `channels`: the sum over the 64 channels |
| 44 | `partial`: the sums over the 256 output rows of `(y + b0[c]) * 0.5` per column; `mean`: the sum of the 256 partials `/ 65536`, then `/ 1` (the second mean, over a 1x1 plane) |

The clamps are torch.clamp's selections (`cmpf ogt low, v -> low`, then `cmpf ogt v, high -> high`), leaky is
`cmpf ogt v, 0 -> v else v * slope`, and the max fold is PyTorch's NaN-keeping max (kernelbench_l2_common/sources.py).
The elementwise stage's loop count is a caller scalar (loop.parallelize admits only that); the pipeline's caller
check refuses every caller whose count is not `rows * OUT_PLANE` (PipelineSpec.consistent).
"""
from __future__ import annotations
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract  # noqa: E402
from bench.kernelbench.l2.common import sources, reductions  # noqa: E402
from bench.kernelbench.l2.common.sources import f32, Text  # noqa: E402
from bench.kernelbench.l2.l2_tconv import workload  # noqa: E402

EPILOGUE_BLOCK = 256
# The grid of the phase kernel per problem (the fastest of 216, 324 and 432 in the survey).
CONV_GRID = {2: 215, 20: 215, 26: 215, 44: 432, 74: 324, 78: 431, 100: 431}
F32_SLOPE = struct.unpack('<f', struct.pack('<f', 0.2))[0]   # 0.2 rounded to FP32 (leaky_relu's opmath slope)


def conv_stage(g, grid, *, phase_staged=False):
    from bench.kernelbench.l1.conv.conv_transpose_common import workload as transposed
    return Stage('conv', transposed.source(g, rounded=True), transposed.contract(g), ['x', 'w', 'y', ('scalar', 'rows')],
                 [(("contraction.tf32_phase_staged" if phase_staged else workload.PASS), [], [grid], [])], marker=b"%ktq_rows32" if phase_staged else workload.KERNEL_MARK, policy=workload.POLICY,
                 producers=['caller', 'caller', None, None])


# ---------------------------------------------------------------------------------------------------------------
# The elementwise epilogue: out[i] = ops(y[i]) with the per-channel operands of channel (i / OUT_PLANE) mod OC.
# `ops` is an SSA program [(result, kind, operands)] over the names 'y', the row views, the element views, the
# constants and earlier results. Kinds: 'addf', 'mulf', 'divf' (two operands), 'clamp_low' (value, low: torch.clamp's
# min), 'clamp_high' (value, high: torch.clamp's max). The last result is stored.

def elementwise_source(name, *, n, channels, plane, ops, row_views=(), element_views=(), constants=()):
    root = Text(6)
    root.op('zero', 'arith.constant 0 : index')
    root.op('one', 'arith.constant 1 : index')
    root.op('out_plane', f'arith.constant {plane} : index')
    root.op('channels', f'arith.constant {channels} : index')
    operands = {}
    for cname, value in constants:
        operands[cname] = root.op(f'c_{cname}', f'arith.constant {f32(value)} : f32')
    site = len(root.lines)
    body = Text(8)
    body.op('plane', 'arith.divui %i, %out_plane : index')
    body.op('channel', 'arith.remui %plane, %channels : index')
    operands['y'] = body.op('y0', f'memref.load %y[%i] : memref<{n}xf32>')
    for view in row_views:
        operands[view] = body.op(f'{view}_value', f'memref.load %{view}[%channel] : memref<{channels}xf32>')
    for view in element_views:
        operands[view] = body.op(f'{view}_value', f'memref.load %{view}[%i] : memref<{n}xf32>')
    last = None
    for result, kind, args in ops:
        a = [operands[x] for x in args]
        if kind in ('addf', 'mulf', 'divf'):
            last = body.op(result, f'arith.{kind} {a[0]}, {a[1]} : f32')
        elif kind == 'clamp_low':
            below = body.op(f'{result}_below', f'arith.cmpf ogt, {a[1]}, {a[0]} : f32')
            last = body.op(result, f'arith.select {below}, {a[1]}, {a[0]} : f32')
        elif kind == 'clamp_high':
            above = body.op(f'{result}_above', f'arith.cmpf ogt, {a[0]}, {a[1]} : f32')
            last = body.op(result, f'arith.select {above}, {a[1]}, {a[0]} : f32')
        else:
            raise ValueError(kind)
        operands[result] = last
    body.raw(f'memref.store {last}, %output[%i] : memref<{n}xf32>')
    args = [f'%y: memref<{n}xf32>'] + [f'%{v}: memref<{channels}xf32>' for v in row_views] + \
        [f'%{v}: memref<{n}xf32>' for v in element_views] + [f'%output: memref<{n}xf32>', '%count: index']
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{root.text()}      scf.for %i = %zero to %count step %one {{
{body.text()}      }}
      gpu.return
    }}
  }}
}}
'''
    views = [(n, False)] + [(channels, False)] * len(row_views) + [(n, False)] * len(element_views) + [(n, True)]
    return text.encode(), views, site


def mirror(torch, ops, y, row_values, element_values, constants, oc):
    """The words the elementwise stage writes from the active `y` words viewed as [rows, OUT_PLANE] (an
    independent device mirror with the same strict FP32 operations and selections). Constants are full tensors,
    so torch divides element by element (a scalar divisor would go through its reciprocal)."""
    channel = torch.arange(y.shape[0], device=y.device) % oc
    values = {'y': y}
    for name, t in row_values.items():
        values[name] = t[channel].reshape(-1, 1).expand_as(y)
    for name, t in element_values.items():
        values[name] = t.reshape(y.shape)
    for name, value in constants:
        values[name] = torch.full_like(y, value)
    last = None
    for result, kind, args in ops:
        a = [values[x] for x in args]
        if kind == 'addf':
            last = a[0] + a[1]
        elif kind == 'mulf':
            last = a[0] * a[1]
        elif kind == 'divf':
            last = a[0] / a[1]
        elif kind == 'clamp_low':
            last = torch.where(a[1] > a[0], a[1], a[0])
        elif kind == 'clamp_high':
            last = torch.where(a[0] > a[1], a[1], a[0])
        else:
            raise ValueError(kind)
        values[result] = last
    return last


EPILOGUES = {
    2: dict(row_views=('b0', 'bias'), element_views=(), constants=[('zero', 0.0), ('one', 1.0), ('two', 2.0)],
            ops=[('o', 'addf', ('y', 'b0')), ('v1', 'addf', ('o', 'bias')), ('v2', 'clamp_low', ('v1', 'zero')),
                 ('v3', 'clamp_high', ('v2', 'one')), ('v4', 'mulf', ('v3', 'two')), ('v5', 'clamp_low', ('v4', 'zero')),
                 ('v6', 'clamp_high', ('v5', 'one')), ('v7', 'divf', ('v6', 'two'))]),
    20: dict(row_views=('b0', 'bias'), element_views=(), constants=[],
             ops=[('o', 'addf', ('y', 'b0')), ('v1', 'addf', ('o', 'bias')), ('v2', 'addf', ('v1', 'o')),
                  ('v3', 'mulf', ('v2', 'o')), ('v4', 'addf', ('v3', 'o'))]),
    26: dict(row_views=('b0',), element_views=('add',), constants=[('zero', 0.0), ('three', 3.0), ('six', 6.0)],
             ops=[('o', 'addf', ('y', 'b0')), ('v', 'addf', ('o', 'add')), ('t', 'addf', ('v', 'three')),
                  ('m0', 'clamp_low', ('t', 'zero')), ('m', 'clamp_high', ('m0', 'six')), ('p', 'mulf', ('v', 'm')),
                  ('h', 'divf', ('p', 'six')), ('out', 'mulf', ('v', 'h'))]),
    100: dict(row_views=('b0',), element_views=(), constants=[('low', -1.0), ('two', 2.0)],
              ops=[('o', 'addf', ('y', 'b0')), ('v', 'clamp_low', ('o', 'low')), ('out', 'divf', ('v', 'two'))]),
}


def fused_spec(problem, g, conv_grid):
    """One budget stage: the phase convolution with the problem's epilogue at its output stores
    (contraction.tf32_phase_epilogue, fused.py). There is no `y` workspace."""
    from bench.kernelbench.l2.l2_tconv import fused
    e = EPILOGUES[problem]
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', g.oc)]
    allocations += [Allocation(v, g.oc) for v in e['row_views'] if v != 'b0']
    allocations += [Allocation(v, g.outputs) for v in e['element_views']]
    allocations.append(Allocation('out', g.outputs))
    views = list(e['row_views']) + list(e['element_views'])
    stage = Stage('conv', fused.fused_source(g, e), fused.fused_contract(g, e), ['x', 'w', 'out', ('scalar', 'rows'), *views],
                  [(fused.PASS, [], [conv_grid], [])], marker=fused.MARK, policy=workload.POLICY,
                  producers=['caller', 'caller', None, None] + ['caller'] * len(views))
    s = PipelineSpec(allocations, [('rows', g.rows)], [stage])
    s.consistent = None
    s.geometry, s.problem, s.rows_capacity = g, problem, g.rows
    s.info = {'geometry': g, 'epilogue': e, 'output': 'out', 'words_per_row': g.out_plane, 'fused': True}
    return s


def spec(problem, batches=None, conv_grid=None, block=EPILOGUE_BLOCK, pool_block=256, pool_unroll=8, ic=None, oc=None,
         spatial=None, phase_staged=False, fused=False):
    g = workload.geometry(problem, batches, ic, oc, spatial)
    if fused:
        if phase_staged or problem not in EPILOGUES:
            raise ValueError('the fused epilogue is the non-staged phase kernel of an elementwise chain')
        return fused_spec(problem, g, conv_grid or CONV_GRID[problem])
    conv = conv_stage(g, conv_grid or CONV_GRID[problem], phase_staged=phase_staged)
    oc, plane = g.oc, g.out_plane
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('b0', oc), Allocation('y', g.outputs)]
    scalars = [('rows', g.rows)]
    stages = [conv]
    consistent = None
    info = {'geometry': g}
    if problem in EPILOGUES:
        e = EPILOGUES[problem]
        text, views, site = elementwise_source('epilogue', n=g.outputs, channels=oc, plane=plane, ops=e['ops'],
                                               row_views=e['row_views'], element_views=e['element_views'],
                                               constants=e['constants'])
        for view in e['row_views']:
            if view != 'b0':
                allocations.append(Allocation(view, oc))
        for view in e['element_views']:
            allocations.append(Allocation(view, g.outputs))
        allocations.append(Allocation('out', g.outputs))
        scalars.append(('count', g.outputs))
        grid = min(65535, -(-g.outputs // block))
        steps = [('loop.parallelize', [site], [grid, block], []), ('loop.vectorize', [site + 7], [4], [])]
        stages.append(Stage('epilogue', text, buffer_contract(views, g.outputs),
                            ['y', *e['row_views'], *e['element_views'], 'out', ('scalar', 'count')], steps))
        consistent = lambda v: v['count'] == v['rows'] * plane  # noqa: E731
        info.update(epilogue=e, output='out', words_per_row=plane)
    elif problem == 74:
        allocations.append(Allocation('m', oc))
        text, views, pinfo = sources.window_pool(
            'conv_pool', rows=g.rows, channels=oc, plane=g.out, window=(2, 2, 2), fold='max',
            prologue=[('addf', 'b0'), ('leaky', ('zero', 'slope')), ('mulf', 'm'), ('leaky', ('zero', 'slope'))],
            row_views=('b0', 'm'), constants=[('zero', 0.0), ('slope', F32_SLOPE)])
        allocations.append(Allocation('out', pinfo['outputs']))
        tiles = -(-pinfo['positions'] // pool_block)
        steps = [('loop.unroll_hint', pinfo['fold_site'], [pool_unroll], [])] if pool_unroll else []
        steps.append(('loop.map_output_folds_tiled', pinfo['map_site'], [g.rows, pool_block, tiles], ['static_launch']))
        stages.append(Stage('pool', text, buffer_contract(views, g.rows), ['y', 'b0', 'm', 'out', ('scalar', 'rows')], steps))
        info.update(pool=pinfo, output='out', words_per_row=pinfo['positions'])
    elif problem == 78:
        text, views, pinfo = sources.window_pool(
            'conv_pool', rows=g.rows, channels=oc, plane=g.out, window=(6, 6, 6), fold='max',
            prologue=[('addf', 'b0')], row_views=('b0',))
        P = pinfo['positions']
        allocations.append(Allocation('pooled', pinfo['outputs']))
        tiles = -(-P // pool_block)
        steps = [('loop.unroll_hint', pinfo['fold_site'], [pool_unroll], [])] if pool_unroll else []
        steps.append(('loop.map_output_folds_tiled', pinfo['map_site'], [g.rows, pool_block, tiles], ['static_launch']))
        stages.append(Stage('pool', text, buffer_contract(views, g.rows), ['y', 'b0', 'pooled', ('scalar', 'rows')], steps))
        text, views, ci = reductions.row_fold('channel_sum', rows=g.batches, columns=P, count=oc, pitch=P,
                                              row_stride=oc * P, fold='sum')
        allocations.append(Allocation('out', g.batches * P))
        scalars.append(('images', g.batches))
        stages.append(Stage('channels', text, buffer_contract(views, g.batches), ['pooled', 'out', ('scalar', 'images')],
                            [('loop.map_output_folds_tiled', ci['map_site'], [g.batches, pool_block, -(-P // pool_block)],
                              ['static_launch'])]))
        consistent = lambda v: v['rows'] == v['images'] * oc  # noqa: E731
        info.update(pool=pinfo, output='out', words_per_row=P, per_image=True)
    elif problem == 44:
        H, W = g.out
        text, views, pinfo = sources.window_pool(
            'conv_partial', rows=g.rows, channels=oc, plane=g.out, window=(H, 1), fold='sum',
            prologue=[('addf', 'b0'), ('mulf', 'half')], row_views=('b0',), constants=[('half', 0.5)])
        allocations.append(Allocation('partial', pinfo['outputs']))
        tiles = -(-pinfo['positions'] // pool_block)
        steps = [('loop.unroll_hint', pinfo['fold_site'], [pool_unroll], [])] if pool_unroll else []
        steps.append(('loop.map_output_folds_tiled', pinfo['map_site'], [g.rows, pool_block, tiles], ['static_launch']))
        stages.append(Stage('partial', text, buffer_contract(views, g.rows), ['y', 'b0', 'partial', ('scalar', 'rows')], steps))
        mtext, mviews, minfo = sources.segment_fold('mean', rows=g.rows, columns=1, count=W, pitch=1, row_stride=W,
                                                    divisor=H * W, constants=[('one', 1.0)], epilogue=[('divf', 'one')])
        allocations.append(Allocation('out', g.rows))
        stages.append(Stage('mean', mtext, buffer_contract(mviews, g.rows), ['partial', 'out', ('scalar', 'rows')],
                            [('loop.unroll_hint', minfo['fold_site'], [16], []),
                             ('loop.map_output_folds', minfo['map_site'], [g.rows, 32], [])]))
        info.update(pool=pinfo, output='out', words_per_row=1)
    else:
        raise ValueError(problem)
    s = PipelineSpec(allocations, scalars, stages)
    s.consistent = consistent
    s.geometry, s.info, s.problem, s.rows_capacity = g, info, problem, g.rows
    return s


def activities(problem, s):
    """The checked scalar values: the full caller first, then one batch plus one row (one image for #78), then 0."""
    g = s.geometry
    plane = g.out_plane
    levels = []
    for rows in (g.rows, g.oc if problem == 78 else g.oc + 1, 0):
        values = {'rows': rows}
        if problem in EPILOGUES:
            values['count'] = rows * plane
        if problem == 78:
            values['images'] = rows // g.oc
        levels.append(values)
    return levels
