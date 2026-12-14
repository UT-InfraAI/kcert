"""Registered direct TF32 3D convolution and ordered activation tails for #7 and #47."""
from bench.kernelbench.l1.conv.conv_standard import workload as standard
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage


SHAPES = {7: (64, 8, 32), 47: (16, 32, 64)}
SPATIAL = (32, 64, 64)
KERNEL = (3, 3, 3)
SLOPE = 0.01
GRIDS = {7: 324, 47: 216}
INPUTS = {7: ('x', 'w', 'conv_bias', 'learned_bias'), 47: ('x', 'w', 'conv_bias')}


def geometry(problem, batch=None, spatial=None, ic=None, oc=None):
    b, i, o = SHAPES[problem]
    batch = b if batch is None else batch
    ic = i if ic is None else ic
    oc = o if oc is None else oc
    return standard.Conv(batch * oc, oc, ic, SPATIAL if spatial is None else tuple(spatial), KERNEL)


def epilogue(problem, g, block, vector):
    parameters = INPUTS[problem][2:]
    buffers = [('y', g.outputs), *((name, g.oc) for name in parameters), ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    emitter, body = G.Emitter(), []
    chain = [('load', 'y'), ('add_channel', 'conv_bias', g.oc, g.out_plane)]
    if problem == 7:
        chain += [('relu',), ('leaky', SLOPE), ('gelu',), ('sigmoid',),
                  ('add_channel', 'learned_bias', g.oc, g.out_plane)]
    else:
        chain += [('mish',), ('tanh',)]
    result = G.emit_chain(emitter, views, chain, '%i', g.out_plane, body)
    body.append(views.store('out', '%i', result))
    return flat_stage('out', views, emitter, body, [name for name, _ in buffers], 'count', g.outputs,
                      block, vector)


def spec(problem, batch=None, spatial=None, ic=None, oc=None, *, grid=None, block=256, vector=4,
         word_fixture=False):
    g = geometry(problem, batch, spatial, ic, oc)
    if word_fixture:
        conv = Stage('conv', standard.source(g), standard.contract(g), ['x', 'w', 'y', ('scalar', 'rows')])
    else:
        conv = tf32_stage(g, grid=GRIDS[problem] if grid is None else grid)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    allocations.extend(Allocation(name, g.oc) for name in INPUTS[problem][2:])
    allocations.extend([Allocation('y', g.outputs), Allocation('out', g.outputs)])
    s = PipelineSpec(allocations, [('rows', 0), ('count', 0)], [conv, epilogue(problem, g, block, vector)])
    s.problem, s.geometry, s.rows_capacity = problem, g, g.rows
    s.full = dict(rows=g.rows, count=g.outputs)
    s.consistent = lambda values: values['count'] <= values['rows'] * g.out_plane
    return s


def activities(s):
    g = s.geometry
    rows = min(g.oc + 1, g.rows)
    return [dict(s.full), dict(rows=rows, count=rows * g.out_plane - 1), dict(rows=0, count=0)]


def active_words(s, name, values):
    return values['rows'] * s.geometry.out_plane if name == 'y' else values['count']
