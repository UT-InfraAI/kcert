"""Guarded Conv3d and its ordered LeakyReLU, sum, clamp, and GELU tail."""
from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage
from bench.kernelbench.l1.conv.conv_standard import workload as direct

SLOPE = .2
INPUTS = ('x', 'w', 'bias', 'sum_tensor')


def spec(batch=128, spatial=(16, 64, 64), ic=8, oc=64, *, grid=216, block=256, vector=4,
         word_fixture=False):
    g = Conv(batch*oc, oc, ic, spatial, (3, 3, 3))
    buffers = [('y', g.outputs), ('bias', oc), ('sum_tensor', oc), ('out', g.outputs)]
    emitter, views, body = G.Emitter(), G.Views(buffers, ['count']), []
    chain = [('load', 'y'), ('add_channel', 'bias', oc, g.out_plane), ('leaky', SLOPE),
             ('add_channel', 'sum_tensor', oc, g.out_plane), ('hardtanh', -1., 1.), ('gelu',)]
    word = G.emit_chain(emitter, views, chain, '%i', g.out_plane, body)
    body.append(views.store('out', '%i', word))
    tail = flat_stage('activation', views, emitter, body, [name for name, _ in buffers], 'count',
                      g.outputs, block, vector)
    conv = (Stage('conv', direct.source(g), direct.contract(g), ['x', 'w', 'y', ('scalar', 'rows')])
            if word_fixture else tf32_stage(g, grid=grid))
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    allocations.extend(Allocation(name, count) for name, count in buffers)
    s = PipelineSpec(allocations, [('rows', 0), ('count', 0)], [conv, tail])
    s.geometry, s.rows_capacity = g, g.rows
    s.full = dict(rows=g.rows, count=g.outputs)
    s.consistent = lambda values: values['count'] <= values['rows'] * g.out_plane
    return s


def activities(s):
    rows = min(s.geometry.oc + 1, s.rows_capacity)
    return [dict(s.full), dict(rows=rows, count=rows * s.geometry.out_plane - 1), dict(rows=0, count=0)]


def active_words(s, name, values):
    return values['rows'] * s.geometry.out_plane if name == 'y' else values['count']
