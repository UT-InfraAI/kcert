"""Checked TF32 phase convolution and activation tails for KernelBench L2 #2, #5 and #16."""
from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_tconv.stages import conv_stage
from bench.kernelbench.l1.conv.conv_transpose_common import workload as transposed


STRIDE = (2, 2)
PADDING = OUTPUT_PADDING = (1, 1)
CHANNELS = 64
SHAPES = {2: (128, (128, 128), (3, 3)), 5: (32, (256, 256), (4, 4)), 16: (128, (128, 128), (3, 3))}
INPUTS = {2: ('x', 'w', 'b0', 'bias'), 5: ('x', 'w', 'b0', 'subtract'), 16: ('x', 'w', 'b0')}
ADD, SCALE = 0.5, 2.0
LIMITS = (-1.0, 1.0)
GRIDS = {2: 323, 5: 323, 16: 323}
CLAMP2, SCALING2 = (0.0, 1.0), 2.0


def clamp2_tail(e, value, bias0, bias1, body):
    """#2 after the convolution word: + b0[c], + bias[c], torch.clamp(0, 1), * 2, torch.clamp(0, 1), / 2.

    torch.clamp's selections are `cmpf ogt low, v -> low`, then `cmpf ogt v, high -> high` (as in
    kernelbench_l2_tconv/stages.py and its ChainPolicy word functions `l2t_low` and `l2t_high`)."""
    low, high, two = (e.f32(v) for v in (*CLAMP2, SCALING2))
    body.extend([
        f'%o2 = arith.addf {value}, {bias0} : f32',
        f'%v2_1 = arith.addf %o2, {bias1} : f32',
        f'%v2_2_low = arith.cmpf ogt, {low}, %v2_1 : f32',
        f'%v2_2 = arith.select %v2_2_low, {low}, %v2_1 : f32',
        f'%v2_3_high = arith.cmpf ogt, %v2_2, {high} : f32',
        f'%v2_3 = arith.select %v2_3_high, {high}, %v2_2 : f32',
        f'%v2_4 = arith.mulf %v2_3, {two} : f32',
        f'%v2_5_low = arith.cmpf ogt, {low}, %v2_4 : f32',
        f'%v2_5 = arith.select %v2_5_low, {low}, %v2_4 : f32',
        f'%v2_6_high = arith.cmpf ogt, %v2_5, {high} : f32',
        f'%v2_6 = arith.select %v2_6_high, {high}, %v2_5 : f32',
        f'%v2_7 = arith.divf %v2_6, {two} : f32',
    ])
    return '%v2_7'



def epilogue(problem, g, block, vector, *, hardware_tanh=False):
    names = INPUTS[problem][2:]
    buffers = [('y', g.outputs), *((name, g.oc) for name in names), ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    emitter, body = G.Emitter(), []
    if problem == 5:
        body.extend([
            f'%row = arith.divui %i, {emitter.index(g.out_plane)} : index',
            f'%channel = arith.remui %row, {emitter.index(g.oc)} : index',
            views.load('y', '%i', '%conv'),
            views.load('b0', '%channel', '%bias'),
            views.load('subtract', '%channel', '%offset'),
            '%biased = arith.addf %conv, %bias : f32',
            '%shifted = arith.subf %biased, %offset : f32',
        ])
        result = G.emit_tanh(emitter, '%shifted', body, hardware=hardware_tanh)
    elif problem == 2:
        body.extend([
            f'%row = arith.divui %i, {emitter.index(g.out_plane)} : index',
            f'%channel = arith.remui %row, {emitter.index(g.oc)} : index',
            views.load('y', '%i', '%conv'),
            views.load('b0', '%channel', '%bias0'),
            views.load('bias', '%channel', '%bias1'),
        ])
        result = clamp2_tail(emitter, '%conv', '%bias0', '%bias1', body)
    else:
        chain = [('load', 'y'), ('add_channel', 'b0', g.oc, g.out_plane),
                 ('mish',), ('add', ADD), ('hardtanh', *LIMITS), ('mul', SCALE)]
        result = G.emit_chain(emitter, views, chain, '%i', g.out_plane, body)
    body.append(views.store('out', '%i', result))
    return flat_stage('out', views, emitter, body, [name for name, _ in buffers], 'count', g.outputs, block, vector)


def spec(problem, batch=None, spatial=None, ic=CHANNELS, oc=CHANNELS, *, grid=None, phase_staged=True,
         block=256, vector=4, word_fixture=False):
    default_batch, default_spatial, kernel = SHAPES[problem]
    g = ConvTranspose((default_batch if batch is None else batch) * oc, oc, ic,
                      default_spatial if spatial is None else tuple(spatial), kernel, STRIDE, PADDING,
                      OUTPUT_PADDING, None, 1)
    if word_fixture:
        conv = Stage('conv', transposed.source(g, rounded=True), transposed.contract(g),
                     ['x', 'w', 'y', ('scalar', 'rows')], [])
    else:
        conv = conv_stage(g, GRIDS[problem] if grid is None else grid, phase_staged=phase_staged)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights)]
    allocations.extend(Allocation(name, oc) for name in INPUTS[problem][2:])
    allocations.extend([Allocation('y', g.outputs), Allocation('out', g.outputs)])
    s = PipelineSpec(allocations, [('rows', 0), ('count', 0)], [conv, epilogue(problem, g, block, vector)])
    s.problem, s.geometry, s.rows_capacity = problem, g, g.rows
    s.full = {'rows': g.rows, 'count': g.outputs}
    s.consistent = lambda values: values['count'] <= values['rows'] * g.out_plane
    return s


def activities(s):
    g = s.geometry
    rows = min(g.rows, g.oc + 1)
    return [dict(s.full), {'rows': rows, 'count': rows * g.out_plane - 1}, {'rows': 0, 'count': 0}]


def active_words(s, name, values):
    return values['rows'] * s.geometry.out_plane if name == 'y' else values['count']
