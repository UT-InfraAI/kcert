"""Direct NDHWC packed volumes and the hardware-exp/div Mish/tanh tail for #47."""
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.l2_25_87.workload import emit_rational_mish
from bench.kernelbench.l2.l2_3d_activations import workload as W
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G


def finish(g, block, vector):
    buffers = [('y', g.outputs), ('conv_bias', g.oc), ('out', g.outputs)]
    views = G.Views(buffers, ['count'])
    e, body = G.Emitter(), []
    biased = G.emit_chain(e, views, [('load', 'y'), ('add_channel', 'conv_bias', g.oc, g.out_plane)],
                          '%i', g.out_plane, body)
    result = G.emit_tanh(e, emit_rational_mish(e, biased, body), body)
    body.append(views.store('out', '%i', result))
    exp_profile = ' {kcert.arithmetic = "fp32-exp-hw/v1"}'
    div_profile = ' {kcert.arithmetic = "fp32-div-hw/v1"}'
    body = [line.replace(' : f32', div_profile + ' : f32') if 'arith.divf ' in line
            else line.replace(G.EXP, exp_profile) for line in body]
    return flat_stage('out', views, e, body, ['y', 'conv_bias', 'out'], 'count', g.outputs, block, vector)


def spec(problem=47, batch=None, spatial=None, ic=None, oc=None, *, grid=324, block=192, vector=4,
         word_fixture=False):
    if problem != 47:
        raise ValueError('the direct packed volume tail is for #47')
    g = W.geometry(problem, batch, spatial, ic, oc)
    depth, height, width = g.spatial
    kd, kh, kw = g.kernel
    direct = C.Conv(g.rows, g.oc, 1, (depth, height, width * g.ic),
                    (kd, kh, kw * g.ic), stride=(1, 1, g.ic))
    if direct.out != g.out:
        raise AssertionError('flattening changed the output volume')
    pixels = g.batches * g.plane
    transpose, pack = [], []
    if not word_fixture:
        if g.plane % 128 == 0 and g.ic % 32 == 0:
            transpose.append((nhwc.TRANSPOSE_PASS, [], [128, nhwc.transpose_grid(g)], []))
        else:
            columns = tiles(g.ic, 32)
            transpose.append(('loop.map_output_folds_tiled', [7], [min(pixels, 65535 // columns), 32, columns],
                              ['static_launch']))
        pack.append(('loop.parallelize', [nhwc.weight_site(False)], [tiles(g.weights, block), block], []))
    stages = [
        Stage('transpose', nhwc.transpose_source(g), nhwc.transpose_contract(g),
              ['x', 'ndhwc', ('scalar', 'pixels')], transpose),
        Stage('pack_weights', nhwc.weight_source(g), nhwc.copy_contract(g.weights),
              ['w', 'krsc'], pack),
    ]
    args = ['ndhwc', 'krsc', 'y', ('scalar', 'rows')]
    if word_fixture:
        stages.append(Stage('volume', C.source(direct), C.contract(direct), args))
    else:
        stages.append(Stage('volume', C.source(direct), C.premised_contract(direct), args,
                            [('contraction.tf32_row_packed', [], [grid], [])], marker=b'%ktr_g0',
                            policy=C.POLICY, producers=[{'stage': 0}, {'stage': 1}, None, None]))
    stages.append(finish(g, block, 0 if word_fixture else vector))
    alloc = [Allocation(name, n) for name, n in [('x', g.inputs), ('w', g.weights), ('conv_bias', g.oc),
             ('y', g.outputs), ('out', g.outputs), ('ndhwc', g.inputs), ('krsc', g.weights)]]
    s = PipelineSpec(alloc, [('rows', 0), ('count', 0), ('pixels', 0)], stages)
    s.geometry, s.direct, s.problem, s.rows_capacity = g, direct, problem, g.rows
    s.full = active(s, dict(rows=g.rows, count=g.outputs))
    s.consistent = lambda v: v['count'] <= v['rows'] * g.out_plane and v == active(s, v)
    return s


def active(s, values):
    g = s.geometry
    return dict(values, pixels=tiles(values['rows'], g.oc) * g.plane)


def activities(s):
    return [active(s, values) for values in W.activities(s)]


def active_words(s, name, values):
    if name == 'ndhwc':
        return values['pixels'] * s.geometry.ic
    if name == 'krsc':
        return s.geometry.weights
    return W.active_words(s, name, values)
