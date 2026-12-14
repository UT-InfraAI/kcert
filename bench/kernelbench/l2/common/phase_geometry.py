"""Checked 2D transposed phase pipeline for rectangular user-defined geometries."""
from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
from bench.kernelbench.l2.common import wgmma_phase
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_phase_activations.wgmma import phase_words


def activity(plan, images):
    g = plan.geometry
    return {'pixels': images * g.plane, 'rows': images * g.oc, 'count': images * g.oc * g.out_plane}


def spec(batches=2, spatial=(16, 24), ic=32, oc=128, kernel=(3, 4), padding=(1, 1), output_padding=(0, 0),
         grid=132, channels_last=False):
    if min(batches, ic, oc, *spatial, *kernel) < 1 or any(value < 0 for value in padding):
        raise ValueError('phase axes and channels must be positive, and input padding nonnegative')
    if any(value not in (0, 1) for value in output_padding):
        raise ValueError('output padding must be below the stride of two')
    g = ConvTranspose(batches * oc, oc, ic, tuple(spatial), tuple(kernel), padding=tuple(padding),
                      stride=(2, 2), output_padding=tuple(output_padding))
    phases = wgmma_phase.phase_convs(g)
    prefix = wgmma_phase.prefix(g, grid, allow_tap_reuse=False)
    buffers = [(f'y{j}', phase.outputs) for j, phase in enumerate(phases)] + [('out', g.outputs)]
    views, emitter = G.Views(buffers, ['count']), G.Emitter()
    body = phase_words(g, phases, emitter, views, channels_last=channels_last)
    body.append(views.store('out', '%i', '%conv'))
    tail = flat_stage('place', views, emitter, body, [name for name, _ in buffers], 'count', g.outputs, 128, 0)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('nhwc', g.inputs)]
    allocations += [Allocation(f'w{j}', phase.weights) for j, phase in enumerate(phases)]
    allocations += [Allocation(name, size) for name, size in buffers]
    plan = PipelineSpec(allocations, [(key, 0) for key in ('pixels', 'rows', 'count')], [*prefix, tail])
    plan.phases, plan.geometry, plan.channels_last = phases, g, channels_last
    plan.full = activity(plan, g.batches)
    plan.consistent = lambda values: (values['rows'] % g.oc == 0 and values == activity(plan, values['rows'] // g.oc))
    return plan


def activities(plan):
    return [plan.full, activity(plan, 1), activity(plan, 0)]
