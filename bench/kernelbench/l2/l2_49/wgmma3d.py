"""L2 #49's volumetric WGMMA phases and a channel-softmax/sigmoid that reads one selected phase word per channel."""
from bench.kernelbench.l2.l2_49 import workload
from bench.kernelbench.l2.common import wgmma_volume as WV
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec
from bench.kernelbench.l2.l2_conv_norm.workload import tiles
from bench.kernelbench.l2.gemm import stages as G
from bench.kernelbench.l2.l2_softmax_tf32.stages import fused_channel


def softmax_stage(g, block, unroll, *, select=True):
    """The fused channel softmax over the eight phase planes. Every channel of one position is in the same phase,
    so the parities and the phase-local addresses are computed once per position and each channel word is one load
    from the phase its parities select (wgmma_volume.select_phase). `select=False` is #1055's reader: per word, the
    flat index decomposed again and all eight planes loaded (wgmma_volume.gather), the same words."""
    if not select:
        return gathered_softmax_stage(g, block, unroll)
    buffers = WV.phase_views(g)
    views = G.Views(buffers, [])
    emitter = G.Emitter()
    flushed = [len(emitter.index_constants)]

    def flush(root):
        for constant in emitter.root()[flushed[0]:]:
            root.raw(constant)
        flushed[0] = len(emitter.index_constants)

    def column(root):
        lines = WV.phase_position(emitter, g)
        flush(root)
        return lines

    def load(root, body, index, prefix, *, channel, nested):
        lines = []
        value = WV.select_phase(emitter, views, g, channel, lines, prefix=prefix, nested=nested)
        flush(root)
        for line in lines:
            body.raw(line)
        return value

    return fused_channel(workload.PROBLEM, g, block, unroll, reader=(buffers, load, column))


def gathered_softmax_stage(g, block, unroll):
    buffers = WV.phase_views(g)
    views = G.Views(buffers, [])
    emitter = G.Emitter()

    def load(root, body, index, prefix):
        lines = []
        existing = len(emitter.index_constants)
        value = WV.gather(emitter, views, g, index, lines, prefix=f'{prefix}phase')
        for constant in emitter.root()[existing:]:
            root.raw(constant)
        for line in lines:
            body.raw(line)
        return value

    return fused_channel(workload.PROBLEM, g, block, unroll, reader=(buffers, load))


def spec(batch=workload.BATCH, spatial=workload.SPATIAL, *, grid=WV.GRID, stats_block=256, softmax_unroll=64,
         select=True):
    g = workload.geometry(batch=batch, spatial=spatial)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', g.oc),
                   *WV.phase_allocations(g), Allocation('out', g.outputs)]
    stages = WV.phase_prefix(g, grid) + [softmax_stage(g, stats_block, softmax_unroll, select=select)]
    s = PipelineSpec(allocations, [('rows', 0), ('pixels', 0), ('batches', 0)], stages)
    s.geometry, s.phases, s.rows_capacity = g, WV.phase_convs(g), g.rows
    s.full = active(g, g.rows)
    s.consistent = lambda v: (v['pixels'] == tiles(v['rows'], g.oc)*g.plane
                              and v['batches']*g.oc <= v['rows'])
    return s


def active(g, rows):
    return dict(rows=rows, pixels=tiles(rows, g.oc)*g.plane, batches=rows//g.oc)


def activities(s):
    g = s.geometry
    return [dict(s.full), active(g, min(g.rows, g.oc + 1)), active(g, 0)]


def active_words(s, name, values):
    g = s.geometry
    if name == 'ndhwc':
        return values['pixels']*g.ic
    if name == 'out':
        return values['batches']*g.oc*g.out_plane
    phase = s.phases[int(name[1:])]
    return phase.weights if name.startswith('w') else values['rows']*phase.out_plane
