"""L2 #91 on h100@v0 by the wgmma phase route (kernelbench_l2_common/wgmma_phase.py), as a shared-framework spec.

The A100 direct pipeline (direct_phase.py) gathers one zero-bordered NHWC view and runs four packed `mma.sync` row
runs into 66x66 phase planes, of which the tail reads phase (rh, rw) at (qh + rh, qw + rw). The phase route keeps the
tail and replaces everything before it:
  0  transpose   exact: the fused rounded NHWC transpose of x;
  1  weight      exact: the four rounded 2x2 phase KRSC views (one gather: every phase of K = 4 has 2x2 taps);
  2-5 phase0..3  budget: contraction.tf32_wgmma [grid] ["conv"], the 2x2 convolution with symmetric padding 1 over the
                 original 64x64 input: 65x65 phase planes, whose output (u + a_h, v + a_w) is transposed output
                 (2u + a_h, 2v + a_w) (offsets (a_h, a_w), as the A100 planes);
  6-9 statistics0..3, 10 sigmoid_coefficients, 11 finish: direct_phase's stages over the 65x65 planes (`plane`), so
                 the stage indices, and direct_phase.pipeline_runner's four concurrent phase streams, are unchanged.
The statistics stages evaluate every position of the 65x65 phase rectangle at the phase's offset, including the
fringe row and column the finish never reads (phase a = 1 has 64 live outputs per axis). On the 65x65 planes the
fringe's word lies one row or column past the plane, so the statistics read the phase word at its position modulo
the plane (a wrap, `wrap_fringe`): the fringe statistics are of some in-plane words and are never read.

`softmax_fold=True` (#1093, off by default; softmax_fold.py) replaces each statistics stage by the channel sum of
exponentials folded into a guard-free conv of the same phase (fold_j into s_j, tf32-wgmma-conv-fold-output-budget/v1)
and an exact reciprocal (reciprocal_j into the same `sums` words): stages 0-1 as above, 2-5 phase0..3, 6-9
fold0..3, 10-13 reciprocal0..3, 14 sigmoid_coefficients, 15 finish. It is the measurement route of softmax_fold.py:
the fold kernel publishes only s_j, so the plain phase conv still writes y_j for the finish.

`fused_softmax=True` keeps the four guard-free native phase producers and replaces the separate statistics and
finish with one consumer. Each thread reads the selected phase at one output position, retains its exponentials
through the original channel-order FP32 sum, then applies the existing sigmoid polynomial.
"""
from __future__ import annotations

from bench.kernelbench.l2.l2_91 import direct_phase as D, softmax_fold as F, workload as W
from bench.kernelbench.l2.common import wgmma_phase as P
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec

GRID = P.GRID


def wrap_fringe(stage, d):
    """Read the phase word at its position modulo the 65x65 plane (direct_phase.statistics reads one past it)."""
    text = stage.source.decode()
    old = '          %phase_position = arith.addi %phase_position0, %phase_shift : index\n'
    if text.count(old) != 1:
        raise AssertionError('the statistics template has changed')
    new = ('          %phase_shifted = arith.addi %phase_position0, %phase_shift : index\n'
           f'          %phase_plane_extent = arith.constant {d.out_plane} : index\n'
           '          %phase_position = arith.remui %phase_shifted, %phase_plane_extent : index\n')
    stage.source = text.replace(old, new).encode()
    # two more statements precede the channel fold in the position loop's body
    stage.steps = [(name, site[:2] + [site[2] + 2] if name == 'loop.unroll_hint' else site, ints, strs)
                   for name, site, ints, strs in stage.steps]
    return stage


def wrap_finish(stage, d):
    """The finish reads phase (rh, rw) at (qh + rh, qw + rw), one past the 65x65 plane only for the fringe it never
    reaches (qh = 64 has rh = 0); admission bounds the read statically, so the index is taken modulo the phase view
    (the same word for every output it reads)."""
    import re
    text = stage.source.decode()
    pattern = re.compile(r'( +)(%phase_offset(\d) = arith\.addi %phase_index, %\w+ : index)\n( +)(%phase_word\3 = memref\.load %y\3\[)%phase_offset\3\]')
    count = len(pattern.findall(text))
    if count != 4:
        raise AssertionError('the finish template has changed')
    text = pattern.sub(lambda m: (f'{m.group(1)}{m.group(2)}\n'
                                  f'{m.group(1)}%phase_extent{m.group(3)} = arith.constant {d.outputs} : index\n'
                                  f'{m.group(1)}%phase_wrapped{m.group(3)} = arith.remui %phase_offset{m.group(3)}, '
                                  f'%phase_extent{m.group(3)} : index\n'
                                  f'{m.group(4)}{m.group(5)}%phase_wrapped{m.group(3)}]'), text)
    stage.source = text.encode()
    return stage


def spec(batch=W.BATCH, spatial=W.SPATIAL, ic=W.IC, oc=W.OC, *, grid=GRID, stats_block=128, finish_block=128,
         stats_unroll=8, word_fixture=False, softmax_fold=False, fused_softmax=False):
    if fused_softmax and (softmax_fold or word_fixture or not P.W.premised_requested()):
        raise ValueError('the fused ordered softmax needs the guard-free original phase producers')
    g = W.geometry(batch, ic, oc, spatial)
    phases = P.phase_convs(g)
    if len({d.out for d in phases}) != 1 or [P.phase_index(g, j)[2] for j in range(4)] != \
            [rh * phases[0].out[-1] + rw for rh, rw in D.PHASES]:
        raise ValueError('the #91 tail reads every phase plane at offset (rh, rw)')
    d = phases[0]
    stages = P.prefix(g, grid, word_fixture=word_fixture)
    if fused_softmax:
        from bench.kernelbench.l2.l2_91 import fused_softmax as fused
        stages += [D.sigmoid_coefficients(g), fused.stage(g, d, finish_block)]
    elif softmax_fold:
        if word_fixture:
            raise ValueError('the softmax fold has no word fixture')
        weight = {j: 1 + k for k, group in enumerate(P.groups(g)) for j in group}
        stages += [F.fold_stage(p, j, grid, 0, weight[j]) for j, p in enumerate(phases)]
        stages += [F.reciprocal_stage(g, d, j, rh * d.out[-1] + rw, stats_block) for j, (rh, rw) in enumerate(D.PHASES)]
    else:
        stages += [wrap_fringe(D.statistics(g, d, j, stats_block, stats_unroll), d) for j in range(4)]
    if not fused_softmax:
        stages += [D.sigmoid_coefficients(g), wrap_finish(D.finish(g, d, finish_block), d)]
    h, w = D.phase_shape(g)
    alloc = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', oc), Allocation('bias', oc),
             Allocation('nhwc', g.inputs)]
    alloc += [Allocation(f'w{j}', p.weights) for j, p in enumerate(phases)]
    alloc += [Allocation(f'y{j}', p.outputs) for j, p in enumerate(phases)]
    if softmax_fold:
        alloc += [Allocation(f's{j}', g.batches * p.out_plane) for j, p in enumerate(phases)]
    alloc.append(Allocation('out', g.outputs))
    if not fused_softmax:
        alloc.append(Allocation('sums', 4 * g.batches * h * w))
    alloc += [Allocation(f'sigmoid_{name}', oc) for name in ('base', 'linear', 'quadratic')]
    scalars = [(n, 0) for n in ('pixels', 'rows', 'count', 'batches') if n != 'count' or not fused_softmax]
    s = PipelineSpec(alloc, scalars, stages)
    s.problem, s.geometry, s.direct, s.phases, s.rows_capacity, s.wgmma = 91, g, d, phases, g.rows, grid
    s.softmax_fold = softmax_fold
    s.fused_softmax = fused_softmax
    s.full = active(s, g.batches)
    s.consistent = lambda values: values == active(s, values['batches'])
    return s


def active(s, batches):
    g = s.geometry
    activity = dict(pixels=batches * g.plane, rows=batches * g.oc, count=batches * g.oc * g.out_plane, batches=batches)
    if getattr(s, 'fused_softmax', False):
        del activity['count']
    return activity


def activities(s):
    return [dict(s.full), active(s, min(1, s.geometry.batches)), active(s, 0)]


def active_words(s, name, values):
    g = s.geometry
    if name == 'nhwc':
        return values['pixels'] * g.ic
    if name in ('w0', 'w1', 'w2', 'w3'):
        return s.phases[int(name[-1])].weights
    if name in ('y0', 'y1', 'y2', 'y3'):
        return values['rows'] * s.direct.out_plane
    if name in ('s0', 's1', 's2', 's3'):
        return values['batches'] * s.direct.out_plane
    if name == 'out':
        return values['rows'] * g.out_plane
    if name.startswith('sigmoid_'):
        return g.oc
    h, w = D.phase_shape(g)
    return values['batches'] * 4 * h * w


def concurrent_buffers_disjoint(spec, caller):
    """direct_phase.concurrent_buffers_disjoint over this spec's buffers (the NHWC input in place of x0)."""
    writes = tuple(name for name in ('sums', *(f'y{j}' for j in range(4)), *(f's{j}' for j in range(4)))
                   if name in spec.index)
    reads = ('nhwc', 'conv_bias', *(f'w{j}' for j in range(4)))
    allocations = {a['identity']: a for a in caller['allocations']}
    ranges = {}
    for name in (*writes, *reads):
        argument = caller['arguments'][spec.index[name]]
        allocation = allocations[argument['allocation']]
        start = allocation['base'] + 4 * argument.get('offset', 0)
        ranges[name] = start, start + spec.size(name)
    return all(not (lo < other_hi and other_lo < hi) for name in writes for lo, hi in [ranges[name]]
               for other, (other_lo, other_hi) in ranges.items() if other != name)


def pipeline_runner(torch, resident):
    """direct_phase.pipeline_runner's order: stages 0 and 1, then each phase conv (2 + j) and its statistics (6 + j)
    on its own stream, then the coefficients (10) and the finish (11). With the softmax fold, each phase stream runs
    its conv (2 + j), its fold (6 + j) and its reciprocal (10 + j); then the coefficients (14) and the finish (15)."""
    if not concurrent_buffers_disjoint(resident.spec, resident.caller(resident.values)):
        raise ValueError('the concurrent phase buffers overlap')
    streams = [torch.cuda.Stream() for _ in D.PHASES]
    folded = getattr(resident.spec, 'softmax_fold', False)
    if getattr(resident.spec, 'fused_softmax', False):
        per_phase, tail = (2,), (6, 7)
    else:
        per_phase = (2, 6, 10) if folded else (2, 6)
        tail = (14, 15) if folded else (10, 11)

    def run():
        parent = torch.cuda.current_stream()
        resident.launch_stage(0)
        resident.launch_stage(1)
        for j, stream in enumerate(streams):
            stream.wait_stream(parent)
            with torch.cuda.stream(stream):
                for first in per_phase:
                    resident.launch_stage(first + j)
        for stream in streams:
            parent.wait_stream(stream)
        for index in tail:
            resident.launch_stage(index)

    return run
