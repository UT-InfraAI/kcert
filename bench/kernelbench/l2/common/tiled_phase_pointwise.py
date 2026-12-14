"""Immutable pointwise source over four cropped NHWC convolution phases."""

from bench.kernelbench.l2.common import wgmma_phase as P
from bench.kernelbench.l2.gemm import stages as G


def source(g, phases, buffers, pointwise, *, wrap_fringe=False):
    e = G.Emitter()
    views = G.Views(buffers, ['rows'])
    zero, one, two, width, plane, channels = map(e.index, (0, 1, 2, g.out[1], g.out_plane, g.oc))
    seed = e.f32(0.0)
    gather = [f'%h = arith.divui %pixel, {width} : index',
              f'%w = arith.remui %pixel, {width} : index',
              f'%hr = arith.remui %h, {two} : index',
              f'%wr = arith.remui %w, {two} : index',
              f'%hq = arith.divui %h, {two} : index',
              f'%wq = arith.divui %w, {two} : index']
    for j, _ in enumerate(phases):
        length, phase_width, offset = (e.index(n) for n in P.phase_index(g, j))
        gather += [f'%base{j} = arith.muli %batch, {length} : index',
                   f'%hoff{j} = arith.muli %hq, {phase_width} : index',
                   f'%local{j} = arith.addi %hoff{j}, %wq : index']
        if wrap_fringe:
            # The scalar reference reads all alternatives. An unused cropped
            # parity at the odd fringe wraps within its own phase image.
            gather += [f'%cropped{j} = arith.addi %local{j}, {offset} : index',
                       f'%wrapped{j} = arith.remui %cropped{j}, {length} : index',
                       f'%shift{j} = arith.addi %base{j}, %wrapped{j} : index']
        else:
            gather += [f'%pixel{j} = arith.addi %base{j}, %local{j} : index',
                       f'%shift{j} = arith.addi %pixel{j}, {offset} : index']
        gather += [f'%scaled{j} = arith.muli %shift{j}, {channels} : index',
                   f'%address{j} = arith.addi %scaled{j}, %channel : index',
                   views.load(f'y{j}', f'%address{j}', f'%word{j}')]
    gather += [f'%even_h = arith.cmpi eq, %hr, {zero} : index',
               f'%even_w = arith.cmpi eq, %wr, {zero} : index',
               '%even = arith.select %even_w, %word0, %word1 : f32',
               '%odd = arith.select %even_w, %word2, %word3 : f32',
               '%word = arith.select %even_h, %even, %odd : f32']
    tail = [views.load('b0', '%channel', '%bias'), '%biased = arith.addf %value, %bias : f32']
    value = pointwise(e, views, tail)
    tail += ['%index = arith.addi %output_row, %pixel : index', views.store('out', '%index', value)]
    body = [f'scf.for %row = {zero} to %rows step {one} {{',
            f'  %batch = arith.divui %row, {channels} : index',
            f'  %channel = arith.remui %row, {channels} : index',
            f'  %output_row = arith.muli %row, {plane} : index',
            f'  scf.for %pixel = {zero} to {plane} step {one} {{',
            f'    %value = scf.for %term = {zero} to {one} step {one} iter_args(%carry = {seed}) -> (f32) {{',
            *('      ' + line for line in gather), '      scf.yield %word : f32', '    }',
            *('    ' + line for line in tail), '  }', '}']
    return G.function('tiled_phase_activation', views, e.root(), G.indent(body, 6))


def phase_oracles(torch, problem, resident, x):
    """Check NHWC producer words with the existing independent NCHW oracle."""
    s, g = problem.spec, problem.spec.geometry
    resident()
    torch.cuda.synchronize()
    dense = dict(resident.data)
    for j, phase in enumerate(s.phases):
        name = f'y{j}'
        dense[name] = resident.data[name].view(g.batches, phase.out_plane, g.oc).transpose(1, 2).contiguous()
    oracles, placed = P.prefix_oracles(torch, problem, dense, x)
    for j, phase in enumerate(s.phases):
        name = f'y{j}'
        dense, count, check = oracles[name]
        physical = dense.reshape(g.batches, g.oc, phase.out_plane).transpose(1, 2)
        oracles[name] = (physical.contiguous().reshape(-1), count, check)
    return oracles, placed
