"""One selected #91 phase, one exponential per channel and an ordered softmax.

Each mapped owner is one (image, logical pixel) of the original NCHW
output. For channel c its only write is (image*OC+c)*plane+pixel, the
strided output ownership already checked by loop.map_output_folds_tiled.
The selected convolution phase and crop match the separated finish. The
final reciprocal and sigmoid coefficients keep the declared operations.
"""

from bench.kernelbench.l2.l2_91.direct_phase import PHASES
from bench.kernelbench.l2.common.pipeline import Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import tiles
from bench.kernelbench.l2.gemm import stages as G


def stage(g, phase, block):
    e = G.Emitter()
    k, f = e.index, e.f32
    coef = ('sigmoid_base', 'sigmoid_linear', 'sigmoid_quadratic')
    buffers = [(f'y{j}', phase.outputs) for j in range(4)]
    buffers += [('conv_bias', g.oc), *[(name, g.oc) for name in coef], ('out', g.outputs)]
    views = G.Views(buffers, ['batches'])
    cspan, span = k(g.oc * phase.out_plane), k(g.oc * g.out_plane)
    row = [f'%output_batch = arith.muli %batch, {span} : index',
           f'%physical_batch = arith.muli %batch, {cspan} : index']
    body = [f'%h = arith.divui %position, {k(g.out[1])} : index',
            f'%w = arith.remui %position, {k(g.out[1])} : index',
            f'%hq = arith.divui %h, {k(2)} : index',
            f'%wq = arith.divui %w, {k(2)} : index',
            f'%hr = arith.remui %h, {k(2)} : index',
            f'%wr = arith.remui %w, {k(2)} : index',
            '%even_h = arith.cmpi eq, %hr, %zero : index',
            '%even_w = arith.cmpi eq, %wr, %zero : index',
            f'%base_h = arith.muli %hq, {k(phase.out[1])} : index',
            '%base = arith.addi %base_h, %wq : index']
    tuple_type = ', '.join(['f32'] * g.oc)

    def arm(j):
        rh, rw = PHASES[j]
        crop = rh * phase.out[1] + rw
        lines = [f'%cropped{j} = arith.addi %base, {k(crop)} : index',
                 f'%at{j} = arith.remui %cropped{j}, {k(phase.out_plane)} : index',
                 f'%image{j} = arith.addi %physical_batch, %at{j} : index']
        for channel in range(g.oc):
            tag = f'{j}_{channel}'
            lines += [f'%p{tag} = arith.addi %image{j}, {k(channel * phase.out_plane)} : index',
                      views.load(f'y{j}', f'%p{tag}', f'%z{tag}')]
        return lines + [f'scf.yield {", ".join(f"%z{j}_{c}" for c in range(g.oc))} : {tuple_type}']

    # The one-trip read-only fold uses the existing checked bounded gather
    # form. The only live tuple is the selected phase at this logical pixel.
    seed = f(0.)
    carriers = ', '.join(f'%seed{i} = {seed}' for i in range(g.oc))
    body.append(f'%xs:{g.oc} = scf.for %once = %zero to %one step %one iter_args({carriers}) -> ({tuple_type}) {{')
    body.append(f'%within:{g.oc} = scf.if %even_h -> ({tuple_type}) {{')
    for h in range(2):
        if h:
            body.append('} else {')
        body.append(f'  %row{h}:{g.oc} = scf.if %even_w -> ({tuple_type}) {{')
        body += ['    ' + line for line in arm(2*h)]
        body.append('  } else {')
        body += ['    ' + line for line in arm(2*h+1)]
        body.extend(['  }', f'  scf.yield {", ".join(f"%row{h}#{c}" for c in range(g.oc))} : {tuple_type}'])
    body.append('}')
    body.append(f'scf.yield {", ".join(f"%within#{c}" for c in range(g.oc))} : {tuple_type}')
    body.append('}')

    # Retain each declared hardware exponential in a register. Carry the
    # original +0-seeded FP32 sum through channels in increasing order.
    old = seed
    for channel in range(g.oc):
        body += [views.load('conv_bias', k(channel), f'%bias{channel}'),
                 f'%biased{channel} = arith.addf %xs#{channel}, %bias{channel} : f32',
                 f'%shifted{channel} = arith.subf %biased{channel}, {f(1.)} : f32',
                 f'%exp{channel} = math.exp %shifted{channel} {{kcert.arithmetic = "fp32-exp-hw/v1"}} : f32',
                 f'%sum{channel} = arith.addf {old}, %exp{channel} : f32']
        old = f'%sum{channel}'
    body += [f'%inv = arith.divf {f(1.)}, {old} {{kcert.arithmetic = "fp32-div-hw/v1"}} : f32',
             '%output_pixel = arith.addi %output_batch, %position : index']
    for channel in range(g.oc):
        body += [f'%p{channel} = arith.mulf %exp{channel}, %inv : f32']
        for name in coef:
            body += [views.load(name, k(channel), f'%{name}{channel}')]
        body += [f'%slope{channel} = math.fma %sigmoid_quadratic{channel}, %p{channel}, %sigmoid_linear{channel} : f32',
                 f'%out{channel} = math.fma %slope{channel}, %p{channel}, %sigmoid_base{channel} : f32',
                 f'%dst{channel} = arith.addi %output_pixel, {k(channel * g.out_plane)} : index',
                 views.store('out', f'%dst{channel}', f'%out{channel}')]
    area = k(g.out_plane)
    loop = ('      scf.for %batch = %zero to %batches step %one {\n' + G.indent(row, 8) +
            f'        scf.for %position = %zero to {area} step %one {{\n' +
            G.indent(body, 10) + '        }\n      }\n')
    root = e.root()
    return Stage('fused_softmax', G.function('fused_softmax', views, root, loop),
                 buffer_contract([(size, name == 'out') for name, size in buffers], g.batches),
                 [*(name for name, _ in buffers), ('scalar', 'batches')],
                 [('loop.map_output_folds_tiled', [len(root)], [g.batches, block, tiles(g.out_plane, block)],
                   ['static_launch'])])
