"""Padded NDHWC layout for the stride-one #61 transposed convolution."""
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.common.pipeline import Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G


def padding(g, direct, block, vector):
    source = G.Views([('ndhwc', g.inputs), ('padded', direct.inputs)], ['count'])
    e = G.Emitter()
    k = e.index
    d, h, w = g.spatial
    pd, ph, pw = g.equivalent_padding
    _, dh, dw = direct.spatial
    dw //= g.ic
    body = [
        f'%pixel = arith.divui %i, {k(g.ic)} : index',
        f'%channel = arith.remui %i, {k(g.ic)} : index',
        f'%batch = arith.divui %pixel, {k(direct.plane // g.ic)} : index',
        f'%position = arith.remui %pixel, {k(direct.plane // g.ic)} : index',
        f'%z = arith.divui %position, {k(dh * dw)} : index',
        f'%plane_pos = arith.remui %position, {k(dh * dw)} : index',
        f'%h = arith.divui %plane_pos, {k(dw)} : index',
        f'%w = arith.remui %plane_pos, {k(dw)} : index',
    ]
    for axis, size, border in (('z', d, pd), ('h', h, ph), ('w', w, pw)):
        body.extend([
            f'%{axis}_low = arith.cmpi uge, %{axis}, {k(border)} : index',
            f'%{axis}_high = arith.cmpi ult, %{axis}, {k(size + border)} : index',
            f'%{axis}_inside = arith.andi %{axis}_low, %{axis}_high : i1',
            f'%{axis}_shift = arith.addi %{axis}, {k(-border % size)} : index',
            f'%{axis}_safe = arith.remui %{axis}_shift, {k(size)} : index',
        ])
    body.extend([
        f'%batch_base = arith.muli %batch, {k(g.plane)} : index',
        f'%depth_base = arith.muli %z_safe, {k(h * w)} : index',
        f'%row_base = arith.muli %h_safe, {k(w)} : index',
        '%base = arith.addi %batch_base, %depth_base : index',
        '%row = arith.addi %base, %row_base : index',
        '%src_pixel = arith.addi %row, %w_safe : index',
        f'%start = arith.muli %src_pixel, {k(g.ic)} : index',
        '%addr = arith.addi %start, %channel : index',
        source.load('ndhwc', '%addr', '%value'),
        '%depth_height_inside = arith.andi %z_inside, %h_inside : i1',
        '%inside = arith.andi %depth_height_inside, %w_inside : i1',
        f'%selected = arith.select %inside, %value, {e.f32(0.)} : f32',
        source.store('padded', '%i', '%selected'),
    ])
    return flat_stage('pad_volume', source, e, body, ['ndhwc', 'padded'], 'padded_words',
                      direct.inputs, block, vector)


def stages(g, grid, block, vector, word_fixture):
    """Transpose, pad, reverse and pack the weights, and contract the volume."""
    original = g.equivalent_conv()
    depth, height, width = (size + 2 * pad for size, pad in zip(g.spatial, original.padding))
    kd, kh, kw = g.kernel
    if original.dilation[-1] != 1:
        raise ValueError('flattened volume requires unit width dilation')
    direct = C.Conv(g.rows, g.oc, 1, (depth, height, width * g.ic),
                    (kd, kh, kw * g.ic), stride=(1, 1, g.ic), dilation=original.dilation)
    if direct.out != g.out:
        raise AssertionError('flattening changed the output volume')
    pixels = g.batches * g.plane
    transpose = []
    if not word_fixture:
        if original.plane % 128 == 0 and g.ic % 32 == 0:
            transpose.append((nhwc.TRANSPOSE_PASS, [], [128, nhwc.transpose_grid(original)], []))
        else:
            columns = tiles(g.ic, 32)
            transpose.append(('loop.map_output_folds_tiled', [7], [min(pixels, 65535 // columns), 32, columns],
                              ['static_launch']))
    pack = [] if word_fixture else [('loop.parallelize', [nhwc.weight_site(True)],
                                     [tiles(g.weights, block), block], [])]
    result = [
        Stage('transpose', nhwc.transpose_source(original), nhwc.transpose_contract(original),
              ['x', 'ndhwc', ('scalar', 'pixels')], transpose),
        padding(g, direct, block, 0 if word_fixture else vector),
        Stage('pack_weights', nhwc.weight_source(original, flipped=True), nhwc.copy_contract(g.weights),
              ['w', 'krsc'], pack),
    ]
    bind = ['padded', 'krsc', 'y', ('scalar', 'rows')]
    if word_fixture:
        result.append(Stage('volume', C.source(direct), C.contract(direct), bind))
    else:
        result.append(Stage('volume', C.source(direct), C.premised_contract(direct), bind,
                            [('contraction.tf32_row_packed', [], [grid], [])], marker=b'%ktr_g0', policy=C.POLICY,
                            producers=[{'stage': 1}, {'stage': 2}, None, None]))
    allocations = [('ndhwc', g.inputs), ('padded', direct.inputs), ('krsc', g.weights), ('y', g.outputs)]
    return result, allocations, direct


def activity(g, direct, rows):
    batches = tiles(rows, g.oc)
    return dict(pixels=batches * g.plane, padded_words=batches * direct.plane)


def oracle(torch, g, x, weight):
    """Use independent tensor padding and axis permutations for every layout word."""
    pd, ph, pw = g.equivalent_padding
    padded = torch.nn.functional.pad(x, (pw, pw, ph, ph, pd, pd))
    krsc = weight.reshape(g.ic, g.oc, *g.kernel).permute(1, 2, 3, 4, 0).flip((1, 2, 3))
    return dict(ndhwc=x.permute(0, 2, 3, 4, 1).contiguous(),
                padded=padded.permute(0, 2, 3, 4, 1).contiguous(), krsc=krsc.contiguous())
