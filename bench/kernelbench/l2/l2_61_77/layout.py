"""Depth-pack a stride-one 3D gather into admitted 2D NHWC row-run stages."""
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as standard
from bench.kernelbench.l2.common.pipeline import Stage
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage, tiles
from bench.kernelbench.l2.gemm import stages as G


def geometry(g, channels):
    _, h, w = g.spatial
    kd, kh, kw = g.kernel
    images = g.batches * g.out[0]
    shape = standard.Conv(images * g.oc, g.oc, kd * channels, (h, w), (kh, kw),
                          padding=(kh - 1, kw - 1))
    return nhwc.flattened(shape)


def transpose(g):
    n = g.batches * g.plane
    tile = min(nhwc.TRANSPOSE_TILE, g.plane)
    return Stage('transpose', nhwc.transpose_source(g), nhwc.transpose_contract(g),
                 ['x', 'ndhwc', ('scalar', 'pixels')],
                 [(nhwc.TRANSPOSE_PASS, [], [tile, min(65535, tiles(n, tile))], [])])


def input_stage(g, flat, channels, index, vector):
    d, h, w = g.spatial
    kd = g.kernel[0]
    packed_channels = kd * channels
    name = f'packed_x{index}'
    views = G.Views([('ndhwc', g.inputs), (name, flat.inputs)], ['count'])
    e = G.Emitter()
    k = e.index
    body = [
        f'%slot = arith.remui %i, {k(packed_channels)} : index',
        f'%pixel = arith.divui %i, {k(packed_channels)} : index',
        f'%pixel_in_plane = arith.remui %pixel, {k(h * w)} : index',
        f'%image = arith.divui %pixel, {k(h * w)} : index',
        f'%batch = arith.divui %image, {k(g.out[0])} : index',
        f'%od = arith.remui %image, {k(g.out[0])} : index',
        f'%tap = arith.divui %slot, {k(channels)} : index',
        f'%ic = arith.remui %slot, {k(channels)} : index',
        '%depth = arith.addi %od, %tap : index',
        f'%lower = arith.cmpi uge, %depth, {k(kd - 1)} : index',
        f'%upper = arith.cmpi ult, %depth, {k(d + kd - 1)} : index',
        '%present = arith.andi %lower, %upper : i1',
        f'%wrapped_base = arith.addi %depth, {k((-kd + 1) % d)} : index',
        f'%id = arith.remui %wrapped_base, {k(d)} : index',
        f'%base = arith.muli %batch, {k(d)} : index',
        '%input_plane = arith.addi %base, %id : index',
        f'%input_base = arith.muli %input_plane, {k(h * w)} : index',
        '%input_pixel = arith.addi %input_base, %pixel_in_plane : index',
        f'%input_word = arith.muli %input_pixel, {k(g.ic)} : index',
        f'%channel = arith.addi %ic, {k(index * channels)} : index',
        '%address = arith.addi %input_word, %channel : index',
        views.load('ndhwc', '%address', '%word'),
        f'%selected = arith.select %present, %word, {e.f32(0.0)} : f32',
        views.store(name, '%i', '%selected'),
    ]
    return flat_stage(f'pack_x{index}', views, e, body, ['ndhwc', name], 'packed_input_count', flat.inputs, 256, vector)


def weight_stage(g, flat, channels, index):
    kd, kh, kw = g.kernel
    name = f'packed_w{index}'
    views = G.Views([('w', g.weights), (name, flat.weights)], ['count'])
    e = G.Emitter()
    k = e.index
    body = [
        f'%oc = arith.divui %i, {k(flat.terms)} : index',
        f'%term = arith.remui %i, {k(flat.terms)} : index',
        f'%tap_hw = arith.divui %term, {k(kd * channels)} : index',
        f'%packed = arith.remui %term, {k(kd * channels)} : index',
        f'%tap_d = arith.divui %packed, {k(channels)} : index',
        f'%local_ic = arith.remui %packed, {k(channels)} : index',
        f'%ic = arith.addi %local_ic, {k(index * channels)} : index',
        f'%tap_base = arith.muli %tap_d, {k(kh * kw)} : index',
        '%tap = arith.addi %tap_base, %tap_hw : index',
        '%tap1 = arith.addi %tap, %one : index',
        f'%reverse_product = arith.muli %tap1, {k(g.taps - 1)} : index',
        f'%flipped = arith.remui %reverse_product, {k(g.taps)} : index',
        f'%weight_row = arith.muli %ic, {k(g.oc)} : index',
        '%weight_channel = arith.addi %weight_row, %oc : index',
        f'%weight_base = arith.muli %weight_channel, {k(g.taps)} : index',
        '%address = arith.addi %weight_base, %flipped : index',
        views.load('w', '%address', '%word'), views.store(name, '%i', '%word'),
    ]
    return flat_stage(f'pack_w{index}', views, e, body, ['w', name], 'packed_weight_count', flat.weights, 256, 0)


def contraction(flat, index, grid, producer, word_fixture):
    return Stage(f'conv{index}', standard.source(flat),
                 standard.contract(flat) if word_fixture else standard.premised_contract(flat),
                 [f'packed_x{index}', f'packed_w{index}', f'packed_y{index}', ('scalar', 'rows')],
                 [] if word_fixture else [(standard.PASS, [], [grid], [])],
                 marker=None if word_fixture else b'%ktr_',
                 policy='exact' if word_fixture else standard.POLICY,
                 producers=None if word_fixture else [{'stage': producer}, {'stage': producer + 1}, None, None])


def unpack(g, slices, block, vector, scale):
    depth, height, width = g.out
    inputs = [(f'packed_y{i}', g.outputs) for i in range(slices)]
    out = 'z' if scale is not None else 'y'
    buffers = inputs + ([('conv_bias', g.oc)] if scale is not None else []) + [(out, g.outputs)]
    views = G.Views(buffers, ['count'])
    e = G.Emitter()
    k = e.index
    body = [
        f'%plane = arith.divui %i, {k(height * width)} : index',
        f'%position = arith.remui %i, {k(height * width)} : index',
        f'%depth = arith.remui %plane, {k(depth)} : index',
        f'%row = arith.divui %plane, {k(depth)} : index',
        f'%channel = arith.remui %row, {k(g.oc)} : index',
        f'%batch = arith.divui %row, {k(g.oc)} : index',
        f'%image_base = arith.muli %batch, {k(depth)} : index',
        '%image = arith.addi %image_base, %depth : index',
        f'%packed_base = arith.muli %image, {k(g.oc)} : index',
        '%packed_row = arith.addi %packed_base, %channel : index',
        f'%packed_pos = arith.muli %packed_row, {k(height * width)} : index',
        '%address = arith.addi %packed_pos, %position : index',
        views.load('packed_y0', '%address', '%total0'),
    ]
    for i in range(1, slices):
        body.extend([views.load(f'packed_y{i}', '%address', f'%partial{i}'),
                     f'%total{i} = arith.addf %total{i - 1}, %partial{i} : f32'])
    result = f'%total{slices - 1}'
    if scale is not None:
        body.extend([views.load('conv_bias', '%channel', '%bias'),
                     f'%biased = arith.addf {result}, %bias : f32',
                     f'%scaled = arith.mulf %biased, {e.f32(scale)} : f32'])
        result = '%scaled'
    body.append(views.store(out, '%i', result))
    return flat_stage('unpack', views, e, body, [name for name, _ in buffers], 'conv_count', g.outputs, block, vector)


def stages(g, slices, grid, block, vector, scale, word_fixture):
    if slices <= 0 or g.ic % slices:
        raise ValueError('depth-packed contraction needs equal channel slices')
    channels = g.ic // slices
    flat = geometry(g, channels)
    if flat.terms > 4096:
        raise ValueError('depth-packed contraction exceeds the supported term count')
    scratch = [('ndhwc', g.inputs)]
    stages = [transpose(g)]
    if word_fixture:
        stages[0].steps = []
    for index in range(slices):
        producer = len(stages)
        stages.extend([input_stage(g, flat, channels, index, vector), weight_stage(g, flat, channels, index),
                       contraction(flat, index, grid, producer, word_fixture)])
        scratch.extend([(f'packed_x{index}', flat.inputs), (f'packed_w{index}', flat.weights), (f'packed_y{index}', flat.outputs)])
    stages.append(unpack(g, slices, block, vector, scale))
    scratch.append(('z' if scale is not None else 'y', g.outputs))
    return stages, scratch, flat


def unpack_words(g, words):
    return words.reshape(g.batches, g.out[0], g.oc, *g.out[1:]).transpose(1, 2).contiguous().reshape(-1)


def oracle(torch, g, slices, x, weight):
    """Independent depth padding, channel packing, and flipped weights."""
    kd = g.kernel[0]
    channels = g.ic // slices
    ndhwc = x.reshape(g.batches, g.ic, *g.spatial).permute(0, 2, 3, 4, 1).contiguous()
    padded = torch.nn.functional.pad(ndhwc, (0, 0, 0, 0, 0, 0, kd - 1, kd - 1))
    w = weight.reshape(g.ic, g.oc, *g.kernel)
    result = {'ndhwc': ndhwc}
    for i in range(slices):
        selected = slice(i * channels, (i + 1) * channels)
        result[f'packed_x{i}'] = torch.cat([padded[:, k:k + g.out[0], :, :, selected] for k in range(kd)], dim=-1)
        result[f'packed_w{i}'] = w[selected].flip((2, 3, 4)).permute(1, 3, 4, 2, 0).contiguous()
    return result
