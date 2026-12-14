"""Checked zero-padded input and weight layouts for Hopper WGMMA convolution."""
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.gemm import stages as G


LOGICAL_CHANNELS = 8
STAGED_CHANNELS = 16


def packing_stage(name, input_name, output_name, rows, plane, *, channels=LOGICAL_CHANNELS, active=None, staged=None):
    """Transpose channel-major words, round to TF32, and pad each pixel or tap with +0."""
    if channels not in (8, 16):
        raise ValueError('the WGMMA packer serves 8 or 16 logical channels')
    staged = 2 * channels if staged is None else staged
    if staged not in (16, 32) or channels >= staged:
        raise ValueError('the staged channels must be 16 or 32 and exceed the logical channels')
    source_words = rows * plane * channels
    destination_words = rows * plane * staged
    e = G.Emitter()
    views = G.Views([('source', source_words), ('destination', destination_words)], [active] if active else [])
    physical = e.index(staged)
    logical = e.index(channels)
    pixels = e.index(plane)
    stride = e.index(plane * channels)
    upper = '%' + active if active else e.index(destination_words)
    body = [f'%row_pixel = arith.divui %i, {physical} : index',
            f'%lane = arith.remui %i, {physical} : index',
            f'%channel = arith.remui %lane, {logical} : index',
            f'%row = arith.divui %row_pixel, {pixels} : index',
            f'%pixel = arith.remui %row_pixel, {pixels} : index',
            f'%base = arith.muli %row, {stride} : index',
            f'%channel_base = arith.muli %channel, {pixels} : index',
            '%input_base = arith.addi %base, %channel_base : index',
            '%offset = arith.addi %input_base, %pixel : index',
            views.load('source', '%offset', '%x'),
            *[line.strip() for line in nhwc.RNA_X.splitlines()],
            f'%live = arith.cmpi ult, %lane, {logical} : index',
            f'%padded = arith.select %live, %xr, {e.f32(0.0)} : f32',
            views.store('destination', '%i', '%padded')]
    root = e.root() + [line.strip() for line in nhwc.RNA_CONSTANTS.splitlines()]
    loop = f'      scf.for %i = %zero to {upper} step %one {{\n' + G.indent(body, 8) + '      }\n'
    block = 256
    plan = [('loop.parallelize', [len(root)], [min(65535, -(-destination_words // block)), block], [])]
    contract = buffer_contract([(source_words, False), (destination_words, True)], destination_words,
                               alignments={0: 16, 1: 16})
    bindings = [input_name, output_name]
    if active:
        bindings.append(('scalar', active))
    else:
        contract['scalars'] = []
    return Stage(name, G.function(name, views, root, loop), contract, bindings, plan)


def physical_geometry(logical, staged=None):
    if (logical.dims != 2 or logical.ic not in (8, 16) or logical.oc != 64 or logical.bias
            or logical.stride != (1, 1) or logical.dilation != (1, 1)):
        raise ValueError('padding serves bias-free 2D stride-one undilated IC=8 or IC=16, OC=64 convolution')
    return C.Conv(logical.rows, logical.oc, staged or 2 * logical.ic, logical.spatial, logical.kernel,
                  stride=logical.stride, padding=logical.padding, dilation=logical.dilation)


def add_prefix(spec, grid, *, staged=STAGED_CHANNELS):
    """Replace the convolution while preserving its logical inputs and registered downstream stages."""
    logical = spec.geometry
    if logical.ic != LOGICAL_CHANNELS:
        raise ValueError('the guarded IC=8 prefix requires exactly eight logical channels')
    physical = physical_geometry(logical, staged)
    conv = W.prefix(physical, grid)[-1]
    if spec.stages[0].name != 'conv' or len(spec.stages[0].bindings) != 4:
        raise ValueError('padding requires the original NCHW convolution at pipeline entry')
    active = 'padded_words' if staged == STAGED_CHANNELS else None
    prefix = [packing_stage('transpose', 'x', 'nhwc', logical.batches, logical.plane, active=active,
                            staged=staged),
              packing_stage('weight', 'w', 'krsc', logical.oc, logical.taps, staged=staged), conv]
    allocations = spec.allocations + [Allocation('nhwc', physical.inputs), Allocation('krsc', physical.weights)]
    scalars = [*spec.scalars, ('padded_words', 0)] if active else spec.scalars
    padded = PipelineSpec(allocations, scalars, prefix + spec.stages[1:])
    for name, value in vars(spec).items():
        if name not in vars(padded):
            setattr(padded, name, value)
    padded.physical = physical
    padded.fixed_layout = active is None
    padded.full = activity(padded, spec.full)
    padded.consistent = lambda values: (spec.consistent({k: v for k, v in values.items() if k != 'padded_words'})
                                        and (padded.fixed_layout or
                                             values['padded_words'] == activity(padded, values)['padded_words']))
    return padded


def activity(spec, values):
    if getattr(spec, 'fixed_layout', False):
        return dict(values)
    images = -(-values['rows'] // spec.geometry.oc)
    return {**values, 'padded_words': images * spec.geometry.plane * spec.physical.ic}


def rounded_layouts(torch, spec, x, weight):
    """Independent packing reference from logical tensors and explicit +0 channels."""
    from bench.kernelbench.l1.conv.conv_standard.experiment_tf32 import rna_tensor

    logical = spec.geometry
    x = x.reshape(logical.batches, logical.ic, logical.plane).transpose(1, 2)
    weight = weight.reshape(logical.oc, logical.ic, logical.taps).transpose(1, 2)
    return tuple(torch.nn.functional.pad(rna_tensor(torch, words.contiguous()),
                                         (0, spec.physical.ic - logical.ic)).reshape(-1)
                 for words in (x, weight))
