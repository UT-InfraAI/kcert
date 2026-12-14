"""Checked WGMMA convolution with direct ordinary stores in NHWC order."""
from dataclasses import replace
from math import prod

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec


MARKER = b'nhwcindex = arith.addi'


def source(g):
    flat = nhwc.flattened(g)
    if flat.bias or not W.im2col_shape(g):
        raise ValueError('direct NHWC output requires the bias-free WGMMA im2col source')
    text = C.source(flat).decode()
    anchor = '      %zero_float = arith.constant 0.0 : f32\n'
    old_store = f'          memref.store %sum, %output[%out_index] : memref<{flat.outputs}xf32>\n'
    dense = '          %out_index = arith.addi %out_base, %position : index\n'
    if text.count(anchor) != 1 or text.count(dense + old_store) != 1:
        raise ValueError('unexpected WGMMA convolution source template')
    literals = (f'      %store_channels = arith.constant {g.oc} : index\n'
                f'      %store_capacity = arith.constant {flat.outputs} : index\n')
    # The admitted scalar tail selects the original word on either branch,
    # including signed zero and NaN. Backend canonicalization removes it.
    epilogue = ('          %same = arith.cmpf ogt, %sum, %sum : f32\n'
                '          %stored = arith.select %same, %sum, %sum : f32\n')
    body = [
        '%store_column = arith.remui %out_index, %out_length : index',
        '%height_index = arith.remui %out_index, %one : index',
        '%store_row = arith.divui %out_index, %out_length : index',
        '%image = arith.divui %store_row, %store_channels : index',
        '%store_channel = arith.remui %store_row, %store_channels : index',
        '%image_base = arith.muli %image, %out_length : index',
        '%pixel = arith.addi %image_base, %store_column : index',
        '%pixel_base = arith.muli %pixel, %store_channels : index',
        '%address_raw = arith.addi %pixel_base, %store_channel : index',
        '%store_address = arith.remui %address_raw, %store_capacity : index',
        '%height_ok = arith.cmpi ult, %height_index, %one : index',
        '%column_ok = arith.cmpi ult, %store_column, %out_length : index',
        '%live = arith.andi %height_ok, %column_ok : i1',
        'scf.if %live {',
        f'  memref.store %stored, %output[%store_address] : memref<{flat.outputs}xf32>',
        '  scf.yield',
        '} else {',
        '  scf.yield',
        '}',
    ]
    return text.replace(anchor, anchor + literals).replace(
        dense + old_store, epilogue + dense + ''.join('          ' + line + '\n' for line in body)).encode()


def prefix(g, grid):
    transpose, weights, conv = W.prefix(g, grid)
    return [transpose, weights, replace(conv, source=source(g), marker=MARKER)]


def spec(batches=2, ic=32, oc=64, spatial=(5, 7), filter_shape=(3, 3), grid=4, *, channels_last=True):
    """A prefix fixture with the identical checked NCHW-output control."""
    g = C.Conv(batches * oc, oc, ic, tuple(spatial), tuple(filter_shape))
    allocations = [Allocation(name, size) for name, size in (
        ('x', g.inputs), ('w', g.weights), ('nhwc', g.inputs), ('krsc', g.weights), ('y', g.outputs))]
    stages = prefix(g, grid) if channels_last else W.prefix(g, grid)
    result = PipelineSpec(allocations, [('pixels', 0), ('rows', 0)], stages)
    result.geometry = g
    result.full = {'rows': g.rows, 'pixels': g.batches * g.plane}
    return result


def resident_limits(resident):
    """Maximum resident blocks and warps reported by CUDA for the loaded functions."""
    from runtime.launch.cooperative import driver_co_resident

    limits = []
    for stage, (function, binding, _, _) in zip(resident.spec.stages, resident.stages, strict=True):
        blocks = driver_co_resident(resident.cuda, function, binding, 1)
        warps = -(-prod(binding['block_dim']) // 32)
        limits.append(dict(stage=stage.name, blocks_per_sm=blocks, warps_per_sm=blocks * warps))
    return limits
