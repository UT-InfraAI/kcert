#!/usr/bin/env python3
"""KernelBench Level 2 #32 (#485): a TF32 Conv2d, a scale and a minimum over the channels.

The pinned model is `torch.min(conv(x) * 2.0, dim=1, keepdim=True)[0]` with `nn.Conv2d(64, 128, 3)` (default bias
b0) on a `torch.rand` input of shape [64, 64, 256, 256]. The output is [64, 1, 254, 254].

The source pipeline has four stages over one shared caller:
- stage 0 (exact): the NCHW -> NHWC transpose of the input (#470, kernelbench_conv_standard/nhwc.py);
- stage W (exact): the KRSC gather of the weight;
- stage 1 (a100-tf32-mma/v1, under the v2 value premises): the bias-free NHWC convolution into the CONV workspace,
  emitted as the row-run TF32 kernel. The mixed pipeline admits only bias-free TF32 convolution stages, so b0 moves
  to stage 2;
- stage 2 (exact, loop.map_output_folds_tiled): for image b and pixel p, the ordered minimum over the channels
  k = 0..OC-1 (torch.min's fold: from +inf, keep the accumulator when acc <= v, a NaN accumulator stays) of
  `v_k = (CONV[(b*OC + k)*PLANE + p] + b0[k]) * 2.0`, with strict nearest-even FP32 arithmetic.
  Its row count is the image count; EpiloguePipeline's caller check refuses every caller whose stage-1 row count
  is not OC times it.
"""
from __future__ import annotations
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv_standard import nhwc  # noqa: E402
from bench.kernelbench.l1.conv.conv_standard.workload import Conv, GUARD, POISON  # noqa: E402

PACKAGE = Path(__file__).resolve().parent
PROBLEM = 32
UPSTREAM = '32_Conv2d_Scaling_Min.py'
UPSTREAM_SHA256 = '61653138241c49110250399f1544bf07db3eafa939ed6dbdab77d7f96c0e76e7'
CHAIN = 'convolution -> mul -> min(dim=1)'
FORMULA = 'min_k ((conv(x)[k] + b0[k]) * 2)'
BATCH, IC, OC, SPATIAL, KERNEL = 64, 64, 128, (256, 256), (3, 3)
F32_TWO, F32_POS_INF = 0x40000000, 0x7F800000
SCALE = 2.0


def geometry(batches=BATCH, oc=OC, ic=IC, spatial=SPATIAL, kernel=KERNEL) -> Conv:
    """The direct (NCHW) convolution, bias-free: the bias is added in stage 2."""
    return Conv(batches * oc, oc, ic, spatial, kernel)


def hex_word(word):
    return f'0x{word:08X}'


MIN_PREFIX = 8  # the root constants before the row loop: the map_output_folds_tiled site


def min_source(g: Conv) -> bytes:
    """Stage 2: out[b*PLANE + p] = fold_min_k ((conv[(b*OC + k)*PLANE + p] + b0[k]) * 2)."""
    n, oc, plane = g.outputs, g.oc, g.out_plane
    outputs = g.batches * plane
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @channel_min(%conv: memref<{n}xf32>, %b0: memref<{oc}xf32>, %output: memref<{outputs}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant {plane} : index
      %count = arith.constant {oc} : index
      %pitch = arith.constant {plane} : index
      %row_stride = arith.constant {oc * plane} : index
      %scale = arith.constant {hex_word(F32_TWO)} : f32
      %initial = arith.constant {hex_word(F32_POS_INF)} : f32
      scf.for %r = %zero to %rows step %one {{
        %base = arith.muli %r, %row_stride : index
        %out_base = arith.muli %r, %columns : index
        scf.for %column = %zero to %columns step %one {{
          %folded = scf.for %k = %zero to %count step %one iter_args(%acc = %initial) -> (f32) {{
            %offset = arith.muli %k, %pitch : index
            %row_index = arith.addi %base, %offset : index
            %index = arith.addi %row_index, %column : index
            %x = memref.load %conv[%index] : memref<{n}xf32>
            %bias = memref.load %b0[%k] : memref<{oc}xf32>
            %biased = arith.addf %x, %bias : f32
            %scaled = arith.mulf %biased, %scale : f32
            %acc_ordered = arith.cmpf ole, %acc, %acc : f32
            %keep_acc = arith.cmpf ole, %acc, %scaled : f32
            %picked = arith.select %keep_acc, %acc, %scaled : f32
            %next = arith.select %acc_ordered, %picked, %acc : f32
            scf.yield %next : f32
          }}
          %out_index = arith.addi %out_base, %column : index
          memref.store %folded, %output[%out_index] : memref<{outputs}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def readable(argument, elements):
    return {'argument': argument, 'alignment': 4, 'readable': True, 'writable': False,
            'initialized': [{'start': ['view_offset', argument], 'length': ['constant', 4 * elements]}]}


def min_contract(g: Conv) -> dict:
    return {'schema': 'kcert.source-contract/v1',
            'scalars': [{'argument': 3, 'lower': 0, 'upper': g.batches}],
            'buffers': [readable(0, g.outputs), readable(1, g.oc),
                        {'argument': 2, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 2], [1, 2]]}


def min_counts(g: Conv):
    return [g.outputs, g.oc, g.batches * g.out_plane]


def min_witness(g: Conv) -> dict:
    counts = min_counts(g)
    return {'arguments': [{'allocation': i, 'extent': n} for i, n in enumerate(counts)] + [{'integer': 0}],
            'allocations': [nhwc.pattern(i, n, POISON if i == 2 else 0, i != 2, i == 2) for i, n in enumerate(counts)]}


def min_caller(g: Conv, conv_words, b0, rows):
    """A dense small caller of stage 2 alone: explicit words, poisoned output, 4096-byte guards."""
    caller = min_witness(g)
    caller['arguments'][-1]['integer'] = rows
    for allocation, words in zip(caller['allocations'], (conv_words, b0, None)):
        allocation.pop('buffer')
        if words is None:
            allocation['bytes'] = [POISON] * allocation['size']
        else:
            allocation['bytes'] = list(struct.pack(f'<{len(words)}I', *words) + bytes([POISON]) * GUARD)
    return caller


# Shared caller arguments of the four-stage pipeline.
INPUT, WEIGHT, NHWC, KRSC, CONV, B0, OUTPUT, ROWS, PIXELS, IMAGES = range(10)
STAGE0_BINDINGS = [{'argument': INPUT}, {'argument': NHWC}, {'argument': PIXELS}]
STAGEW_BINDINGS = [{'argument': WEIGHT}, {'argument': KRSC}]
STAGE1_BINDINGS = [{'argument': NHWC}, {'argument': KRSC}, {'argument': CONV}, {'argument': ROWS}]
STAGE1_PRODUCERS = [{'stage': 0}, {'stage': 1}, None, None]
STAGE2_BINDINGS = [{'argument': CONV}, {'argument': B0}, {'argument': OUTPUT}, {'argument': IMAGES}]
MIN_BLOCK = 256
WRITTEN = (NHWC, KRSC, CONV, OUTPUT)


def min_tiles(g: Conv, block=MIN_BLOCK):
    return -(-g.out_plane // block)


def counts(g: Conv):
    return [g.inputs, g.weights, g.inputs, g.weights, g.outputs, g.oc, g.batches * g.out_plane]


def shared_witness(g: Conv, images=0, pixels=None):
    """Compact pipeline caller: zero input, weight and bias, poisoned workspaces and output, 4096-byte guards.
    The CONV workspace is read by stage 2, so it is initialized (poison) at setup."""
    allocations = [nhwc.pattern(i, n, POISON if i in WRITTEN else 0, True, i in WRITTEN) for i, n in enumerate(counts(g))]
    return {'arguments': [{'allocation': i, 'extent': n} for i, n in enumerate(counts(g))] +
            [{'integer': images * g.oc}, {'integer': nhwc.transpose_rows(g) if pixels is None else pixels},
             {'integer': images}],
            'allocations': allocations}


def sessions(*args, **kwargs):
    raise RuntimeError('sessions is retired; use kcert.Session')


def build(*args, **kwargs):
    raise RuntimeError('build is retired; use kcert.Session')


def min_reference(torch, conv, b0):
    """The words stage 2 writes from active CONV words viewed as [images, OC, PLANE] (an independent device mirror:
    the same strict FP32 operations, the source's cmpf/select fold in channel order)."""
    v = (conv + b0.reshape(1, -1, 1)) * SCALE
    acc = torch.full_like(v[:, 0], float('inf'))
    for k in range(v.shape[1]):
        x = v[:, k]
        acc = torch.where(acc != acc, acc, torch.where(acc <= x, acc, x))
    return acc
