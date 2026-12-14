#!/usr/bin/env python3
"""KernelBench Level 2 #1 and #31 (#482): a TF32 Conv2d followed by an exact per-channel epilogue.

Both pinned models apply the same convolution, nn.Conv2d(64, 128, 3) with its default bias, to a `torch.rand` input
of shape [128, 64, 128, 128]. Then:
- #1:  `relu(conv + b0) + b1`;
- #31: `(min(conv + b0, 0.5) + b1) * 2`;
where b0 is the convolution's bias and b1 the model's `bias` parameter of shape [128, 1, 1].

The source pipeline has four stages over one shared caller:
- stage 0 (exact): the NCHW -> NHWC transpose of the input (#470, kernelbench_conv_standard/nhwc.py);
- stage W (exact): the KRSC gather of the weight;
- stage 1 (a100-tf32-mma/v1, under the v2 value premises): the bias-free NHWC convolution into the CONV workspace,
  emitted as the row-run TF32 kernel. The mixed pipeline admits only bias-free TF32 convolution stages, so b0 moves
  to the epilogue;
- stage 2 (exact, loop.parallelize): the epilogue. Output i, of channel c = (i / OUT_PLANE) mod OC, applies the
  problem's ops in order to CONV[i] with strict nearest-even FP32 arithmetic:
  `add b0[c]`, then `relu` (cmpf ole x, 0 -> select 0 else x) or `min 0.5` (cmpf ole 0.5, x -> select 0.5 else x),
  then `add b1[c]`, then for #31 `mul 2.0`.
  loop.parallelize admits only a constant or caller-scalar loop bound, so the count is a caller argument;
  EpiloguePipeline's caller check refuses every caller whose count is not rows * OUT_PLANE.
"""
from __future__ import annotations
import struct
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as standard  # noqa: E402
from bench.kernelbench.l1.conv.conv_standard.workload import Conv, GUARD, POISON  # noqa: E402

PACKAGE = Path(__file__).resolve().parent
REVISION = '423217d9fda91e0c2d67e4a43bf62f96f6d104f1'
WEIGHT_SEED = 42  # KernelBench eval.set_seed(seed_num=42) before Model construction
F32_ZERO, F32_HALF, F32_TWO = 0x00000000, 0x3F000000, 0x40000000

# The epilogue ops: ('bias', k) adds parameter k (0: the conv bias, 1: the model bias) of the output's channel;
# ('relu',), ('min', word) and ('mul', word) are the exact selections and the strict product with a constant word.
VARIANTS = {
    1: dict(upstream='1_Conv2D_ReLU_BiasAdd.py',
            upstream_sha256='45ee3a3db038396c982207b36812086bf1b94472ebbf229c5e76c5ea0b90f89f',
            chain='convolution -> relu -> add', ops=(('bias', 0), ('relu',), ('bias', 1)),
            formula='relu(conv(x) + b0) + b1'),
    31: dict(upstream='31_Conv2d_Min_Add_Multiply.py',
             upstream_sha256='c66711246404f71123a6edf5ddcd5c0a01e2cd986725d21401424ca0669c85a5',
             chain='convolution -> minimum -> add -> mul', ops=(('bias', 0), ('min', F32_HALF), ('bias', 1), ('mul', F32_TWO)),
             formula='(min(conv(x) + b0, 0.5) + b1) * 2'),
}
BATCH, IC, OC, SPATIAL, KERNEL = 128, 64, 128, (128, 128), (3, 3)


def geometry(batches=BATCH, oc=OC, ic=IC, spatial=SPATIAL, kernel=KERNEL) -> Conv:
    """The direct (NCHW) convolution, bias-free: the bias is the epilogue's b0."""
    return Conv(batches * oc, oc, ic, spatial, kernel)


def hex_word(word):
    return f'0x{word:08X}'


EPILOGUE_PREFIX = 4  # %zero, %one, %out_plane, %channels: the root instructions before the loop (with the constants below)


def epilogue_constants(ops):
    words = []
    for op in ops:
        if op[0] in ('min', 'mul') and op[1] not in words:
            words.append(op[1])
    relu = any(op[0] == 'relu' for op in ops)
    return words, relu


def epilogue_source(g: Conv, ops) -> bytes:
    """Stage 2: out[i] = ops(conv[i]) with the per-channel parameters of channel (i / OUT_PLANE) mod OC."""
    n, oc = g.outputs, g.oc
    words, relu = epilogue_constants(ops)
    constants = [f'      %zero = arith.constant 0 : index', f'      %one = arith.constant 1 : index',
                 f'      %out_plane = arith.constant {g.out_plane} : index', f'      %channels = arith.constant {oc} : index']
    if relu:
        constants.append(f'      %fzero = arith.constant {hex_word(F32_ZERO)} : f32')
    for k, word in enumerate(words):
        constants.append(f'      %c{k} = arith.constant {hex_word(word)} : f32')
    body = ['%plane = arith.divui %i, %out_plane : index', '%channel = arith.remui %plane, %channels : index',
            f'%v0 = memref.load %conv[%i] : memref<{n}xf32>']
    value = 'v0'
    for step, op in enumerate(ops, 1):
        out = f'v{step}'
        if op[0] == 'bias':
            body.append(f'%p{step} = memref.load %b{op[1]}[%channel] : memref<{oc}xf32>')
            body.append(f'%{out} = arith.addf %{value}, %p{step} : f32')
        elif op[0] == 'relu':
            body.append(f'%n{step} = arith.cmpf ole, %{value}, %fzero : f32')
            body.append(f'%{out} = arith.select %n{step}, %fzero, %{value} : f32')
        elif op[0] == 'min':
            c = f'c{words.index(op[1])}'
            body.append(f'%n{step} = arith.cmpf ole, %{c}, %{value} : f32')
            body.append(f'%{out} = arith.select %n{step}, %{c}, %{value} : f32')
        elif op[0] == 'mul':
            c = f'c{words.index(op[1])}'
            body.append(f'%{out} = arith.mulf %{value}, %{c} : f32')
        else:
            raise ValueError(op)
        value = out
    body.append(f'memref.store %{value}, %output[%i] : memref<{n}xf32>')
    lines = constants + ['      scf.for %i = %zero to %count step %one {'] + [f'        {b}' for b in body] + ['      }']
    text = '\n'.join(lines)
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @epilogue(%conv: memref<{n}xf32>, %b0: memref<{oc}xf32>, %b1: memref<{oc}xf32>, %output: memref<{n}xf32>, %count: index) kernel {{
{text}
      gpu.return
    }}
  }}
}}
'''.encode()


def epilogue_site(ops) -> int:
    words, relu = epilogue_constants(ops)
    return EPILOGUE_PREFIX + int(relu) + len(words)


def readable(argument, elements):
    return {'argument': argument, 'alignment': 4, 'readable': True, 'writable': False,
            'initialized': [{'start': ['view_offset', argument], 'length': ['constant', 4 * elements]}]}


def epilogue_contract(g: Conv) -> dict:
    return {'schema': 'kcert.source-contract/v1',
            'scalars': [{'argument': 4, 'lower': 0, 'upper': g.outputs}],
            'buffers': [readable(0, g.outputs), readable(1, g.oc), readable(2, g.oc),
                        {'argument': 3, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 3], [1, 3], [2, 3]]}


def epilogue_witness(g: Conv) -> dict:
    counts = [g.outputs, g.oc, g.oc, g.outputs]
    return {'arguments': [{'allocation': i, 'extent': n} for i, n in enumerate(counts)] + [{'integer': 0}],
            'allocations': [nhwc.pattern(i, n, POISON if i == 3 else 0, i != 3, i == 3) for i, n in enumerate(counts)]}


def epilogue_caller(g: Conv, conv_words, b0, b1, count):
    """A dense small caller of the epilogue stage alone: explicit words, poisoned output, 4096-byte guards."""
    caller = epilogue_witness(g)
    caller['arguments'][-1]['integer'] = count
    for allocation, words in zip(caller['allocations'], (conv_words, b0, b1, None)):
        allocation.pop('buffer')
        if words is None:
            allocation['bytes'] = [POISON] * allocation['size']
        else:
            allocation['bytes'] = list(struct.pack(f'<{len(words)}I', *words) + bytes([POISON]) * GUARD)
    return caller


# Shared caller arguments of the four-stage pipeline.
INPUT, WEIGHT, NHWC, KRSC, CONV, B0, B1, OUTPUT, ROWS, PIXELS, COUNT = range(11)
STAGE0_BINDINGS = [{'argument': INPUT}, {'argument': NHWC}, {'argument': PIXELS}]
STAGEW_BINDINGS = [{'argument': WEIGHT}, {'argument': KRSC}]
STAGE1_BINDINGS = [{'argument': NHWC}, {'argument': KRSC}, {'argument': CONV}, {'argument': ROWS}]
STAGE1_PRODUCERS = [{'stage': 0}, {'stage': 1}, None, None]
STAGE2_BINDINGS = [{'argument': CONV}, {'argument': B0}, {'argument': B1}, {'argument': OUTPUT}, {'argument': COUNT}]
EPILOGUE_BLOCK = 256
WRITTEN = (NHWC, KRSC, CONV, OUTPUT)


def counts(g: Conv):
    return [g.inputs, g.weights, g.inputs, g.weights, g.outputs, g.oc, g.oc, g.outputs]


def shared_witness(g: Conv, rows=0, pixels=None):
    """Compact pipeline caller: zero input, weight and parameters, poisoned workspaces and output, 4096-byte guards.
    The CONV workspace is read by stage 2, so it is initialized (poison) at setup."""
    allocations = [nhwc.pattern(i, n, POISON if i in WRITTEN else 0, True, i in WRITTEN) for i, n in enumerate(counts(g))]
    return {'arguments': [{'allocation': i, 'extent': n} for i, n in enumerate(counts(g))] +
            [{'integer': rows}, {'integer': nhwc.transpose_rows(g) if pixels is None else pixels},
             {'integer': rows * g.out_plane}],
            'allocations': allocations}


def epilogue_grid(g: Conv, limit=65535):
    return min(limit, -(-g.outputs // EPILOGUE_BLOCK))


def sessions(*args, **kwargs):
    raise RuntimeError('sessions is retired; use kcert.Session')


def build(*args, **kwargs):
    raise RuntimeError('build is retired; use kcert.Session')


def epilogue_reference(torch, conv, b0, b1, ops, oc):
    """The words stage 2 writes from the active CONV words, a [rows, OUT_PLANE] view whose row r has channel r mod OC
    (device mirror with the same strict FP32 operations; the selections are spelled as the source's cmpf/select, so
    -0 and NaN behave identically)."""
    channel = torch.arange(conv.shape[0], device=conv.device) % oc
    v = conv
    for op in ops:
        if op[0] == 'bias':
            v = v + (b0 if op[1] == 0 else b1)[channel].reshape(-1, 1)
        elif op[0] == 'relu':
            v = torch.where(v <= 0, torch.zeros_like(v), v)
        elif op[0] == 'min':
            c = struct.unpack('<f', struct.pack('<I', op[1]))[0]
            v = torch.where(v >= c, torch.full_like(v, c), v)
        elif op[0] == 'mul':
            c = struct.unpack('<f', struct.pack('<I', op[1]))[0]
            v = v * c
    return v
