#!/usr/bin/env python3
"""The NHWC TF32 convolution pipeline of #470: geometry of the stages.

A 2D convolution over an NHWC input with a KRSC ([OC, KH, KW, IC]) weight and an NCHW output is the
existing generalized TF32 template (`workload.source`) with one input channel, read as an image of
width W*IC:

    Conv(rows, oc, ic=1, spatial=(H, W*IC), kernel=(KH, KW*IC), stride=(SH, SW*IC), padding=(PH, PW*IC),
         dilation=(DH, 1))

Input word ((b*H + ih)*W + iw)*IC + ic is the flattened coordinate (ih, iw*IC + ic); the flattened tap
kw*IC + ic at output column ow reads column ow*SW*IC + kw*IC + ic, inside exactly when iw = ow*SW + kw - PW
is inside, and the weight word oc*K + (kh*KW + kw)*IC + ic is the KRSC layout. The term order of this
source is (kh, kw, ic); the output layout is NCHW, as in the original package.
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv_standard import workload  # noqa: E402


def flattened(g: workload.Conv) -> workload.Conv:
    """The stage-1 geometry of a 2D standard convolution g (unit width dilation)."""
    if g.dims != 2 or g.dilation[1] != 1:
        raise ValueError('the NHWC stage reads 2D windows with unit width dilation')
    ic = g.ic
    return workload.Conv(g.rows, g.oc, 1, (g.spatial[0], g.spatial[1] * ic), (g.kernel[0], g.kernel[1] * ic),
                         stride=(g.stride[0], g.stride[1] * ic), padding=(g.padding[0], g.padding[1] * ic),
                         dilation=(g.dilation[0], 1), bias=g.bias)


def fused_source_text(g, views, literals, body, value) -> bytes:
    """The bias-free NHWC convolution source of nhwc.flattened(g) with an epilogue before its store: `views` (name,
    words) are the read-only parameter views inserted between the weight and the output, `literals` the root literal
    lines, `body` the epilogue lines between the fold and the output index, `value` the stored word's name."""
    flat = flattened(g)
    if flat.bias:
        raise ValueError('the fused stage reads the bias as an epilogue view')
    text = workload.source(flat).decode()
    signature = f'%weight: memref<{flat.weights}xf32>, %output:'
    store = f'          memref.store %sum, %output[%out_index] : memref<{flat.outputs}xf32>\n'
    anchor = '      %zero_float = arith.constant 0.0 : f32\n'
    out_index = '          %out_index = arith.addi %out_base, %position : index\n'
    for piece in (signature, out_index + store, anchor):
        if text.count(piece) != 1:
            raise AssertionError('unexpected convolution source text')
    text = text.replace(signature, f'%weight: memref<{flat.weights}xf32>, ' +
                        ''.join(f'%{name}: memref<{words}xf32>, ' for name, words in views) + '%output:')
    text = text.replace(anchor, anchor + literals)
    text = text.replace(out_index + store, body + out_index +
                        f'          memref.store %{value}, %output[%out_index] : memref<{flat.outputs}xf32>\n')
    return text.encode()


def transpose_source(g: workload.Conv, rounded: bool = False) -> bytes:
    """Stage 0: the exact gather of the caller's NCHW input into the NHWC workspace in output-fold form
    (analyses/transpose/TransposeSource.v): row `r = b*PLANE + pixel` of the workspace is pixel `pixel` of image
    `b`, and column `ic` is `nhwc[r*IC + ic] = input[(b*IC + ic)*PLANE + pixel]` (a one-term fold that yields the
    caller word). Nothing is rounded: every workspace word is a caller word. `rows` is `N*PLANE`.

    With `rounded` the fold yields tf32-rna/v1 of the loaded word (the seven-instruction graph of the TF32
    sources, TransposeSource.tt_rna_template): the fused rounded NHWC layout, one exact stage that reads and writes
    each word once (`nhwc[r*IC + ic] = rna(input[(b*IC + ic)*PLANE + pixel])`)."""
    n, ic, plane = g.inputs, g.ic, g.plane
    constants = '' if not rounded else RNA_CONSTANTS
    body = '            scf.yield %x : f32\n' if not rounded else RNA_X + '            scf.yield %xr : f32\n'
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @to_nhwc(%input: memref<{n}xf32>, %nhwc: memref<{n}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %pixels = arith.constant {plane} : index
      %bstride = arith.constant {ic * plane} : index
      %unit = arith.constant 1 : index
      %channels = arith.constant {ic} : index
      %fz = arith.constant 0.0 : f32
{constants}      scf.for %r = %zero to %rows step %one {{
        %batch = arith.divui %r, %pixels : index
        %pixel = arith.remui %r, %pixels : index
        %base = arith.muli %batch, %bstride : index
        %wbase = arith.muli %pixel, %unit : index
        %obase = arith.muli %r, %channels : index
        scf.for %c = %zero to %channels step %one {{
          %v = scf.for %t = %zero to %one step %one iter_args(%acc = %fz) -> (f32) {{
            %rowv = arith.muli %c, %pixels : index
            %local = arith.addi %rowv, %wbase : index
            %addr = arith.addi %base, %local : index
            %x = memref.load %input[%addr] : memref<{n}xf32>
{body}          }}
          %outidx = arith.addi %obase, %c : index
          memref.store %v, %nhwc[%outidx] : memref<{n}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


RNA_CONSTANTS = """      %magnitude = arith.constant 2147483647 : i32
      %infinity = arith.constant 2139095040 : i32
      %half = arith.constant 4096 : i32
      %keep = arith.constant -8192 : i32
      %canonical = arith.constant 2143289344 : i32
"""
RNA_X = """            %xb = arith.bitcast %x : f32 to i32
            %xm = arith.andi %xb, %magnitude : i32
            %xn = arith.cmpi ugt, %xm, %infinity : i32
            %xa = arith.addi %xb, %half : i32
            %xk = arith.andi %xa, %keep : i32
            %xs = arith.select %xn, %canonical, %xk : i32
            %xr = arith.bitcast %xs : i32 to f32
"""


TRANSPOSE_TILE = 128  # output rows (pixels) per transpose tile


def transpose_rows(g: workload.Conv) -> int:
    return g.batches * g.plane


def transpose_contract(g: workload.Conv) -> dict:
    contract = copy_contract(g.inputs)
    contract['scalars'] = [{'argument': 2, 'lower': 0, 'upper': transpose_rows(g)}]
    return contract


def transpose_witness(g: workload.Conv, rows=None) -> dict:
    witness = copy_witness(g.inputs)
    witness['arguments'].append({'integer': transpose_rows(g) if rows is None else rows})
    return witness


def transpose_grid(g: workload.Conv, limit=65535) -> int:
    """One block per tile (the persistent loop runs once), up to the launch limit."""
    return min(limit, -(-transpose_rows(g) // TRANSPOSE_TILE))


def copy_contract(elements: int) -> dict:
    """A readonly initialized source view and a writable, separated destination view of the same extent."""
    return {'schema': 'kcert.source-contract/v1', 'scalars': [],
            'buffers': [{'argument': 0, 'alignment': 16, 'readable': True, 'writable': False,
                         'initialized': [{'start': ['view_offset', 0], 'length': ['constant', 4 * elements]}]},
                        {'argument': 1, 'alignment': 16, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 1]]}


def pattern(identity, elements, fill, readable, writable):
    base = (identity + 1) * 0x1000000000
    return {'identity': identity, 'base': base, 'virtual_base': base, 'size': 4 * elements + workload.GUARD,
            'live': True, 'readable': readable, 'writable': writable,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': 4 * elements, 'buffer': {'kind': 'pattern', 'bytes': [fill]}},
                {'size': workload.GUARD, 'buffer': {'kind': 'pattern', 'bytes': [workload.POISON]}}]}}


def copy_witness(elements: int) -> dict:
    return {'arguments': [{'allocation': 0, 'extent': elements}, {'allocation': 1, 'extent': elements}],
            'allocations': [pattern(0, elements, 0, True, False), pattern(1, elements, workload.POISON, False, True)]}


def weight_source(g: workload.Conv, flipped: bool = False) -> bytes:
    """Stage W: the exact gather of the caller's weight into the KRSC workspace,
    `krsc[oc*K + tap*IC + ic] = weight[(oc*IC + ic)*TAPS + tap]`, or for a stride-1 transposed convolution
    (`flipped`, the [IC, OC, taps] layout read at the reversed tap) `weight[(ic*OC + oc)*TAPS + (TAPS-1-tap)]`,
    with the reversed tap spelled `((tap+1)*(TAPS-1)) mod TAPS` as in the #443 pre-layout. Nothing is rounded."""
    n, ic, taps, oc = g.weights, g.ic, g.taps, g.oc
    if flipped:
        index = f'''        %tap_next = arith.addi %tap, %one : index
        %flip_product = arith.muli %tap_next, %last_tap : index
        %flipped = arith.remui %flip_product, %taps : index
        %row0 = arith.muli %channel, %out_channels : index
        %row = arith.addi %row0, %oc : index
        %base = arith.muli %row, %taps : index
        %index = arith.addi %base, %flipped : index
'''
        extra = f'''      %last_tap = arith.constant {taps - 1} : index
      %out_channels = arith.constant {oc} : index
'''
    else:
        index = '''        %row0 = arith.muli %oc, %channels : index
        %row = arith.addi %row0, %channel : index
        %base = arith.muli %row, %taps : index
        %index = arith.addi %base, %tap : index
'''
        extra = ''
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @to_krsc(%weight: memref<{n}xf32>, %krsc: memref<{n}xf32>) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %count = arith.constant {n} : index
      %channels = arith.constant {ic} : index
      %taps = arith.constant {taps} : index
{extra}      scf.for %i = %zero to %count step %one {{
        %channel = arith.remui %i, %channels : index
        %rest = arith.divui %i, %channels : index
        %tap = arith.remui %rest, %taps : index
        %oc = arith.divui %rest, %taps : index
{index}        %w = memref.load %weight[%index] : memref<{n}xf32>
        memref.store %w, %krsc[%i] : memref<{n}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def weight_site(flipped: bool) -> int:
    """The prefix constants before the weight gather loop."""
    return 7 if flipped else 5


BLOCK = 256
# Shared caller arguments of the pipeline.
INPUT, WEIGHT, NHWC, KRSC, OUTPUT, ROWS, PIXELS = range(7)
STAGE0_BINDINGS = [{'argument': INPUT}, {'argument': NHWC}, {'argument': PIXELS}]
STAGEW_BINDINGS = [{'argument': WEIGHT}, {'argument': KRSC}]
STAGE1_BINDINGS = [{'argument': NHWC}, {'argument': KRSC}, {'argument': OUTPUT}, {'argument': ROWS}]
STAGE1_PRODUCERS = [{'stage': 0}, {'stage': 1}, None, None]


TRANSPOSE_PASS = 'contraction.ordered_fp32_conv'  # with the 2-integer transpose launch [TP, GRID] (#470)


def parallelize(c, site, elements):
    c.apply(c.propose('loop.parallelize', [site], integers=[-(-elements // BLOCK), BLOCK]))


def sessions(*args, **kwargs):
    raise RuntimeError('sessions is retired; use kcert.Session')


def shared_witness(g: workload.Conv, rows=0, pixels=None):
    """Compact pipeline caller: zero input and weight, poisoned workspaces and output, 4096-byte guards; the
    convolution's [rows] and the transpose's [pixels] rows (all images unless given)."""
    counts = [g.inputs, g.weights, g.inputs, g.weights, g.outputs]
    allocations = [pattern(i, n, workload.POISON if i in (NHWC, KRSC, OUTPUT) else 0, True, i in (NHWC, KRSC, OUTPUT))
                   for i, n in enumerate(counts)]
    return {'arguments': [{'allocation': i, 'extent': n} for i, n in enumerate(counts)] +
            [{'integer': rows}, {'integer': transpose_rows(g) if pixels is None else pixels}],
            'allocations': allocations}


def build(*args, **kwargs):
    raise RuntimeError('build is retired; use kcert.Session')


def nhwc_reference(torch, data):
    """The words stage 0 writes from the caller's [N, IC, H, W] input."""
    return data.permute(0, 2, 3, 1).contiguous()


def krsc_reference(torch, g: workload.Conv, weight, flipped=False):
    """The words stage W writes from the caller's weight ([OC, IC, KH, KW], or [IC, OC, KH, KW] when flipped)."""
    if flipped:
        weight = weight.transpose(0, 1).flip(dims=(2, 3))
    return weight.permute(0, 2, 3, 1).contiguous()
