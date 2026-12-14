"""Level 2 transposed-convolution chains with the elementwise epilogue fused into the TF32 phase kernel
(`contraction.tf32_phase_epilogue`).

`fused_source` takes the TF32 phase-convolution source of kernelbench_conv_transpose_common and an
`EPILOGUES` entry of stages.py, and builds one source whose fold result passes through the same strict FP32
operations, in the same order, before its single store. The arguments are the convolution's (input, weight,
output, rows) followed by the row views (loaded at the channel `r mod OC`) and the element views (loaded at the
output index). Both pipelines therefore publish identical words for identical convolution words.
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l2.common.sources import f32  # noqa: E402

PASS = 'contraction.tf32_phase_epilogue'
MARK = b'%ktq_'


def fused_source(g, epilogue, *, rounded=True):
    from bench.kernelbench.l1.conv.conv_transpose_common import workload as transposed
    text = transposed.source(g, rounded=rounded).decode()
    n, oc = g.outputs, g.oc
    row_views, element_views = epilogue['row_views'], epilogue['element_views']
    params = ''.join(f', %{v}: memref<{oc}xf32>' for v in row_views) + \
        ''.join(f', %{v}: memref<{n}xf32>' for v in element_views)
    head = '%rows: index) kernel {'
    assert text.count(head) == 1
    text = text.replace(head, head.replace(') kernel {', params + ') kernel {'))
    constants = ''.join(f'      %c_{name} = arith.constant {f32(value)} : f32\n' for name, value in epilogue['constants'])
    anchor = '      scf.for %r = %zero to %rows step %one {\n'
    assert text.count(anchor) == 1
    text = text.replace(anchor, constants + anchor)
    lines = []
    op = lambda result, rhs: lines.append(f'          %{result} = {rhs}\n')  # noqa: E731
    operands = {'y': '%sum'}
    for name, _ in epilogue['constants']:
        operands[name] = f'%c_{name}'
    if element_views:
        op('e_index', 'arith.addi %out_base, %position : index')
    for v in row_views:
        operands[v] = f'%{v}_value'
        op(f'{v}_value', f'memref.load %{v}[%channel] : memref<{oc}xf32>')
    for v in element_views:
        operands[v] = f'%{v}_value'
        op(f'{v}_value', f'memref.load %{v}[%e_index] : memref<{n}xf32>')
    last = None
    for result, kind, args in epilogue['ops']:
        a = [operands[x] for x in args]
        name = f'e_{result}'
        if kind in ('addf', 'mulf', 'divf'):
            op(name, f'arith.{kind} {a[0]}, {a[1]} : f32')
        elif kind == 'clamp_low':
            op(f'{name}_below', f'arith.cmpf ogt, {a[1]}, {a[0]} : f32')
            op(name, f'arith.select %{name}_below, {a[1]}, {a[0]} : f32')
        elif kind == 'clamp_high':
            op(f'{name}_above', f'arith.cmpf ogt, {a[0]}, {a[1]} : f32')
            op(name, f'arith.select %{name}_above, {a[1]}, {a[0]} : f32')
        else:
            raise ValueError(kind)
        operands[result] = last = f'%{name}'
    tail = ('          %out_index = arith.addi %out_base, %position : index\n'
            f'          memref.store %sum, %output[%out_index] : memref<{n}xf32>\n')
    assert text.count(tail) == 1
    text = text.replace(tail, ''.join(lines) + tail.replace('memref.store %sum', f'memref.store {last}'))
    return text.encode()


def fused_views(g, epilogue):
    """(elements, written) per buffer argument, then the rows scalar's position."""
    return ([(g.inputs, False), (g.weights, False), (g.outputs, True)] +
            [(g.oc, False)] * len(epilogue['row_views']) + [(g.outputs, False)] * len(epilogue['element_views']))


def fused_contract(g, epilogue):
    views = fused_views(g, epilogue)
    positions = [0, 1, 2] + list(range(4, 4 + len(views) - 3))
    buffers = []
    for position, (elements, written) in zip(positions, views):
        buffers.append({'argument': position, 'alignment': 4, 'readable': not written, 'writable': written,
                        'initialized': [] if written else [{'start': ['view_offset', position],
                                                            'length': ['constant', elements * 4]}]})
    return {'schema': 'kcert.source-contract/v1', 'scalars': [{'argument': 3, 'lower': 0, 'upper': g.rows}],
            'buffers': buffers, 'separations': [[p, 2] for p in positions if p != 2]}
