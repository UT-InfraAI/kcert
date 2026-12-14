"""Live-phase 3-stage pipeline for strided transposed convolutions with one live phase class (#454).

When every dilation is a multiple of its stride (e.g. L1 #77: stride=2, dilation=2), every tap has
the same residue ``r = P mod s`` per axis, so only one output phase class has present terms and
every other output is +0. On the live class ``o = r + s * q``:

    i = q + kp * (d // s) - (P - r) // s

so the live outputs equal the padded direct convolution (padding ``(P - r) // s``, dilation
``d // s``) of the input with the rounded reversed-tap pre-laid weight, followed by an exact
interleave that places the dense live outputs and writes +0 to every empty phase class.
"""
from __future__ import annotations

from math import prod

from bench.kernelbench.l1.conv.conv_standard import workload as standard
from bench.kernelbench.l1.conv.conv_transpose_common import prelayout
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage

INTERLEAVE_BLOCK = 256
AXES = ('d', 'h', 'w')


class LivePhase:
    """The live class of a one-group transposed geometry g whose dilations are multiples of its strides."""

    def __init__(self, g):
        if g.groups != 1 or not g.strided:
            raise ValueError('one group and a stride above one required')
        if any(d % s for d, s in zip(g.dilation, g.stride)):
            raise ValueError('every dilation must be a multiple of its stride (one live phase class)')
        self.g = g
        self.residue = tuple(P % s for P, s in zip(g.equivalent_padding, g.stride))
        self.count = tuple(len(range(r, o, s)) for r, o, s in zip(self.residue, g.out, g.stride))
        pad = tuple((P - r) // s for P, r, s in zip(g.equivalent_padding, self.residue, g.stride))
        dil = tuple(d // s for d, s in zip(g.dilation, g.stride))
        spatial, kernel = g.spatial, g.kernel
        if g.dims == 1:
            spatial, kernel, pad, dil = (1,) + spatial, (1,) + kernel, (0,) + pad, (1,) + dil
        self.dense = standard.Conv(g.rows, g.oc, g.ic, spatial, kernel, padding=pad, dilation=dil)
        if self.dense.out[-g.dims:] != self.count:
            raise ValueError(f'dense output {self.dense.out} differs from the live class {self.count}')

    def interleave_source(self) -> bytes:
        g, axes = self.g, AXES[3 - self.g.dims:]
        i = lambda value: f'arith.constant {value} : index'
        constants = [('zero', i(0)), ('one', i(1)), ('out_plane', i(g.out_plane)),
                     ('dense_plane', i(prod(self.count)))]
        for a, o in zip(axes[1:], g.out[1:]):
            constants.append((f'out_{a}', i(o)))
        for a, s, r, q in zip(axes, g.stride, self.residue, self.count):
            constants += [(f'stride_{a}', i(s)), (f'residue_{a}', i(r)), (f'live_{a}', i(q))]
        constants.append(('zero_float', 'arith.constant 0.0 : f32'))
        body = []
        op = lambda name, text: body.append(f'%{name} = {text}')
        op('row', 'arith.divui %i, %out_plane : index')
        op('position', 'arith.remui %i, %out_plane : index')
        rest = 'position'
        coordinate = {}
        for n, a in reversed(list(enumerate(axes))):
            if n == 0:
                coordinate[a] = rest
                break
            op(f'o_{a}', f'arith.remui %{rest}, %out_{a} : index')
            op(f'rest_{a}', f'arith.divui %{rest}, %out_{a} : index')
            coordinate[a] = f'o_{a}'
            rest = f'rest_{a}'
        live = None
        for a in axes:
            c = coordinate[a]
            op(f'm_{a}', f'arith.remui %{c}, %stride_{a} : index')
            op(f'in_{a}', f'arith.cmpi eq, %m_{a}, %residue_{a} : index')
            op(f'q_{a}', f'arith.divui %{c}, %stride_{a} : index')
            op(f'w_{a}', f'arith.remui %q_{a}, %live_{a} : index')
            if live is None:
                live = f'in_{a}'
            else:
                op(f'live_{a}_and', f'arith.andi %{live}, %in_{a} : i1')
                live = f'live_{a}_and'
        local = f'w_{axes[0]}'
        for a in axes[1:]:
            op(f'scaled_{a}', f'arith.muli %{local}, %live_{a} : index')
            op(f'local_{a}', f'arith.addi %scaled_{a}, %w_{a} : index')
            local = f'local_{a}'
        op('dense_row', 'arith.muli %row, %dense_plane : index')
        op('j', f'arith.addi %dense_row, %{local} : index')
        nd, no = g.rows * prod(self.count), g.outputs
        op('v', f'memref.load %dense[%j] : memref<{nd}xf32>')
        op('y', f'arith.select %{live}, %v, %zero_float : f32')
        body.append(f'memref.store %y, %output[%i] : memref<{no}xf32>')
        lines = [f'      %{n} = {t}' for n, t in constants]
        lines.append('      scf.for %i = %zero to %count step %one {')
        lines += [f'        {b}' for b in body]
        lines.append('      }')
        text = '\n'.join(lines)
        return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @interleave(%dense: memref<{nd}xf32>, %output: memref<{no}xf32>, %count: index) kernel {{
{text}
      gpu.return
    }}
  }}
}}
'''.encode()

    @property
    def interleave_site(self) -> int:
        return 4 + max(0, self.g.dims - 1) + 3 * self.g.dims + 1

    def interleave_contract(self) -> dict:
        g = self.g
        return {
            'schema': 'kcert.source-contract/v1',
            'scalars': [{'argument': 2, 'lower': 0, 'upper': g.outputs}],
            'buffers': [
                {'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                 'initialized': [{'start': ['view_offset', 0], 'length': ['constant', 4 * self.dense.outputs]}]},
                {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []},
            ],
            'separations': [[0, 1]],
        }


def pipeline_spec(g, *, conv_grid: int = 216, interleave_grid: int = 3456) -> PipelineSpec:
    """Build the 3-stage `PipelineSpec` (rounded weight prelayout -> TF32 MMA direct conv -> interleave)."""
    live = LivePhase(g)
    block = prelayout.PRELAYOUT_BLOCK
    w_stage = Stage(
        'weight',
        prelayout.source(g, True),
        prelayout.contract(g),
        ['w', 'prelaid'],
        [('loop.parallelize', [prelayout.ROUNDED_SITE], [min(65535, -(-g.weights // block)), block], [])],
    )
    c_stage = Stage(
        'conv',
        standard.source(live.dense),
        standard.contract(live.dense),
        ['x', 'prelaid', 'dense', ('scalar', 'rows')],
        [(standard.PASS, [], [conv_grid], [])],
        policy=standard.POLICY,
        producers=['caller', {'stage': 0}, None, None],
    )
    i_stage = Stage(
        'interleave',
        live.interleave_source(),
        live.interleave_contract(),
        ['dense', 'out', ('scalar', 'count')],
        [('loop.parallelize', [live.interleave_site], [min(65535, interleave_grid), INTERLEAVE_BLOCK], [])],
    )
    sp = PipelineSpec(
        [Allocation('x', g.inputs), Allocation('w', g.weights),
         Allocation('prelaid', g.weights), Allocation('dense', live.dense.outputs),
         Allocation('out', g.outputs)],
        [('rows', g.rows), ('count', g.outputs)],
        [w_stage, c_stage, i_stage],
    )
    sp.full = {'rows': g.rows, 'count': g.outputs}
    return sp
