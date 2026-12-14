"""Pinned standard (groups=1) convolutions, KernelBench L1 #50/#54/#55/#56/#59/#60/#62/#63/#66/#76/#80.

Each problem is generated as the TF32-faithful source of the Conv1d package (#359/#366),
generalized to its window. Row r = b*OC + oc reads weight row r mod OC in the original
[OC, IC, K...] layout and output position p in row-major order over the output dims.
Output (r, p) starts from +0 and applies IC*prod(K) single-rounding FP32 FMAs

    acc = fma(rna(w[oc, ic, k...]), rna(x[b, ic, o*s + k*d - pad ...]), acc)

with ic outermost and the kernel dims row-major inside (the weight's own order), where rna is
tf32-rna/v1 (NaN to 0x7fc00000, every other word to (bits + 0x1000) & 0xffffe000), spelled as
integer operations. A padded tap is skipped, as in #86: the load uses a coordinate wrapped
with remui into the plane, and `select(inside, fma, acc)` keeps the accumulator. With bias
(#50 only), the output is the single FP32 add sum + bias[oc]; bias is not rounded.

The input, weight (and bias) are runtime inputs in their original layouts; nothing is copied.
"""
from __future__ import annotations
import copy
import hashlib
import json
from math import prod
from pathlib import Path
import struct

ROOT = Path(__file__).resolve().parents[5]
PROBLEMS = Path(__file__).resolve().parent.parent
REVISION = '423217d9fda91e0c2d67e4a43bf62f96f6d104f1'
WEIGHT_SEED = 42  # KernelBench eval.set_seed(seed_num=42) before Model construction
GUARD = 4096
POISON = 0xA5
POLICY = 'a100-tf32-mma/v1'
PASS = 'contraction.tf32_mma'
CANONICAL_NAN = 0x7FC00000

VARIANTS = {
    50: dict(upstream='50_conv_standard_2D__square_input__square_kernel.py',
             upstream_sha256='86ecad0e77b2c9f81d6c171f1325e85f4f23ae9ad4410bbfd096fca62e84d673',
             module='nn.Conv2d(in_channels=3, out_channels=96, kernel_size=11, stride=4, padding=2) (dilation 1, groups 1, bias=True by default)',
             init_inputs=[1000], attribute='conv1',
             batch=256, ic=3, oc=96, spatial=(224, 224), kernel=(11, 11), stride=(4, 4), padding=(2, 2),
             dilation=(1, 1), bias=True),
    54: dict(upstream='54_conv_standard_3D__square_input__square_kernel.py',
             upstream_sha256='98b074edf89802ed79b9b99c37d94eb1d781ab46037614390046ebf92a1f2f0d',
             module='nn.Conv3d(3, 64, (3, 3, 3), stride=1, padding=0, dilation=1, groups=1, bias=False)',
             init_inputs=[3, 64, 3], attribute='conv3d',
             batch=16, ic=3, oc=64, spatial=(64, 64, 64), kernel=(3, 3, 3), stride=(1, 1, 1), padding=(0, 0, 0),
             dilation=(1, 1, 1), bias=False),
    55: dict(upstream='55_conv_standard_2D__asymmetric_input__square_kernel.py',
             upstream_sha256='47145a97c980da1d78d88da5b63d2c6aab9a4b172509f3b3663137865b9485ee',
             module='nn.Conv2d(64, 128, (3, 3), stride=1, padding=0, dilation=1, groups=1, bias=False)',
             init_inputs=[64, 128, 3], attribute='conv2d',
             batch=8, ic=64, oc=128, spatial=(512, 1024), kernel=(3, 3), stride=(1, 1), padding=(0, 0),
             dilation=(1, 1), bias=False),
    56: dict(upstream='56_conv_standard_2D__asymmetric_input__asymmetric_kernel.py',
             upstream_sha256='c04ef3c4088981e9d3547eed0a0620e8ede3d0af4bff935e4a3e7ba9ba9aa652',
             module='nn.Conv2d(64, 128, (5, 7), stride=(1, 1), padding=(0, 0), dilation=(1, 1), groups=1, bias=False)',
             init_inputs=[64, 128, (5, 7)], attribute='conv2d',
             batch=8, ic=64, oc=128, spatial=(512, 256), kernel=(5, 7), stride=(1, 1), padding=(0, 0),
             dilation=(1, 1), bias=False),
    59: dict(upstream='59_conv_standard_3D__asymmetric_input__square_kernel.py',
             upstream_sha256='fc6c48ace0b1c31d0eedd3c9ff5eca70dd5c84c0b50b9ce01a27eb8df51ca684',
             module='nn.Conv3d(3, 64, (3, 3, 1), stride=1, padding=0, dilation=1, groups=1, bias=False)',
             init_inputs=[3, 64, 3], attribute='conv3d',
             batch=16, ic=3, oc=64, spatial=(256, 256, 10), kernel=(3, 3, 1), stride=(1, 1, 1), padding=(0, 0, 0),
             dilation=(1, 1, 1), bias=False),
    60: dict(upstream='60_conv_standard_3D__square_input__asymmetric_kernel.py',
             upstream_sha256='3f7204c138ec6d09c25c38f39be1d5b7f43f4fa5270d68fe0323ad9b3149ffb9',
             module='nn.Conv3d(3, 64, (3, 5, 7), stride=1, padding=0, dilation=1, groups=1, bias=False)',
             init_inputs=[3, 64, (3, 5, 7)], attribute='conv3d',
             batch=16, ic=3, oc=64, spatial=(64, 64, 64), kernel=(3, 5, 7), stride=(1, 1, 1), padding=(0, 0, 0),
             dilation=(1, 1, 1), bias=False),
    62: dict(upstream='62_conv_standard_2D__square_input__asymmetric_kernel.py',
             upstream_sha256='033e91bf69225f07e61484d14450903e3d67e7cee1a119abd8b19d3e73a0c849',
             module='nn.Conv2d(32, 64, (5, 9), stride=1, padding=0, dilation=1, groups=1, bias=False)',
             init_inputs=[32, 64, (5, 9)], attribute='conv2d',
             batch=8, ic=32, oc=64, spatial=(512, 512), kernel=(5, 9), stride=(1, 1), padding=(0, 0),
             dilation=(1, 1), bias=False),
    63: dict(upstream='63_conv_standard_2D__square_input__square_kernel.py',
             upstream_sha256='18b1d4ea7b3a52714f3607268b8a38b7457b2adcce2dc918bcdbf33cc267b463',
             module='nn.Conv2d(16, 128, (3, 3), stride=1, padding=0, dilation=1, groups=1, bias=False)',
             init_inputs=[16, 128, 3], attribute='conv2d',
             batch=16, ic=16, oc=128, spatial=(1024, 1024), kernel=(3, 3), stride=(1, 1), padding=(0, 0),
             dilation=(1, 1), bias=False),
    66: dict(upstream='66_conv_standard_3D__asymmetric_input__asymmetric_kernel.py',
             upstream_sha256='649fc141b68b3cd3fa83cdd3dda9a0e02f0367eb0a8307fe7fbe8b5968a305eb',
             module='nn.Conv3d(3, 64, (3, 5, 7), stride=(1, 1, 1), padding=(0, 0, 0), dilation=(1, 1, 1), groups=1, bias=False)',
             init_inputs=[3, 64, (3, 5, 7)], attribute='conv3d',
             batch=8, ic=3, oc=64, spatial=(16, 128, 128), kernel=(3, 5, 7), stride=(1, 1, 1), padding=(0, 0, 0),
             dilation=(1, 1, 1), bias=False),
    76: dict(upstream='76_conv_standard_1D_dilated_strided__.py',
             upstream_sha256='83736e4c38632e0f72bcba6b3b74065b2dba668913e1b1161f9b5ad8b37e64e3',
             module='nn.Conv1d(64, 128, 3, stride=3, padding=0, dilation=4, groups=1, bias=False)',
             init_inputs=[64, 128, 3, 3, 4], attribute='conv1d',
             batch=64, ic=64, oc=128, spatial=(524280,), kernel=(3,), stride=(3,), padding=(0,),
             dilation=(4,), bias=False),
    80: dict(upstream='80_conv_standard_2D_square_input_asymmetric_kernel___dilated____padded__.py',
             upstream_sha256='4706128a7dfef02da3d2ebb72874eb81db833c6b6369b5413d40985e8ad0ea39',
             module='nn.Conv2d(32, 64, (5, 9), stride=1, padding=(2, 4), dilation=(2, 3), groups=1, bias=False)',
             init_inputs=[32, 64, (5, 9), 1, (2, 4), (2, 3)], attribute='conv2d',
             batch=8, ic=32, oc=64, spatial=(512, 512), kernel=(5, 9), stride=(1, 1), padding=(2, 4),
             dilation=(2, 3), bias=False),
}
ORDER = sorted(VARIANTS)


def package(problem):
    return PROBLEMS / f'conv_{problem}'


class Conv:
    """One convolution geometry; `rows` is the caller capacity (rows = batches * oc)."""

    def __init__(self, rows, oc, ic, spatial, kernel, stride=None, padding=None, dilation=None, bias=False):
        dims = len(spatial)
        self.rows, self.oc, self.ic, self.spatial, self.kernel = rows, oc, ic, tuple(spatial), tuple(kernel)
        self.stride = tuple(stride or (1,) * dims)
        self.padding = tuple(padding or (0,) * dims)
        self.dilation = tuple(dilation or (1,) * dims)
        self.bias = bias
        if not (len(self.kernel) == len(self.stride) == len(self.padding) == len(self.dilation) == dims) or dims < 1:
            raise ValueError('one kernel, stride, padding and dilation entry per spatial dim')
        if min(rows, oc, ic, *spatial, *kernel, *self.stride, *self.dilation) < 1 or rows % oc or min(self.padding) < 0:
            raise ValueError('positive capacities and complete batches required')
        self.out = tuple((s + 2 * p - d * (k - 1) - 1) // st + 1 for s, k, st, p, d in
                         zip(self.spatial, self.kernel, self.stride, self.padding, self.dilation))
        if min(self.out) < 1:
            raise ValueError('at least one complete window required')
        if any(p >= s for p, s in zip(self.padding, self.spatial)):
            raise ValueError('the remui wrap needs padding below the extent')
        self.dims = dims
        self.batches = rows // oc
        self.plane = prod(self.spatial)
        self.out_plane = prod(self.out)
        self.taps = prod(self.kernel)
        self.terms = ic * self.taps
        self.inputs = self.batches * ic * self.plane
        self.weights = oc * self.terms
        self.outputs = rows * self.out_plane
        self.padded = any(self.padding)

    @classmethod
    def original(cls, problem):
        v = VARIANTS[problem]
        return cls(v['batch'] * v['oc'], v['oc'], v['ic'], v['spatial'], v['kernel'], v['stride'], v['padding'],
                   v['dilation'], v['bias'])

    def key(self):
        return dict(rows=self.rows, out_channels=self.oc, in_channels=self.ic, spatial=list(self.spatial),
                    kernel=list(self.kernel), stride=list(self.stride), padding=list(self.padding),
                    dilation=list(self.dilation), bias=self.bias, output=list(self.out))

    # Argument order of the source kernel.
    @property
    def arguments(self):
        names = ['input', 'weight'] + (['bias'] if self.bias else []) + ['output', 'rows']
        return {name: index for index, name in enumerate(names)}

    def input_coordinates(self, batch, ic, position, tap):
        """Input coordinates of a term, or None for a padded (skipped) tap."""
        o, k = unravel(position, self.out), unravel(tap, self.kernel)
        coordinate = []
        for oi, ki, st, p, d, s in zip(o, k, self.stride, self.padding, self.dilation, self.spatial):
            c = oi * st + ki * d - p
            if not 0 <= c < s:
                return None
            coordinate.append(c)
        return batch * self.ic * self.plane + ic * self.plane + ravel(coordinate, self.spatial)


def unravel(index, shape):
    result = []
    for extent in reversed(shape):
        index, rest = divmod(index, extent)
        result.append(rest)
    return tuple(reversed(result))


def ravel(coordinate, shape):
    index = 0
    for c, extent in zip(coordinate, shape):
        index = index * extent + c
    return index


RNA = '''            %{v}b = arith.bitcast %{v} : f32 to i32
            %{v}m = arith.andi %{v}b, %magnitude : i32
            %{v}n = arith.cmpi ugt, %{v}m, %infinity : i32
            %{v}a = arith.addi %{v}b, %half : i32
            %{v}k = arith.andi %{v}a, %keep : i32
            %{v}s = arith.select %{v}n, %canonical, %{v}k : i32
            %{v}r = arith.bitcast %{v}s : i32 to f32
'''
AXES = 'dhw'


def source(g: Conv, rounded=True) -> bytes:
    """The TF32-faithful source (``rounded``) or its strict FP32 counterpart.

    With one spatial dim, unit stride and dilation, no padding and no bias, this is exactly the
    Conv1d TF32 source of #366 (the template contraction.tf32_mma accepts)."""
    axes = AXES[3 - g.dims:]
    i = lambda value: f'arith.constant {value} : index'
    constants = [('zero', i(0)), ('one', i(1)), ('out_channels', i(g.oc))]
    if g.dims == 1:
        constants.append(('length', i(g.plane)))
    else:
        constants.append(('plane', i(g.plane)))
    constants += [('batch_stride', i(g.ic * g.plane)), ('out_length', i(g.out_plane)), ('terms', i(g.terms))]
    if g.dims == 1:
        constants.append(('kernel_width', i(g.taps)))
    else:
        constants.append(('taps', i(g.taps)))
        for a, k in zip(axes[1:], g.kernel[1:]):
            constants.append((f'kernel_{a}', i(k)))
        for a, o in zip(axes[1:], g.out[1:]):
            constants.append((f'out_{a}', i(o)))
        for n, a in enumerate(axes[:-1]):
            constants.append((f'stride_{a}', i(prod(g.spatial[n + 1:]))))
    for a, st, d in zip(axes, g.stride, g.dilation):
        if st > 1:
            constants.append((f'step_{a}', i(st)))
        if d > 1:
            constants.append((f'dilation_{a}', i(d)))
    for a, p, s in zip(axes, g.padding, g.spatial):
        if p:
            constants += [(f'pad_{a}', i(p)), (f'limit_{a}', i(s + p - 1)), (f'extent_{a}', i(s)),
                          (f'shift_{a}', i(s - p))]
    constants.append(('zero_float', 'arith.constant 0.0 : f32'))
    if rounded:
        constants += [('magnitude', 'arith.constant 2147483647 : i32'), ('infinity', 'arith.constant 2139095040 : i32'),
                      ('half', 'arith.constant 4096 : i32'), ('keep', 'arith.constant -8192 : i32'),
                      ('canonical', 'arith.constant 2143289344 : i32')]
    body = []
    op = lambda result, text: body.append(f'            %{result} = {text}\n')
    width = '%length' if g.dims == 1 else '%plane'
    taps = '%kernel_width' if g.dims == 1 else '%taps'
    op('ic', f'arith.divui %t, {taps} : index')
    op('tap', f'arith.remui %t, {taps} : index')
    op('row', f'arith.muli %ic, {width} : index')
    # Kernel and output coordinates, innermost dim first.
    if g.dims == 1:
        k_names, o_names = ['tap'], ['position']
    else:
        k_names, o_names = [None] * g.dims, [None] * g.dims
        k_rest, o_rest = 'tap', 'position'
        for n in range(g.dims - 1, 0, -1):
            a = axes[n]
            op(f'k{a}', f'arith.remui %{k_rest}, %kernel_{a} : index')
            k_names[n] = f'k{a}'
            if n > 1:
                op(f'k{a}_rest', f'arith.divui %{k_rest}, %kernel_{a} : index')
                k_rest = f'k{a}_rest'
            else:
                op(f'k{axes[0]}', f'arith.divui %{k_rest}, %kernel_{a} : index')
                k_names[0] = f'k{axes[0]}'
        for n in range(g.dims - 1, 0, -1):
            a = axes[n]
            op(f'o{a}', f'arith.remui %{o_rest}, %out_{a} : index')
            o_names[n] = f'o{a}'
            if n > 1:
                op(f'o{a}_rest', f'arith.divui %{o_rest}, %out_{a} : index')
                o_rest = f'o{a}_rest'
            else:
                op(f'o{axes[0]}', f'arith.divui %{o_rest}, %out_{a} : index')
                o_names[0] = f'o{axes[0]}'
    inside = []
    coordinates = []
    for n, a in enumerate(axes):
        o, k = o_names[n], k_names[n]
        if g.stride[n] > 1:
            op(f'scaled_{a}', f'arith.muli %{o}, %step_{a} : index')
            o = f'scaled_{a}'
        if g.dilation[n] > 1:
            op(f'spread_{a}', f'arith.muli %{k}, %dilation_{a} : index')
            k = f'spread_{a}'
        name = 'column' if g.dims == 1 else f'padded_{a}' if g.padding[n] else f'c{a}'
        if g.padding[n] and g.dims == 1:
            name = 'padded'
        op(name, f'arith.addi %{o}, %{k} : index')
        if g.padding[n]:
            op(f'low_{a}', f'arith.cmpi uge, %{name}, %pad_{a} : index')
            op(f'high_{a}', f'arith.cmpi ule, %{name}, %limit_{a} : index')
            op(f'inside_{a}', f'arith.andi %low_{a}, %high_{a} : i1')
            inside.append(f'inside_{a}')
            op(f'shifted_{a}', f'arith.addi %{name}, %shift_{a} : index')
            wrapped = 'column' if g.dims == 1 else f'c{a}'
            op(wrapped, f'arith.remui %shifted_{a}, %extent_{a} : index')
            name = wrapped
        coordinates.append(name)
    while len(inside) > 1:
        name = 'inside' if len(inside) == 2 else f'inside_{len(inside)}'
        op(name, f'arith.andi %{inside[0]}, %{inside[1]} : i1')
        inside = [name] + inside[2:]
    if g.dims > 1:
        # Row-major spatial offset: c0*stride_0 + c1*stride_1 + ... + c_last.
        terms = []
        for n, a in enumerate(axes[:-1]):
            op(f'offset_{a}', f'arith.muli %{coordinates[n]}, %stride_{a} : index')
            terms.append(f'offset_{a}')
        terms.append(coordinates[-1])
        current = terms[0]
        for n, t in enumerate(terms[1:]):
            name = 'column' if n == len(terms) - 2 else f'partial_{n}'
            op(name, f'arith.addi %{current}, %{t} : index')
            current = name
    op('local', 'arith.addi %row, %column : index')
    op('address', 'arith.addi %base, %local : index')
    op('x', f'memref.load %input[%address] : memref<{g.inputs}xf32>')
    op('weight_index', 'arith.addi %weight_base, %t : index')
    op('w', f'memref.load %weight[%weight_index] : memref<{g.weights}xf32>')
    text = ''.join(body)
    if rounded:
        text += RNA.format(v='w') + RNA.format(v='x')
    operands = '%wr, %xr' if rounded else '%w, %x'
    if inside:
        text += f'            %product = math.fma {operands}, %acc : f32\n'
        text += f'            %next = arith.select %{inside[0]}, %product, %acc : f32\n'
    else:
        text += f'            %next = math.fma {operands}, %acc : f32\n'
    bias_parameter = f', %bias: memref<{g.oc}xf32>' if g.bias else ''
    if g.bias:
        tail = ('          %bias_value = memref.load %bias[%channel] : memref<{oc}xf32>\n'
                '          %biased = arith.addf %sum, %bias_value : f32\n'
                '          %out_index = arith.addi %out_base, %position : index\n'
                '          memref.store %biased, %output[%out_index] : memref<{outputs}xf32>\n').format(oc=g.oc, outputs=g.outputs)
    else:
        tail = ('          %out_index = arith.addi %out_base, %position : index\n'
                f'          memref.store %sum, %output[%out_index] : memref<{g.outputs}xf32>\n')
    root = ''.join(f'      %{name} = {value}\n' for name, value in constants)
    name = 'conv1d' if g.dims == 1 else f'conv{g.dims}d'
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}(%input: memref<{g.inputs}xf32>, %weight: memref<{g.weights}xf32>{bias_parameter}, %output: memref<{g.outputs}xf32>, %rows: index) kernel {{
{root}      scf.for %r = %zero to %rows step %one {{
        %batch = arith.divui %r, %out_channels : index
        %channel = arith.remui %r, %out_channels : index
        %base = arith.muli %batch, %batch_stride : index
        %weight_base = arith.muli %channel, %terms : index
        %out_base = arith.muli %r, %out_length : index
        scf.for %position = %zero to %out_length step %one {{
          %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {{
{text}            scf.yield %next : f32
          }}
{tail}        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def root_constants(g: Conv, rounded=True):
    """Number of root instructions before the row loop (the row loop's site index)."""
    text = source(g, rounded).decode()
    head = text.split('scf.for %r =')[0]
    return sum(1 for line in head.splitlines() if '= arith.constant' in line)


def contract(g: Conv):
    a = g.arguments

    def readable(argument, elements):
        return {"argument": argument, "alignment": 4, "readable": True, "writable": False,
                "initialized": [{"start": ["view_offset", argument], "length": ["constant", elements * 4]}]}
    buffers = [readable(a['input'], g.inputs), readable(a['weight'], g.weights)]
    if g.bias:
        buffers.append(readable(a['bias'], g.oc))
    buffers.append({"argument": a['output'], "alignment": 4, "readable": False, "writable": True, "initialized": []})
    return {"schema": "kcert.source-contract/v1",
            "scalars": [{"argument": a['rows'], "lower": 0, "upper": g.rows}],
            "buffers": buffers,
            "separations": [[a[n], a['output']] for n in ('input', 'weight', 'bias') if n in a]}


# The TF32 operand guard's own condition (#462): every input and weight word finite with |x| < 2^56.
PREMISE_POWER = 56


def premised_contract(g: Conv, power=PREMISE_POWER, split=False):
    """The v2 contract: the v1 contract plus the value premise on exactly the arguments the guard reads, and
    the operand-class premise the guard-free mma.sync kernel needs (#1026): no subnormal word ("no-subnormal"),
    or for the three-component split convolution, every word zero or at least 2^-103 ("split-normal")."""
    c = contract(g)
    c["schema"] = "kcert.source-contract/v2"
    c["values"] = [{"argument": g.arguments[name], "kind": "finite-magnitude", "format": "f32",
                    "magnitude_below_power": power} for name in ("input", "weight")]
    c["values"] += [{"argument": g.arguments[name], "kind": "split-normal" if split else "no-subnormal", "format": "f32"}
                    for name in ("input", "weight")]
    return c


def views(g: Conv):
    """(elements, readable) per buffer argument, in argument order."""
    result = [(g.inputs, True), (g.weights, True)]
    if g.bias:
        result.append((g.oc, True))
    return result + [(g.outputs, False)]


def witness(g: Conv):
    """Compact witness: zero active rows, poisoned output, 4096-byte guards (establishes satisfiability)."""
    w = {"arguments": [], "allocations": [], "windows": []}
    for identity, (elements, readable_) in enumerate(views(g)):
        size = elements * 4
        w["arguments"].append({"allocation": identity, "extent": elements})
        w["allocations"].append({"identity": identity, "base": (identity + 1) * 0x1000000000,
            "virtual_base": (identity + 1) * 0x1000000000, "size": size + GUARD, "live": True,
            "readable": readable_, "writable": not readable_,
            "buffer": {"kind": "segments", "segments": [
                {"size": size, "buffer": {"kind": "pattern", "bytes": [0 if readable_ else POISON]}},
                {"size": GUARD, "buffer": {"kind": "pattern", "bytes": [POISON]}}]}})
        w["windows"].extend({"identity": identity, "start": start, "count": 16} for start in (0, size))
    w["arguments"].append({"integer": 0})
    return w


def fixture(g: Conv, rounded=True):
    return source(g, rounded), contract(g), witness(g)


def small_caller(g: Conv, buffers, rows):
    """Dense small caller: explicit readable bytes, poisoned output and 4096-byte guards."""
    caller = copy.deepcopy(witness(g))
    caller.pop("windows", None)
    caller["arguments"][-1]["integer"] = rows
    readable_words = iter(buffers)
    for allocation, (elements, readable_) in zip(caller["allocations"], views(g)):
        allocation.pop("buffer")
        if readable_:
            words = next(readable_words)
            assert len(words) == elements
            allocation["bytes"] = list(struct.pack(f'<{elements}I', *words) + bytes([POISON]) * GUARD)
        else:
            allocation["bytes"] = [POISON] * allocation["size"]
    return caller


def small_shapes(problem):
    """Two small checked capacities with the problem's kernel, stride, padding, dilation and bias.

    Shape A: 2 batches x 2 output channels, 2 input channels, 2 outputs per spatial dim.
    Shape B: 2 batches x 3 output channels, 3 input channels, 2 outputs per dim except 3 on the innermost.
    Each spatial extent is the smallest giving that output count, plus stride-1 so the floor is exercised."""
    v = VARIANTS[problem]
    shapes = []
    for oc, ic, extra in ((2, 2, 0), (3, 3, 1)):
        spatial = []
        for n, (k, st, p, d) in enumerate(zip(v['kernel'], v['stride'], v['padding'], v['dilation'])):
            outs = 2 + (extra if n == len(v['kernel']) - 1 else 0)
            spatial.append(max(1, d * (k - 1) + 1 - 2 * p + st * (outs - 1) + (st - 1)))
        shapes.append(Conv(2 * oc, oc, ic, spatial, v['kernel'], v['stride'], v['padding'], v['dilation'], v['bias']))
    return shapes


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def save_package(problem):
    """Write the small checked fixture (shape A) of a problem into its package directory."""
    g = small_shapes(problem)[0]
    directory = package(problem)
    directory.mkdir(parents=True, exist_ok=True)
    text, c, w = fixture(g)
    (directory / 'source-tf32.mlir').write_bytes(text)
    for name, value in (('contract.json', c), ('witness.json', w)):
        (directory / name).write_text(json.dumps(value, indent=2) + '\n')
    return g


if __name__ == '__main__':
    for problem in ORDER:
        save_package(problem)
