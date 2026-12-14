"""Pinned transposed convolutions, KernelBench L1 #57/#58/#61/#64/#65/#68/#69/#70/#71/#72/#73/#74/#75/#77/#78/#79/#81.

Each problem is generated as the TF32-faithful source of the standard-convolution packages (#423,
bench/kernelbench/l1/conv/conv_standard/workload.py), written for the transposed relation in its
output-stationary (gather) form. Per spatial axis, with input extent L, kernel K, stride s,
padding p, output padding q and dilation d, the output extent is (L-1)*s - 2p + d*(K-1) + q + 1, and

    y[b, oc, o] = sum over ic in the group of oc, k' < K of  w[ic, oc mod OCg, K-1-k'] * x[b, ic, (o + k'*d - P)/s]

where P = d*(K-1) - p and a term is present only when o + k'*d - P is a non-negative multiple of s
below s*L. That is the direct convolution, over the stride-s zero-inserted input padded by P, of the
kernel flipped in every spatial dim with in and out channels exchanged. Row r = b*OC + oc and output
position p are as in #423. Output (r, p) starts from +0 and applies (IC/G)*prod(K) single-rounding
FP32 FMAs in source order, ic outer and the flipped taps k' row-major inside (the weight taps in
descending order):

    acc = fma(rna(w), rna(x), acc)

where rna is tf32-rna/v1 spelled as integer operations. An absent term is skipped as in #86: the
load uses a coordinate wrapped with remui into the plane, and `select(inside, fma, acc)` keeps the
accumulator. None of the 17 problems has a bias.

With stride 1 and one group, the source is the #423 padded direct-convolution source of the
equivalent convolution (padding P, dilation d) except for the weight address: the conv source reads
`channel*TERMS + t`, this one `channel*TAPS + ic*(OC*TAPS) + (TAPS-1-tap)`, with the flipped tap
spelled ((tap+1)*(TAPS-1)) mod TAPS (index subtraction has no bounded admission rule). A test checks this.

The input and weight are runtime inputs in their original layouts ([B, IC, L...] and
[IC, OC/G, K...]); nothing is copied.
"""
from __future__ import annotations
import hashlib
import json
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
PROBLEMS = Path(__file__).resolve().parent.parent
COMMON = Path(__file__).resolve().parent
REVISION = '423217d9fda91e0c2d67e4a43bf62f96f6d104f1'
WEIGHT_SEED = 42
POLICY = 'a100-tf32-mma/v1'
PASS = 'contraction.tf32_mma'

from bench.kernelbench.l1.conv.conv_standard import workload as standard  # noqa: E402
from bench.kernelbench.l1.conv.conv_standard.workload import (  # noqa: E402,F401
    GUARD, POISON, CANONICAL_NAN, RNA, AXES, unravel, ravel, digest)


def _v(upstream, sha, module, init_inputs, attribute, batch, ic, oc, spatial, kernel, stride=None, padding=None,
       output_padding=None, dilation=None, groups=1):
    dims = len(spatial)
    one = lambda value, default: tuple(value) if value is not None else (default,) * dims
    return dict(upstream=upstream, upstream_sha256=sha, module=module, init_inputs=init_inputs, attribute=attribute,
                batch=batch, ic=ic, oc=oc, spatial=tuple(spatial), kernel=tuple(kernel), stride=one(stride, 1),
                padding=one(padding, 0), output_padding=one(output_padding, 0), dilation=one(dilation, 1),
                groups=groups, bias=False)


VARIANTS = {
    57: _v('57_conv_transposed_2D__square_input__square_kernel.py',
           '9e84df45806e4fa36bef9b8ef98f255d86470ff81735e9ee98d2c721634fde52',
           'nn.ConvTranspose2d(64, 64, 3, stride=1, padding=0, output_padding=0, groups=1, bias=False)',
           [64, 64, 3], 'conv_transpose2d', 8, 64, 64, (1024, 1024), (3, 3)),
    58: _v('58_conv_transposed_3D__asymmetric_input__asymmetric_kernel.py',
           '1673075fe1a9d3fa00f625f0059011c9aa7aa864d8030311673dab91fb9b3564',
           'nn.ConvTranspose3d(32, 16, (3, 5, 7), stride=(1, 1, 1), padding=(0, 0, 0), output_padding=(0, 0, 0), groups=1, bias=False)',
           [32, 16, (3, 5, 7)], 'conv_transpose3d', 16, 32, 16, (16, 32, 64), (3, 5, 7)),
    61: _v('61_conv_transposed_3D__square_input__square_kernel.py',
           'e60fffd91a6a43eeefb5069f4dd0f2316c7114f5bd3ca5264723b5d0531e9c76',
           'nn.ConvTranspose3d(48, 48, (3, 3, 3), stride=1, padding=0, output_padding=0, groups=1, bias=False)',
           [48, 48, 3], 'conv_transpose3d', 8, 48, 48, (64, 64, 64), (3, 3, 3)),
    64: _v('64_conv_transposed_1D.py',
           '0ad1a7811c8916691ae516c366a1ac888b011cf5699dd8b2e2a569cbef697c75',
           'nn.ConvTranspose1d(128, 128, 3, stride=1, padding=0, output_padding=0, groups=1, bias=False)',
           [128, 128, 3], 'conv1d_transpose', 64, 128, 128, (65536,), (3,)),
    65: _v('65_conv_transposed_2D__square_input__asymmetric_kernel.py',
           '5a2f6a47e83931e2c3d1e78cff3f6793415f963308ba0c2eb5c1a27596c3cfde',
           'nn.ConvTranspose2d(64, 64, (3, 7), stride=1, padding=0, output_padding=0, groups=1, bias=False)',
           [64, 64, (3, 7)], 'conv_transpose2d', 8, 64, 64, (512, 512), (3, 7)),
    68: _v('68_conv_transposed_3D__square_input__asymmetric_kernel.py',
           'eb318ee386ec2d3581938f4099366a8872936949104eabe312ec325ffdc0abbc',
           'nn.ConvTranspose3d(32, 64, (3, 5, 5), stride=(1, 1, 1), padding=(0, 0, 0), output_padding=(0, 0, 0), groups=1, bias=False)',
           [32, 64, (3, 5, 5)], 'conv_transpose3d', 16, 32, 64, (64, 64, 64), (3, 5, 5)),
    69: _v('69_conv_transposed_2D__asymmetric_input__asymmetric_kernel.py',
           '6014891f7ba7a66ef05c012ab98e086b042fc10ec8a2d6af4f89b00f95861095',
           'nn.ConvTranspose2d(64, 128, (3, 5), stride=(1, 1), padding=(0, 0), output_padding=(0, 0), dilation=(1, 1), groups=1, bias=False)',
           [64, 128, (3, 5)], 'conv_transpose2d', 64, 64, 128, (128, 256), (3, 5)),
    70: _v('70_conv_transposed_3D__asymmetric_input__square_kernel.py',
           '8b56475485149dc43e7475f12434b687dbd9f05fa10738cf7595337aff7adff3',
           'nn.ConvTranspose3d(48, 24, (3, 3, 3), stride=1, padding=0, output_padding=0, dilation=1, groups=1, bias=False)',
           [48, 24, 3], 'conv_transpose3d', 8, 48, 24, (96, 96, 96), (3, 3, 3)),
    71: _v('71_conv_transposed_2D__asymmetric_input__square_kernel.py',
           '02bb0b2e7744eb4c7d6576e135400b03da21efa4b999cef2ab4e5a44f49fd295',
           'nn.ConvTranspose2d(32, 32, 3, stride=1, padding=0, output_padding=0, groups=1, bias=False)',
           [32, 32, 3], 'conv_transpose2d', 8, 32, 32, (512, 1024), (3, 3)),
    72: _v('72_conv_transposed_3D_asymmetric_input_asymmetric_kernel___strided_padded_grouped_.py',
           'e157db716a0915aa5ce7a23dc4c4b249e856cba1980cfd21c335630577382dc1',
           'nn.ConvTranspose3d(32, 32, (3, 5, 7), stride=(2, 2, 2), padding=(1, 2, 3), output_padding=(1, 1, 1), groups=4, bias=False)',
           [32, 32, (3, 5, 7), (2, 2, 2), (1, 2, 3), (1, 1, 1), 4], 'conv_transpose3d', 8, 32, 32, (12, 24, 48),
           (3, 5, 7), (2, 2, 2), (1, 2, 3), (1, 1, 1), None, 4),
    73: _v('73_conv_transposed_3D_asymmetric_input_square_kernel__strided_padded__grouped.py',
           '4622db3c59f819c43af8ac286c1e5b52d5464d0a502745688fe07c5cac087a9a',
           # get_init_inputs() = [32, 32, 3, 2, 1, 4] binds 4 to the unused output_padding parameter, so the
           # module keeps groups=1 (and output_padding 0); reference_settings.py checks the module.
           'nn.ConvTranspose3d(32, 32, (3, 3, 3), stride=2, padding=1, groups=1, bias=False) (output_padding 0; the init value 4 binds the unused output_padding parameter)',
           [32, 32, 3, 2, 1, 4], 'conv_transpose3d', 4, 32, 32, (32, 64, 128), (3, 3, 3), (2, 2, 2), (1, 1, 1),
           None, None, 1),
    74: _v('74_conv_transposed_1D_dilated.py',
           '25c5106ef9f520916e0d8e778aad984fc6e88008951f0c9458f90dec80976e5e',
           'nn.ConvTranspose1d(32, 64, 5, stride=1, padding=0, dilation=3, bias=False) (output_padding 0, groups 1)',
           [32, 64, 5, 1, 0, 3], 'conv1d_transpose', 32, 32, 64, (131072,), (5,), None, None, None, (3,)),
    75: _v('75_conv_transposed_2D_asymmetric_input_asymmetric_kernel_strided__grouped____padded____dilated__.py',
           '1926419776cf1be2030acb76de1e4a78d3cb8b8f172ffa74786bf3947a4c2bca',
           'nn.ConvTranspose2d(32, 64, (3, 5), stride=(2, 3), padding=(1, 2), dilation=(2, 1), groups=4, bias=False) (output_padding 0)',
           [32, 64, (3, 5), (2, 3), (1, 2), (2, 1), 4], 'conv_transpose2d', 16, 32, 64, (128, 256), (3, 5), (2, 3),
           (1, 2), None, (2, 1), 4),
    77: _v('77_conv_transposed_3D_square_input_square_kernel___padded____dilated____strided__.py',
           'a16f0026c2249c9f6e3a151fbf3b42db29dd17640a0ef9f001cbd1d09d5f9444',
           'nn.ConvTranspose3d(32, 64, (3, 3, 3), stride=2, padding=1, dilation=2, bias=False) (output_padding 0, groups 1)',
           [32, 64, 3, 2, 1, 2], 'conv_transpose3d', 16, 32, 64, (16, 32, 32), (3, 3, 3), (2, 2, 2), (1, 1, 1),
           None, (2, 2, 2)),
    78: _v('78_conv_transposed_2D_asymmetric_input_asymmetric_kernel___padded__.py',
           '0044003d489f732f5679fe7ea162d4a8a10a647503d097826b53fc3e255a8a51',
           'nn.ConvTranspose2d(32, 32, (3, 7), stride=(1, 1), padding=(1, 3), bias=False) (output_padding 0, dilation 1, groups 1)',
           [32, 32, (3, 7), (1, 1), (1, 3)], 'conv_transpose2d', 8, 32, 32, (512, 1024), (3, 7), (1, 1), (1, 3)),
    79: _v('79_conv_transposed_1D_asymmetric_input_square_kernel___padded____strided____dilated__.py',
           '9e1baebd13c14f9b6883023e6ca7881f8d95aa529f01b4c95e54ad713295cc89',
           'nn.ConvTranspose1d(32, 64, 3, stride=2, padding=1, dilation=2, bias=False) (output_padding 0, groups 1)',
           [32, 64, 3, 2, 1, 2], 'conv1d_transpose', 16, 32, 64, (131072,), (3,), (2,), (1,), None, (2,)),
    81: _v('81_conv_transposed_2D_asymmetric_input_square_kernel___dilated____padded____strided__.py',
           '8f292796522673552a00abd3f89843964ea9e60b06770c4554c9cba602c3499e',
           'nn.ConvTranspose2d(32, 64, 3, stride=5, padding=1, dilation=2, bias=False) (output_padding 0, groups 1)',
           [32, 64, 3, 5, 1, 2], 'conv_transpose2d', 16, 32, 64, (64, 128), (3, 3), (5, 5), (1, 1), None, (2, 2)),
}
ORDER = sorted(VARIANTS)


def package(problem):
    return PROBLEMS / f'conv_transpose_{problem}'


class ConvTranspose:
    """One transposed-convolution geometry; `rows` is the caller capacity (rows = batches * oc)."""

    def __init__(self, rows, oc, ic, spatial, kernel, stride=None, padding=None, output_padding=None, dilation=None,
                 groups=1):
        dims = len(spatial)
        self.rows, self.oc, self.ic, self.spatial, self.kernel = rows, oc, ic, tuple(spatial), tuple(kernel)
        self.stride = tuple(stride or (1,) * dims)
        self.padding = tuple(padding or (0,) * dims)
        self.output_padding = tuple(output_padding or (0,) * dims)
        self.dilation = tuple(dilation or (1,) * dims)
        self.groups = groups
        self.bias = False
        if not (len(self.kernel) == len(self.stride) == len(self.padding) == len(self.output_padding) ==
                len(self.dilation) == dims) or not 1 <= dims <= 3:
            raise ValueError('one kernel, stride, padding, output padding and dilation entry per spatial dim')
        if min(rows, oc, ic, groups, *spatial, *kernel, *self.stride, *self.dilation) < 1 or rows % oc:
            raise ValueError('positive capacities and complete batches required')
        if oc % groups or ic % groups:
            raise ValueError('channels divisible by groups')
        if min(self.padding) < 0 or min(self.output_padding) < 0:
            raise ValueError('non-negative padding')
        if any(q >= max(s, d) for q, s, d in zip(self.output_padding, self.stride, self.dilation)):
            raise ValueError('output padding below max(stride, dilation) (PyTorch rule)')
        # Low padding of the equivalent direct convolution over the zero-inserted input.
        self.equivalent_padding = tuple(d * (k - 1) - p for k, p, d in zip(self.kernel, self.padding, self.dilation))
        if min(self.equivalent_padding) < 0:
            raise ValueError('padding above d*(K-1) is not generated')
        self.out = tuple((s - 1) * st - 2 * p + d * (k - 1) + q + 1 for s, k, st, p, q, d in
                         zip(self.spatial, self.kernel, self.stride, self.padding, self.output_padding, self.dilation))
        if min(self.out) < 1:
            raise ValueError('at least one output per dim required')
        self.dims = dims
        self.batches = rows // oc
        self.ocg, self.icg = oc // groups, ic // groups
        self.plane = prod(self.spatial)
        self.out_plane = prod(self.out)
        self.taps = prod(self.kernel)
        self.terms = self.icg * self.taps
        self.inputs = self.batches * ic * self.plane
        self.weights = ic * self.ocg * self.taps
        self.outputs = rows * self.out_plane
        # The zero-inserted extent s*L and the multiple of it the remui wrap adds.
        self.dilated = tuple(st * s for st, s in zip(self.stride, self.spatial))
        self.shift = tuple(-(-P // e) * e - P if P else 0 for P, e in zip(self.equivalent_padding, self.dilated))

    @classmethod
    def original(cls, problem):
        v = VARIANTS[problem]
        return cls(v['batch'] * v['oc'], v['oc'], v['ic'], v['spatial'], v['kernel'], v['stride'], v['padding'],
                   v['output_padding'], v['dilation'], v['groups'])

    def key(self):
        return dict(rows=self.rows, out_channels=self.oc, in_channels=self.ic, spatial=list(self.spatial),
                    kernel=list(self.kernel), stride=list(self.stride), padding=list(self.padding),
                    output_padding=list(self.output_padding), dilation=list(self.dilation), groups=self.groups,
                    output=list(self.out))

    @property
    def arguments(self):
        return {'input': 0, 'weight': 1, 'output': 2, 'rows': 3}

    @property
    def strided(self):
        return max(self.stride) > 1

    def equivalent_conv(self):
        """The #423 direct convolution this geometry is, for stride 1 and one group (flipped weight aside)."""
        if self.strided or self.groups != 1 or any(self.output_padding):
            raise ValueError('only stride-1, one-group geometries are direct convolutions over the original input')
        return standard.Conv(self.rows, self.oc, self.ic, self.spatial, self.kernel, None, self.equivalent_padding,
                             self.dilation)

    def weight_index(self, channel, ic_local, tap):
        """Original-layout weight index of source term (ic_local, flipped tap) of output channel `channel`."""
        group, local = divmod(channel, self.ocg)
        ic = group * self.icg + ic_local
        return (ic * self.ocg + local) * self.taps + (self.taps - 1 - tap)


def source(g: ConvTranspose, rounded=True, grouped=None, *, explicit_phase=False) -> bytes:
    """The TF32-faithful source (``rounded``) or its strict FP32 counterpart.

    ``grouped`` selects the grouped row prefix; by default it is used only with more than one group. With
    ``grouped=True`` and one group the prefix computes group 0 for every channel, so the source has the same
    chain as the ungrouped one. With explicit_phase, retain the #453 phase checks even for unit stride.
    """
    axes = AXES[3 - g.dims:]
    i = lambda value: f'arith.constant {value} : index'
    grouped = (g.groups > 1 or explicit_phase) if grouped is None else bool(grouped)
    constants = [('zero', i(0)), ('one', i(1)), ('out_channels', i(g.oc))]
    constants.append(('length' if g.dims == 1 else 'plane', i(g.plane)))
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
    for a, d in zip(axes, g.dilation):
        if d > 1:
            constants.append((f'dilation_{a}', i(d)))
    for a, P, s, st, e, shift in zip(axes, g.equivalent_padding, g.spatial, g.stride, g.dilated, g.shift):
        if st == 1 and not explicit_phase:
            if P:
                constants += [(f'pad_{a}', i(P)), (f'limit_{a}', i(s + P - 1)), (f'extent_{a}', i(s)),
                              (f'shift_{a}', i(shift))]
        else:
            constants += [(f'pad_{a}', i(P)), (f'limit_{a}', i(P + st * (s - 1))), (f'extent_{a}', i(e)),
                          (f'shift_{a}', i(shift)), (f'step_{a}', i(st))]
    constants += [('last_tap', i(g.taps - 1)), ('weight_stride', i(g.ocg * g.taps))]
    if grouped:
        constants += [('group_channels', i(g.ocg)), ('group_stride', i(g.icg * g.plane)),
                      ('group_weights', i(g.icg * g.ocg * g.taps))]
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
    inside, coordinates = [], []
    for n, a in enumerate(axes):
        o, k = o_names[n], k_names[n]
        if g.dilation[n] > 1:
            op(f'spread_{a}', f'arith.muli %{k}, %dilation_{a} : index')
            k = f'spread_{a}'
        padded = g.equivalent_padding[n] > 0 or g.stride[n] > 1 or explicit_phase
        name = ('padded' if g.dims == 1 else f'padded_{a}') if padded else ('column' if g.dims == 1 else f'c{a}')
        op(name, f'arith.addi %{o}, %{k} : index')
        if padded:
            op(f'low_{a}', f'arith.cmpi uge, %{name}, %pad_{a} : index')
            op(f'high_{a}', f'arith.cmpi ule, %{name}, %limit_{a} : index')
            op(f'inside_{a}', f'arith.andi %low_{a}, %high_{a} : i1')
            inside.append(f'inside_{a}')
            op(f'shifted_{a}', f'arith.addi %{name}, %shift_{a} : index')
            target = ('column' if g.dims == 1 else f'c{a}') if g.stride[n] == 1 and not explicit_phase else f'dilated_{a}'
            op(target, f'arith.remui %shifted_{a}, %extent_{a} : index')
            name = target
            if g.stride[n] > 1 or explicit_phase:
                # The zero-inserted coordinate is present only on a multiple of the stride.
                op(f'phase_{a}', f'arith.remui %{name}, %step_{a} : index')
                op(f'aligned_{a}', f'arith.cmpi eq, %phase_{a}, %zero : index')
                inside.append(f'aligned_{a}')
                name = 'column' if g.dims == 1 else f'c{a}'
                op(name, f'arith.divui %dilated_{a}, %step_{a} : index')
        coordinates.append(name)
    while len(inside) > 1:
        name = 'inside' if len(inside) == 2 else f'inside_{len(inside)}'
        op(name, f'arith.andi %{inside[0]}, %{inside[1]} : i1')
        inside = [name] + inside[2:]
    if g.dims > 1:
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
    # Transposed weight [IC, OC/G, K...]: row ic*(OC/G*TAPS), the flipped tap TAPS-1-tap.
    op('weight_row', 'arith.muli %ic, %weight_stride : index')
    # TAPS-1-tap without subtraction (the bounded index rules have none): ((tap+1)*(TAPS-1)) mod TAPS.
    op('tap_next', 'arith.addi %tap, %one : index')
    op('flip_product', 'arith.muli %tap_next, %last_tap : index')
    op('flipped', f'arith.remui %flip_product, {taps} : index')
    op('weight_local', 'arith.addi %weight_row, %flipped : index')
    op('weight_index', 'arith.addi %weight_base, %weight_local : index')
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
    if grouped:
        row = ('        %batch = arith.divui %r, %out_channels : index\n'
               '        %channel = arith.remui %r, %out_channels : index\n'
               '        %group = arith.divui %channel, %group_channels : index\n'
               '        %group_local = arith.remui %channel, %group_channels : index\n'
               '        %batch_base = arith.muli %batch, %batch_stride : index\n'
               '        %group_base = arith.muli %group, %group_stride : index\n'
               '        %base = arith.addi %batch_base, %group_base : index\n'
               '        %group_weight = arith.muli %group, %group_weights : index\n'
               '        %local_weight = arith.muli %group_local, %taps : index\n'
               '        %weight_base = arith.addi %group_weight, %local_weight : index\n'
               '        %out_base = arith.muli %r, %out_length : index\n')
        row = row.replace('%taps', taps)
    else:
        row = ('        %batch = arith.divui %r, %out_channels : index\n'
               '        %channel = arith.remui %r, %out_channels : index\n'
               '        %base = arith.muli %batch, %batch_stride : index\n'
               f'        %weight_base = arith.muli %channel, {taps} : index\n'
               '        %out_base = arith.muli %r, %out_length : index\n')
    tail = ('          %out_index = arith.addi %out_base, %position : index\n'
            f'          memref.store %sum, %output[%out_index] : memref<{g.outputs}xf32>\n')
    root = ''.join(f'      %{name} = {value}\n' for name, value in constants)
    name = f'conv_transpose{g.dims}d'
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}(%input: memref<{g.inputs}xf32>, %weight: memref<{g.weights}xf32>, %output: memref<{g.outputs}xf32>, %rows: index) kernel {{
{root}      scf.for %r = %zero to %rows step %one {{
{row}        scf.for %position = %zero to %out_length step %one {{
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


def root_constants(g: ConvTranspose, rounded=True):
    head = source(g, rounded).decode().split('scf.for %r =')[0]
    return sum(1 for line in head.splitlines() if '= arith.constant' in line)


# The contract, witness and small callers depend only on the buffer sizes and the argument order,
# which are those of the bias-free standard-convolution packages.
def contract(g: ConvTranspose):
    return standard.contract(g)


def witness(g: ConvTranspose):
    return standard.witness(g)


def small_caller(g: ConvTranspose, buffers, rows):
    return standard.small_caller(g, buffers, rows)


def fixture(g: ConvTranspose, rounded=True):
    return source(g, rounded), contract(g), witness(g)


# Modeled-execution budget of the CPU checks: (active rows summed over 0, 1, capacity-1, capacity) x
# outputs per row x terms, per value family. The rational oracle and the modeled source take a few
# milliseconds per term, so larger capacities are reduced (see small_shapes) and check fewer families.
MODEL_TERMS_BUDGET = 150_000


def model_terms(g, rows_set=None):
    rows_set = rows_set if rows_set is not None else {0, 1, g.rows - 1, g.rows}
    return sum(rows_set) * g.out_plane * g.terms


def small_shapes(problem):
    """Two small checked capacities with the problem's kernel, stride, padding, output padding, dilation and groups.

    Shape A: 2 batches, one in and one out channel per group (2 and 2 channels when the problem has one
    group), 2 inputs per spatial dim. Shape B: 2 batches, two in and two out channels per group (3 and 3
    channels when the problem has one group), 2 inputs per dim except 3 on the innermost.
    A transposed convolution's output is at least d*(K-1)+1-2p per dim whatever the input, so when shape A
    exceeds MODEL_TERMS_BUDGET with three families, the stride-1 dims other than the innermost get 1 input instead of 2."""
    v = VARIANTS[problem]
    groups = v['groups']

    def shapes(reduced):
        result = []
        for per_group, extra in ((1, 0), (2, 1)):
            if groups == 1:
                oc = ic = 2 if per_group == 1 else 3
            else:
                oc = ic = groups * per_group
            dims = len(v['kernel'])
            spatial = [(1 if reduced and v['stride'][n] == 1 and n < dims - 1 else 2) + (extra if n == dims - 1 else 0)
                       for n in range(dims)]
            result.append(ConvTranspose(2 * oc, oc, ic, spatial, v['kernel'], v['stride'], v['padding'],
                                        v['output_padding'], v['dilation'], groups))
        return result
    full = shapes(False)
    return full if 3 * model_terms(full[0]) <= MODEL_TERMS_BUDGET else shapes(True)


def check_plan(g):
    """(value families, active-row counts) of the CPU checks of one capacity, within the budget.

    All 13 families at 0, 1, capacity-1 and capacity rows; else the three smoke families (uniform,
    quiet NaN, TF32 ties) at those rows; else the smoke families at 0, 1 and capacity rows (up to 4x
    the budget); else None: the capacity is beyond the CPU check budget and is not run."""
    rows = sorted({0, 1, g.rows - 1, g.rows})
    if 13 * model_terms(g) <= MODEL_TERMS_BUDGET:
        return 'all', rows
    if 3 * model_terms(g) <= MODEL_TERMS_BUDGET:
        return 'smoke', rows
    rows = sorted({0, 1, g.rows})
    if 3 * model_terms(g, set(rows)) <= 4 * MODEL_TERMS_BUDGET:
        return 'smoke', rows
    return None


def save_package(problem):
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
