"""GPU sources for the stages of a Level 3 construction record (DESIGN.md, "GPU sources are written along the sweep").

`lower(node, values, stage)` returns a `Kernel` for one stage: a source in the plain form the mapping and
contraction passes accept, its contract and witness, the baseline schedule, and the argument list in the
source's order. Buffer arguments name a storage of the record and an element offset (the runner passes the
storage's device address plus the offset); integer arguments are literals.

The arithmetic of each source is the construction kernel's: the same Binary32 operations in the same order, so a
source that addresses the right words publishes the same words. The model comparison against eager checks the
addressing (DESIGN.md, "Trusted base, checked on the GPU").

Families are added when the first model that needs them is reached. `Unsupported` names the operation and the
reason, so the sweep knows which generator to write next.
"""
from __future__ import annotations

import copy
from dataclasses import dataclass, field
import hashlib
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.gemm.gemm_epilogue.workload import EpilogueShape, PASS as GEMM_EPILOGUE_PASS  # noqa: E402

GEMM_TILE = (128, 128, 16, 32, 64, 4, 2)      # the Level 2 GEMM default (kernelbench_l2_gemm/problems.py)
BLOCK = 256


class Unsupported(ValueError):
    def __init__(self, operation, reason):
        super().__init__(f'{operation}: {reason}')
        self.operation, self.reason = operation, reason


# Input-range precondition of the TF32 kernels (study/compiler_requests/tf32-input-precondition, user decision
# 2026-11-18): every readable f32 buffer of a stage in the TF32 policy is declared, in a kcert.source-contract/v2
# value premise, finite with |x| < 2^54. The premised selection then prints the guard-free tensor-core kernels (no
# block vote, no exact fallback), and their theorems hold for callers in that range; a caller outside it has no
# guarantee. KCERT_TF32_PREMISE=0 keeps the v1 contracts (guarded kernels, chains of at most 16384).
import os  # noqa: E402
import re  # noqa: E402
TF32_PREMISE = os.environ.get('KCERT_TF32_PREMISE', '1') == '1'
TF32_PREMISE_POWER = 54
# The declared per-stage value premise also says no-subnormal (zero or normal words; maintainer decision
# 2026-11-29, #1404): since #1116 (a023a78d1) the premised selection of contraction.tf32_mma_gemm(_epilogue) needs
# it, and without it those stages print the guarded kernels. Every readable f32 buffer of a TF32 stage is declared
# (|x| < 2^54, no-subnormal), as the L1/L2 TF32-on runners' --premise 54 contracts do. Intermediate activations
# are declared, not proved: beam.py's confirmation checks the words every premised stage reads, on the confirmed
# seeds, and fails on a violation (premise_check.py); proving the discharge for intermediates (as #1356 did for the
# L2 sigmoid) is future work. KCERT_TF32_NO_SUBNORMAL=0 keeps the magnitude premise alone (the records before
# 2026-11-29).
TF32_NO_SUBNORMAL = os.environ.get('KCERT_TF32_NO_SUBNORMAL', '1') == '1'


def f32_memref_arguments(source: bytes):
    """Positions of the f32 memref parameters of the source's gpu.func, in argument order."""
    text = source.decode()
    start = text.find('gpu.func @')
    if start < 0:
        return set()
    header = text[text.index('(', start) + 1:]
    depth, end = 1, 0
    for end, ch in enumerate(header):
        depth += {'(': 1, ')': -1}.get(ch, 0)
        if depth == 0:
            break
    params = re.split(r',\s*(?=%)', header[:end])
    return {i for i, p in enumerate(params) if re.search(r':\s*memref<[^>]*xf32>', p)}


def tf32_premised(contract: dict, source: bytes, policy: str):
    if policy != 'a100-tf32-mma/v1' or not TF32_PREMISE or contract.get('schema') != 'kcert.source-contract/v1':
        return contract
    floats = f32_memref_arguments(source)
    readable = sorted(b['argument'] for b in contract.get('buffers', []) if b.get('readable') and b['argument'] in floats)
    if not readable:
        return contract
    premised = dict(contract, schema='kcert.source-contract/v2')
    premised['values'] = [{'argument': a, 'kind': 'finite-magnitude', 'format': 'f32',
                           'magnitude_below_power': TF32_PREMISE_POWER} for a in readable]
    if TF32_NO_SUBNORMAL:
        premised['values'] += [{'argument': a, 'kind': 'no-subnormal', 'format': 'f32'} for a in readable]
    return premised


@dataclass
class Kernel:
    family: str
    source: bytes
    contract: dict
    witness: dict
    steps: list                                    # [(pass, sites, integers, strings)]
    arguments: list                                # [('buffer', storage, element offset) | ('integer', value)]
    policy: str = 'exact'
    notes: dict = field(default_factory=dict)
    # The emission guard (#1489): byte strings the kernel's native emission must contain, or runner.Build refuses
    # the build (EmissionRefused) before anything is built or taken from the cache. A pass the core admits but
    # prints as another schedule (conv_wgmma's generic kcert.wgmma_split fallback) then fails its group instead of
    # being timed as the kernel the plan names.
    emission_requires: tuple = ()
    # False (#1489): the declared TF32 value premise (tf32_premised) is not sent in the compiler contract, which stays
    # the v1 one, as the stage's L2 study requests it; it is declared to the confirmation-time check only
    # (premise_values, read by premise_check.premised_views with the contract's own premises). For a stage whose
    # guard-free form is selected by its request rather than by the contract (conv_wgmma's 'conv-premised').
    premise_in_contract: bool = True
    premise_values: list = field(default_factory=list)

    def __post_init__(self):
        premised = tf32_premised(self.contract, self.source, self.policy)
        if self.premise_in_contract:
            self.contract = premised
        elif premised is not self.contract:
            self.premise_values = copy.deepcopy(premised['values'])

    def signature(self):
        """What the stage is, independent of where it sits: family and shape notes (the recipe log's key)."""
        return json.dumps([self.family, self.notes], sort_keys=True)

    def key(self):
        """Identity of the build: source, contract, witness, schedule and policy (not the storages bound)."""
        return hashlib.sha256(json.dumps([self.source.decode(), self.contract, self.witness, self.steps, self.policy],
                                         sort_keys=True).encode()).hexdigest()


def check_alignment(kernel, index, address, width):
    """The caller-contract alignment of buffer argument `index` against its resident address (#1502): a contract
    that declares more than the element width (family_bn's 'aligned' strided4 partials) is assumed in the native
    prologue (contract-facts), so the launch must establish it. Raises before any launch is prepared."""
    for buffer in kernel.contract.get('buffers', []):
        if buffer['argument'] == index and buffer['alignment'] > width and address % buffer['alignment']:
            raise AssertionError(f"{kernel.family}: argument {index} at {address:#x} is not "
                                 f"{buffer['alignment']}-byte aligned (contract)")


def contiguous(shape, stride):
    pitch = 1
    for size, step in reversed(list(zip(shape, stride))):
        if size > 1 and step != pitch:
            return False
        pitch *= size
    return True


def dense(shape, stride):
    """A view whose words are exactly the span [offset, offset + prod(shape)) in some order of its dimensions (a
    permutation of a contiguous tensor, e.g. attention heads split off a [S, B, H*D] projection)."""
    pitch = 1
    for step, size in sorted((st, sz) for sz, st in zip(shape, stride) if sz > 1):
        if step != pitch:
            return False
        pitch *= size
    return True


def transposed(shape, stride):
    """A 2D view whose transpose is contiguous (a `t()` of a row-major matrix)."""
    return len(shape) == 2 and contiguous(shape[::-1], stride[::-1])


def root_loop_site(source):
    """The path [i] of the first root-level `scf.for` of a kernel source (6-space indentation, as every generator
    here writes): the number of root operations before it."""
    lines = source.decode() if isinstance(source, bytes) else source
    body = lines.split(' kernel', 1)[1].split('{\n', 1)[1] if 'attributes' not in lines.split(' kernel', 1)[1].split('\n', 1)[0] \
        else lines.split(' kernel', 1)[1].split('} {\n', 1)[1]
    count = 0
    for line in body.splitlines():
        if not line.startswith('      ') or line.startswith('       '):
            continue
        text = line.strip()
        if text.startswith('scf.for'):
            return count
        if text.startswith('%'):
            count += 1
    raise ValueError('no root loop')


def witness(buffers, integers, guard=16):
    """A representative caller: one allocation per buffer argument (`(bytes, written)`), then the integers."""
    allocations, arguments = [], []
    for i, (size, written) in enumerate(buffers):
        allocations.append({'identity': i, 'base': (i + 1) << 36, 'virtual_base': (i + 1) << 36, 'size': size + guard,
                            'live': True, 'readable': True, 'writable': written,
                            'buffer': {'kind': 'segments', 'segments': [
                                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': [0x30 + i]}},
                                {'size': guard, 'buffer': {'kind': 'pattern', 'bytes': [0xA5]}}]}})
        arguments.append({'allocation': i})
    return {'arguments': arguments + [{'integer': v} for v in integers], 'allocations': allocations}


def tensor(values, argument):
    if not isinstance(argument, dict) or 'tensor' not in argument:
        raise Unsupported('argument', f'expected a tensor, got {argument!r}')
    return values[argument['tensor']]


def require_f32(operation, *views):
    for v in views:
        if v['dtype'] != 'torch.float32':
            raise Unsupported(operation, f"dtype {v['dtype']}")


# ---------------------------------------------------------------- addmm: ordered FP32 GEMM with a bias epilogue

def addmm(node, values):
    operation = node['op']
    bias, a, b = (tensor(values, x) for x in node['args'][:3])
    out = values[node['outputs']['tensor']]
    require_f32(operation, bias, a, b, out)
    if node['kwargs'].get('beta', 1) != 1 or node['kwargs'].get('alpha', 1) != 1 or len(node['args']) > 3:
        raise Unsupported(operation, 'alpha/beta other than 1')
    if len(a['shape']) != 2:
        raise Unsupported(operation, f"mat1 layout {a['shape']} {a['stride']}")
    m, k = a['shape']
    # row-major A, or rows `pitch` words apart (an RNN's x[:, t] of a batch-first input: [10, 128] / [65536, 1])
    if contiguous(a['shape'], a['stride']):
        a_pitch = k
    elif a['stride'][1] == 1 and a['stride'][0] > k:
        a_pitch = a['stride'][0]
    else:
        raise Unsupported(operation, f"mat1 layout {a['shape']} {a['stride']}")
    n = b['shape'][1]
    if b['shape'] != [k, n]:
        raise Unsupported(operation, 'mat2 shape')
    if transposed(b['shape'], b['stride']):
        b_transposed = True                         # B stored as [N, K] row-major: a Linear weight
    elif contiguous(b['shape'], b['stride']):
        b_transposed = False
    else:
        raise Unsupported(operation, f"mat2 layout {b['stride']}")
    if out['shape'] != [m, n] or not contiguous(out['shape'], out['stride']):
        raise Unsupported(operation, 'output layout')
    # The bias broadcasts by column: [N] with stride 1, or [1, N].
    if math.prod(bias['shape']) != n or (bias['shape'][-1] == n and bias['stride'][-1] != 1):
        raise Unsupported(operation, f"bias layout {bias['shape']} {bias['stride']}")
    shape = EpilogueShape(m, n, k, 'l3_addmm', views=(('bias', 'column'),),
                          steps=(('load', 'b', 'bias', 'column'), ('add', 'v', 'dot', 'b')), b_transposed=b_transposed)
    source, contract, sizes = pitched(shape, a_pitch)
    notes = {'m': m, 'n': n, 'k': k, 'b_transposed': b_transposed}
    if a_pitch != k:
        notes['a_pitch'] = a_pitch
    return Kernel(
        family='gemm', source=source, contract=contract,
        witness=witness([(sizes[0], False), (sizes[1], False), (sizes[2], True), (sizes[3], False)], [m, n, k]),
        steps=[(GEMM_EPILOGUE_PASS, [], list(GEMM_TILE), [])],
        arguments=[('buffer', a['storage'], a['storage_offset']), ('buffer', b['storage'], b['storage_offset']),
                   ('buffer', out['storage'], out['storage_offset']), ('buffer', bias['storage'], bias['storage_offset']),
                   ('integer', m), ('integer', n), ('integer', k)],
        notes=notes)


def pitched(shape, a_pitch):
    """(source, contract, byte sizes) of an EpilogueShape whose A rows are `a_pitch` words apart. The ordered
    GEMM template takes A's row pitch as its own root constant (GemmSourceTemplate.v: gmd_pitch, separate from the
    caller's K), so the source is the row-major one with `%k = pitch` and A's view (m - 1) * pitch + K words."""
    source, contract, sizes = shape.source(), shape.contract(), shape.sizes
    m, k = shape.m, shape.k
    if a_pitch == k:
        return source, contract, sizes
    words, wide = m * k, (m - 1) * a_pitch + k
    text = source.decode()
    for old, new in ((f'%k = arith.constant {k} : index', f'%k = arith.constant {a_pitch} : index'),
                     (f'%a: memref<{words}xf32>', f'%a: memref<{wide}xf32>'),
                     (f'memref.load %a[%a_index] : memref<{words}xf32>', f'memref.load %a[%a_index] : memref<{wide}xf32>')):
        if text.count(old) != 1:
            raise Unsupported('addmm', 'unexpected GEMM source form for a pitched A')
        text = text.replace(old, new)
    sizes = (4 * wide,) + tuple(sizes[1:])
    contract = json.loads(json.dumps(contract))
    contract['buffers'][0]['initialized'] = [{'start': ['view_offset', 0], 'length': ['constant', 4 * wide]}]
    return text.encode(), contract, sizes


# ---------------------------------------------------------------- elementwise: one flat parallel loop

# The construction kernel's FP32 body per element, as (name, MLIR lines over %x giving %r); constants are listed.
def f32(value):
    import struct
    return struct.unpack('<I', struct.pack('<f', value))[0]


EXP = 'math.exp {e} {{kcert.arithmetic = "fp32-exp-approx/v1"}} : f32'
LOG = 'math.log {e} {{kcert.arithmetic = "fp32-log-approx/v1"}} : f32'
ERF = 'math.erf {e} {{kcert.arithmetic = "fp32-erf-approx/v1"}} : f32'


def unary_body(kind, args):
    """(lines over %x0 ending in %r, {constant name: FP32 word}) with the construction kernels' operations."""
    if kind == 'relu':
        return ['%r_p = arith.cmpf ole, %x0, %f0 : f32', '%r = arith.select %r_p, %f0, %x0 : f32'], {'%f0': 0}
    if kind == 'hardtanh':
        lo, hi = (float(a) for a in (args or (-1.0, 1.0)))
        return (['%h_p = arith.cmpf ole, %x0, %flo : f32', '%h_l = arith.select %h_p, %flo, %x0 : f32',
                 '%h_q = arith.cmpf ole, %fhi, %h_l : f32', '%r = arith.select %h_q, %fhi, %h_l : f32'],
                {'%flo': f32(lo), '%fhi': f32(hi)})
    if kind == 'sigmoid':
        return (['%s_n = arith.cmpf ogt, %f0, %x0 : f32', '%s_m = arith.mulf %x0, %fm1 : f32',
                 '%s_t = arith.select %s_n, %x0, %s_m : f32', '%s_e = ' + EXP.format(e='%s_t'),
                 '%s_d = arith.addf %f1, %s_e : f32', '%s_u = arith.select %s_n, %s_e, %f1 : f32',
                 '%r = arith.divf %s_u, %s_d : f32'], {'%f0': 0, '%f1': f32(1.0), '%fm1': f32(-1.0)})
    if kind == 'silu':
        sigmoid, constants = unary_body('sigmoid', None)
        return (sigmoid[:-1] + [sigmoid[-1].replace('%r =', '%sigmoid ='),
                                '%r = arith.mulf %x0, %sigmoid : f32'], constants)
    if kind == 'tanh':
        return (['%t_n = arith.cmpf ogt, %f0, %x0 : f32', '%t_d = arith.mulf %x0, %f2 : f32',
                 '%t_m = arith.mulf %x0, %fm2 : f32', '%t_t = arith.select %t_n, %t_d, %t_m : f32',
                 '%t_e = ' + EXP.format(e='%t_t'), '%t_a = arith.subf %f1, %t_e : f32',
                 '%t_b = arith.addf %f1, %t_e : f32', '%t_q = arith.divf %t_a, %t_b : f32',
                 '%t_f = arith.mulf %t_q, %fm1 : f32', '%r = arith.select %t_n, %t_f, %t_q : f32'],
                {'%f0': 0, '%f1': f32(1.0), '%f2': f32(2.0), '%fm2': f32(-2.0), '%fm1': f32(-1.0)})
    if kind == 'cube':
        # pow(x, 3.0): the construction kernel's (x * x) * x (#44's NewGELU; kernelbench_new_gelu's x^3 term)
        return ['%p_s = arith.mulf %x0, %x0 : f32', '%r = arith.mulf %p_s, %x0 : f32'], {}
    if kind == 'log':
        return ['%r = ' + LOG.format(e='%x0')], {}
    if kind == 'exp':
        return ['%r = ' + EXP.format(e='%x0')], {}
    if kind == 'clamp_min':
        # clamp_min(x, c): the construction's select(x <= c, c, x) (NaN stays x)
        (lo,) = (float(a) for a in args)
        return ['%m_p = arith.cmpf ole, %x0, %fmin : f32', '%r = arith.select %m_p, %fmin, %x0 : f32'], {'%fmin': f32(lo)}
    if kind == 'gelu':
        # exact GELU, the construction kernel's: x * 0.5 * (1 + erf(x * (1/sqrt 2))) as (x*0.5) * (1 + erf(z))
        return (['%g_z = arith.mulf %x0, %fs : f32', '%g_e = ' + ERF.format(e='%g_z'),
                 '%g_h = arith.mulf %x0, %fh : f32', '%g_w = arith.addf %f1, %g_e : f32',
                 '%r = arith.mulf %g_h, %g_w : f32'],
                {'%fs': 0x3F3504F3, '%fh': f32(0.5), '%f1': f32(1.0)})
    raise Unsupported(kind, 'no elementwise body')


# By ATen name: unary ops (body kind), binary ops (FP32 operation), copies.
UNARY_OPS = {'aten.silu.default': 'silu', 'aten.silu_.default': 'silu', 'aten.relu.default': 'relu', 'aten.relu_.default': 'relu', 'aten.hardtanh.default': 'hardtanh',
             'aten.hardtanh_.default': 'hardtanh', 'aten.sigmoid.default': 'sigmoid', 'aten.sigmoid_.default': 'sigmoid',
             'aten.tanh.default': 'tanh', 'aten.tanh_.default': 'tanh', 'aten.gelu.default': 'gelu',
             'aten.clamp_min.default': 'clamp_min', 'aten.exp.default': 'exp',
             'aten.log.default': 'log',
             'aten.pow.Tensor_Scalar': 'cube'}
POW_EXPONENTS = {'cube': 3.0}        # pow.Tensor_Scalar is lowered only for these exponents
SCALAR_ARGUMENT_OPS = {'hardtanh', 'clamp_min'}      # unary kinds whose Python scalar arguments are part of the body
BINARY_OPS = {'aten.mul.Scalar': 'mulf', 'aten.add.Tensor': 'addf', 'aten.add_.Tensor': 'addf', 'aten.sub.Tensor': 'subf',
              'aten.mul.Tensor': 'mulf', 'aten.mul_.Tensor': 'mulf', 'aten.div.Tensor': 'divf'}
COPY_OPS = {'aten.clone.default', 'aten.copy_.default'}
UNARY = {'relu': None}           # tail op names the GEMM epilogue can fuse (plans.epilogue)
TAIL_UNARY = ('relu', 'hardtanh', 'sigmoid', 'tanh')       # unary bodies a flat tail can carry (tail_lines)
TAIL_BINARY = ('addf', 'subf', 'mulf', 'divf')
TAIL_MASKED = ('masked_fill',)       # a fused masked_fill: (name, mask, 0, kernel.masked) (fused_pointwise)


# ---------------------------------------------------------------- fused tails (generic-fusion M0)
#
# A fused unary tail op is named by its body kind; a bounded op carries its constants in the name, so groups with
# different bounds never share a source: 'hardtanh:<lo>:<hi>' (repr of the FP32 bounds, which round-trips). nn.ReLU6
# is aten.hardtanh(x, 0.0, 6.0). The body is lower.unary_body's, the construction kernel's operations:
#   p = x <=_ord lo; h = p ? lo : x; q = hi <=_ord h; r = q ? hi : h
# so NaN propagates (both compares are ordered: false on NaN, the select keeps x), like ATen's clamp. The one
# difference from ATen's clamp kernel (`isnan(v) ? v : min(max(v, lo), hi)`) is the sign of a zero equal to a bound
# (x = -0.0, lo = +0.0 gives +0.0 here, -0.0 there): equal under allclose, and the stage baseline uses this body too,
# so a fused tail is bit for bit the unfused stage ('ordered').

def tail_name(info):
    """The tail name of an elementwise stage (engine.tail_of): its op kind, with a hardtanh's bounds."""
    op = info.get('op')
    if op == 'hardtanh':
        lo, hi = (info.get('args') or [-1.0, 1.0])[:2]
        return f'hardtanh:{float(lo)!r}:{float(hi)!r}'
    return op


def tail_kind(op):
    """(kind, args) of a unary tail name: ('hardtanh', [lo, hi]) or (op, None)."""
    if isinstance(op, str) and op.startswith('hardtanh:'):
        _, lo, hi = op.split(':')
        return 'hardtanh', [float(lo), float(hi)]
    if op == 'hardtanh':
        return 'hardtanh', None
    return op, None


def tail_lines(tail, value, others=None, memref=None, kinds=TAIL_UNARY, binary=TAIL_BINARY, owner='tail'):
    """FP32 lines of the fused ops after an anchor's value: each unary op is lower.unary_body's operations renamed
    (constants %k<i>_<name>, temporaries %t<i>_<name>, result %tail<i>); a binary op (name, other operand,
    position) is `arith.<name>` with the operands in the node's order, the other operand loaded at %i from the
    buffer others[i] names (or others[i] = (name, memref type)). Returns (lines, [(constant name without %, FP32 word)], result)."""
    import re
    lines, consts = [], []
    for i, op in enumerate(tail):
        if isinstance(op, tuple):
            name, position = op[0], op[2]
            if name == 'masked_fill':     # (name, mask (storage, offset), 0, facts): the mask byte loaded by others[i]
                mask, fill = others[i]
                lines += [f'%mk{i} = arith.cmpi ne, {mask}, %zb{i} : i8',
                          f'%tail{i} = arith.select %mk{i}, %{fill}, {value} : f32']
                value = f'%tail{i}'
                continue
            if name not in binary:
                raise Unsupported(owner, f'fused tail {name}')
            other, ref, mtype = f'%other{i}', others[i], memref
            if isinstance(ref, tuple):            # (buffer name, its memref type)
                ref, mtype = ref
            lines.append(f'{other} = memref.load {ref}[%i] : {mtype}')
            operands = (value, other) if position == 0 else (other, value)
            lines.append(f'%tail{i} = arith.{name} {operands[0]}, {operands[1]} : f32')
            value = f'%tail{i}'
            continue
        kind, args = tail_kind(op)
        if kind not in kinds:
            raise Unsupported(owner, f'fused tail {op}')
        body, constant_words = unary_body(kind, args)
        result = f'%tail{i}'

        def rename(match, constant_words=constant_words, value=value, result=result, i=i):
            token = match.group(0)
            if token == '%x0':
                return value
            if token == '%r':
                return result
            if token in constant_words:
                return f'%k{i}_{token[1:]}'
            return f'%t{i}_{token[1:]}'
        lines += [re.sub(r'%[A-Za-z_][A-Za-z0-9_]*', rename, line) for line in body]
        consts += [(f'k{i}_{name[1:]}', w) for name, w in constant_words.items()]
        value = result
    return lines, consts, value


def broadcast_index(name, view, shape):
    """(index lines, index value, buffer extent) of output element %i in `view` broadcast to the output `shape`;
    the index is relative to the view's storage offset (the runner passes base + offset)."""
    vshape, vstride = list(view['shape']), list(view['stride'])
    if vshape == list(shape) and contiguous(vshape, vstride):
        return [], '%i', max(1, math.prod(shape))
    rank = len(shape)
    vshape = [1] * (rank - len(vshape)) + vshape
    vstride = [0] * (rank - len(vstride)) + vstride
    lines, terms, pitch = [], [], 1
    for d in reversed(range(rank)):
        size = shape[d]
        stride = 0 if vshape[d] == 1 else vstride[d]
        if stride and size > 1:
            q = f'%{name}_q{d}'
            lines.append(f'{q} = arith.divui %i, %c{pitch} : index' if pitch > 1 else f'{q} = arith.addi %i, %zero : index')
            lines += [f'%{name}_c{d} = arith.remui {q}, %c{size} : index',
                      f'%{name}_t{d} = arith.muli %{name}_c{d}, %c{stride} : index']
            terms.append(f'%{name}_t{d}')
        pitch *= size
    if not terms:
        return [f'%{name}_idx = arith.addi %zero, %zero : index'], f'%{name}_idx', 1
    acc = terms[0]
    for j, t in enumerate(terms[1:]):
        lines.append(f'%{name}_s{j} = arith.addi {acc}, {t} : index')
        acc = f'%{name}_s{j}'
    extent = 1 + sum((vshape[d] - 1) * vstride[d] for d in range(rank) if vshape[d] > 1)
    return lines, acc, extent


def pointwise_source(n, inputs, body, result, constants, in_place):
    """One flat loop over the n outputs: load each input at its index, apply `body`, store `result` at %i.
    inputs = [(buffer words, index lines, index value)] or with a fourth element, the element type ('i8': a mask
    byte); buffer 0 is also the output when in_place. A constant is an FP32 word, or (type, value) ('i8', 0)."""
    def etype(entry):
        return entry[3] if len(entry) > 3 else 'f32'
    args = [f'%buf{j}: memref<{e[0]}x{etype(e)}>' for j, e in enumerate(inputs)]
    out = '%buf0'
    if not in_place:
        out = f'%buf{len(inputs)}'
        args.append(f'{out}: memref<{n}xf32>')
    index_constants = sorted({int(t[2:]) for _, lines, *_ in inputs for line in lines
                              for t in line.replace(',', ' ').split() if t.startswith('%c') and t[2:].isdigit()})
    lines = ['      %zero = arith.constant 0 : index', '      %one = arith.constant 1 : index']
    lines += [f'      %c{v} = arith.constant {v} : index' for v in index_constants]
    lines += [f'      {name} = arith.constant 0x{word:08X} : f32' if not isinstance(word, tuple) else
              f'      {name} = arith.constant {word[1]} : {word[0]}' for name, word in constants.items()]
    site = len(lines)
    lines.append('      scf.for %i = %zero to %count step %one {')
    for j, entry in enumerate(inputs):
        words, index_lines, index = entry[:3]
        lines += [f'        {l}' for l in index_lines]
        lines.append(f'        %x{j} = memref.load %buf{j}[{index}] : memref<{words}x{etype(entry)}>')
    lines += [f'        {line}' for line in body]
    lines += [f'        memref.store {result}, {out}[%i] : memref<{n}xf32>', '      }', '      gpu.return']
    text = ('module attributes {gpu.container_module} {\n  gpu.module @device {\n'
            f'    gpu.func @tensor_op({", ".join(args)}, %count: index) kernel {{\n' + '\n'.join(lines) +
            '\n    }\n  }\n}\n')
    return text.encode(), site


def elementwise_source(n, body, constants, in_place):
    """A contiguous single-input loop."""
    return pointwise_source(n, [(n, [], '%i')], body, '%r', constants, in_place)


def pointwise(node, values):
    operation = node['op']
    out = values[node['outputs']['tensor']]
    if operation in UNARY_OPS:
        kind = UNARY_OPS[operation]
        operands, extra = node['args'][:1], node['args'][1:]
        if kind in POW_EXPONENTS:
            if len(extra) != 1 or isinstance(extra[0], dict) or float(extra[0]) != POW_EXPONENTS[kind]:
                raise Unsupported(operation, f'exponent {extra!r}')
            extra = []
        kwargs = dict(node['kwargs'])
        if kind == 'gelu' and kwargs.get('approximate', 'none') == 'none':
            kwargs.pop('approximate', None)
        if (kind not in SCALAR_ARGUMENT_OPS and extra) or kwargs or \
                (kind == 'clamp_min' and (len(extra) != 1 or isinstance(extra[0], dict))):
            raise Unsupported(operation, 'extra arguments')
        body, constants = unary_body(kind, extra if kind in SCALAR_ARGUMENT_OPS else None)
        result = '%r'
    elif operation in BINARY_OPS and not isinstance(node['args'][1], dict):
        return scalar_binary(node, values)
    elif operation in BINARY_OPS:
        kind = BINARY_OPS[operation]
        operands = node['args'][:2]
        if node['kwargs'].get('alpha', 1) != 1 or len(node['args']) > 2 or \
                not all(isinstance(a, dict) and 'tensor' in a for a in operands):
            raise Unsupported(operation, 'alpha other than 1, or a scalar operand')
        body, constants, result = [f'%r = arith.{kind} %x0, %x1 : f32'], {}, '%r'
    elif operation == 'aten.clamp.Tensor':
        # clamp(x, None, M) with a tensor maximum (SwinV2's logit scale): select(M <= x, M, x), the construction's
        if len(node['args']) != 3 or node['args'][1] is not None or node['kwargs'] or \
                not isinstance(node['args'][2], dict):
            raise Unsupported(operation, 'only a tensor maximum')
        kind, operands = 'clamp_max', [node['args'][0], node['args'][2]]
        body, constants, result = ['%c_p = arith.cmpf ole, %x1, %x0 : f32', '%r = arith.select %c_p, %x1, %x0 : f32'], {}, '%r'
    elif operation in COPY_OPS:
        kind = 'copy'
        if operation == 'aten.copy_.default':
            operands, out = node['args'][1:2], tensor(values, node['args'][0])
        else:
            operands = node['args'][:1]
            if node['kwargs'].get('memory_format') not in (None, 'torch.contiguous_format', 'contiguous_format'):
                raise Unsupported(operation, f"memory format {node['kwargs'].get('memory_format')}")
        body, constants, result = [], {}, '%x0'
    else:
        raise Unsupported(operation, 'not pointwise')
    views = [tensor(values, a) for a in operands]
    require_f32(operation, out, *views)
    shape, n = list(out['shape']), math.prod(out['shape'])
    in_place = (views[0]['storage'], views[0]['storage_offset']) == (out['storage'], out['storage_offset'])
    if kind != 'copy' and not contiguous(out['shape'], out['stride']) and dense(out['shape'], out['stride']) and \
            (not in_place or (list(views[0]['shape']) == shape and list(views[0]['stride']) == list(out['stride']))):
        # a dense permuted output (a transposed view written whole, NetVLAD's vlad.transpose(1, 2) - a): permute every
        # view's dimensions so the output is contiguous; output word j then holds the same element as before
        out, views = permute_to_contiguous(out, views)
        shape = list(out['shape'])
    if kind != 'copy' and (not contiguous(out['shape'], out['stride']) or
                           (in_place and not contiguous(views[0]['shape'], views[0]['stride']))):
        # a strided output (an RNN's gate slices updated in place): one loop over the view's span (family_span)
        import family_span
        return family_span.lower_span(operation, kind, body, constants, views, out, in_place,
                                      [float(a) for a in node['args'][1:]] if kind == 'hardtanh' else [])
    if not contiguous(out['shape'], out['stride']):
        raise Unsupported(operation, 'strided output')
    if in_place and (kind == 'copy' or not (list(views[0]['shape']) == shape
                                             and contiguous(views[0]['shape'], views[0]['stride']))):
        raise Unsupported(operation, 'in-place copy or strided in-place operand')
    if any(v['storage'] == out['storage'] for v in views[1:]) or (not in_place and views[0]['storage'] == out['storage']):
        raise Unsupported(operation, 'an operand aliases the output storage')
    inputs = [broadcast_index(f'a{j}', v, shape) for j, v in enumerate(views)]
    inputs = [(extent, lines, index) for lines, index, extent in inputs]
    arguments = [(v['storage'], v['storage_offset']) for v in views]
    notes = {'op': kind, 'n': n, 'in_place': in_place, 'operands': len(views),
             'args': [float(a) for a in node['args'][1:]] if kind in SCALAR_ARGUMENT_OPS else []}
    kernel = pointwise_kernel(n, inputs, arguments, body, result, constants, in_place,
                              (out['storage'], out['storage_offset']), notes)
    # what a fused elementwise chain (fused_pointwise) rebuilds the loop from
    kernel.pointwise = {'n': n, 'inputs': inputs, 'arguments': arguments, 'body': body, 'result': result,
                        'constants': constants, 'in_place': in_place, 'out': (out['storage'], out['storage_offset'])}
    return kernel


def pointwise_kernel(n, inputs, arguments, body, result, constants, in_place, out, notes):
    """The Kernel of pointwise_source: buffers in input order (buffer 0 also written when in_place), then the output
    buffer unless in place; every input separated from the written buffer."""
    source, site = pointwise_source(n, inputs, body, result, constants, in_place)
    width = [1 if len(e) > 3 and e[3] == 'i8' else 4 for e in inputs] + [4]
    buffers = [(width[j] * e[0], in_place and j == 0) for j, e in enumerate(inputs)] + ([] if in_place else [(4 * n, True)])
    count = len(buffers)
    written = 0 if in_place else count - 1
    contract = {'schema': 'kcert.source-contract/v1',
                'buffers': [{'argument': j, 'alignment': width[min(j, len(inputs))], 'readable': j < len(inputs), 'writable': w,
                             'initialized': [{'start': ['view_offset', j], 'length': ['constant', size]}]
                             if j < len(inputs) else []}
                            for j, (size, w) in enumerate(buffers)],
                'scalars': [{'argument': count, 'lower': 0, 'upper': n}],
                'separations': [sorted([j, written]) for j in range(count) if j != written]}
    grid = max(1, min(65535, math.ceil(n / BLOCK)))
    buffer_arguments = [('buffer', *a) for a in arguments] + ([] if in_place else [('buffer', *out)])
    return Kernel(family='elementwise', source=source, contract=contract, witness=witness(buffers, [n]),
                  steps=[('loop.parallelize', [site], [grid, BLOCK], [])],
                  arguments=buffer_arguments + [('integer', n)], notes=notes)


def fused_pointwise(anchor, tail, out):
    """One flat loop for an elementwise anchor (a `pointwise` kernel) and the elementwise stages fused after it
    (engine.tail_of: unary names and binary (op, other operand, position)): the anchor's loads and body, then
    tail_lines on its value, one store of the last value at %i into the group's output `out`. The intermediate
    words the unfused stages stored are not stored (engine.can_fuse: no later stage reads them, or the tail is in
    place on them). Each output word is the same FP32 operations on the same operand words as the unfused stages,
    in order: 'ordered'. The output is buffer 0 when it is the anchor's first operand (all in place), else its
    own buffer; a binary tail's other operand is loaded at %i from the output (in place: read before the store
    at the same index), from an anchor operand with the same contiguous view, or from a buffer of its own."""
    p = anchor.pointwise
    n, out = p['n'], tuple(out)
    inputs, arguments = list(p['inputs']), [tuple(a) for a in p['arguments']]
    in_place = out == arguments[0]
    if in_place and (inputs[0][2] != '%i' or inputs[0][0] != n):
        raise Unsupported('elementwise', 'the fused output is a broadcast anchor operand')
    if any(a[0] == out[0] for a in arguments[(1 if in_place else 0):]):
        raise Unsupported('elementwise', 'an anchor operand aliases the fused output storage')
    others, extra_constants = {}, {}
    for i, op in enumerate(tail):
        if not isinstance(op, tuple):
            continue
        other = tuple(op[1])
        if op[0] == 'masked_fill':
            facts = op[3]
            if other[0] == out[0]:
                raise Unsupported('elementwise', 'a fused mask aliases the output storage')
            if list(facts['shape']) != list(p.get('shape', facts['shape'])) or math.prod(facts['shape']) != n:
                raise Unsupported('elementwise', 'a fused mask over another shape')
            index_lines, index, extent = broadcast_index(f'mk{i}', facts['mask'], facts['shape'])
            inputs.append((extent, index_lines, index, 'i8'))
            arguments.append(other)
            others[i] = (f'%x{len(inputs) - 1}', f'kf{i}')
            extra_constants[f'%zb{i}'] = ('i8', 0)
            extra_constants[f'%kf{i}'] = facts['word']
            continue
        if in_place and other == out:
            others[i] = ('%buf0', f'memref<{inputs[0][0]}xf32>')
            continue
        if other[0] == out[0]:
            raise Unsupported('elementwise', 'a fused binary operand aliases the output storage')
        same = [j for j, a in enumerate(arguments) if a == other and inputs[j][2] == '%i' and inputs[j][0] >= n]
        if not same:
            inputs.append((n, [], '%i'))
            arguments.append(other)
            same = [len(arguments) - 1]
        others[i] = (f'%buf{same[0]}', f'memref<{inputs[same[0]][0]}xf32>')
    lines, consts, result = tail_lines(tail, p['result'], others, owner='elementwise')
    constants = dict(p['constants'])
    constants.update({f'%{name}': word for name, word in consts})
    constants.update(extra_constants)
    notes = {'op': anchor.notes['op'], 'n': n, 'in_place': in_place, 'operands': len(arguments),
             'args': anchor.notes.get('args', []),
             'tail': [t if isinstance(t, str) else t[0] for t in tail]}
    return pointwise_kernel(n, inputs, arguments, list(p['body']) + lines, result, constants, in_place, out, notes)


def permute_to_contiguous(out, views):
    """(out, views) with the dimensions reordered by the output's strides, descending (views broadcast to the
    output's rank first): the output becomes contiguous and every element keeps its operands."""
    rank = len(out['shape'])
    order = sorted(range(rank), key=lambda d: (-out['stride'][d] if out['shape'][d] > 1 else 0, d))

    def permuted(v):
        vshape = [1] * (rank - len(v['shape'])) + list(v['shape'])
        vstride = [0] * (rank - len(v['stride'])) + list(v['stride'])
        return dict(v, shape=[vshape[d] for d in order], stride=[vstride[d] for d in order])
    pout = permuted(out)
    pitch, stride = 1, [0] * rank
    for d in reversed(range(rank)):
        stride[d] = pitch if pout['shape'][d] > 1 else pout['stride'][d]
        pitch *= pout['shape'][d]
    if [s for s, n in zip(pout['stride'], pout['shape']) if n > 1] != [s for s, n in zip(stride, pout['shape']) if n > 1]:
        raise Unsupported('pointwise', 'permuted output not dense')
    return pout, [permuted(v) for v in views]


def scalar_binary(node, values):
    """`x op c` for a Python scalar c over a contiguous FP32 or int64 view (e.g. batch norm's
    num_batches_tracked += 1 in training mode): one flat loop, in place or into the output."""
    operation = node['op']
    kind = BINARY_OPS[operation]
    x, c = tensor(values, node['args'][0]), node['args'][1]
    out = values[node['outputs']['tensor']]
    if node['kwargs'].get('alpha', 1) != 1 or len(node['args']) > 2:
        raise Unsupported(operation, 'alpha other than 1')
    n = math.prod(x['shape'])
    # contiguous, or one dense permuted layout shared by operand and output: the elementwise map over the span
    # [offset, offset + n) applies the same operation to the same words in another order
    same_dense = list(x['shape']) == list(out['shape']) and list(x['stride']) == list(out['stride']) and \
        dense(x['shape'], x['stride'])
    if not (same_dense or (contiguous(x['shape'], x['stride']) and contiguous(out['shape'], out['stride']))) or \
            math.prod(out['shape']) != n:
        raise Unsupported(operation, 'strided scalar operand')
    if x['dtype'] == 'torch.int64' and out['dtype'] == 'torch.int64' and kind in ('addf', 'subf', 'mulf') \
            and float(c).is_integer():
        ty, width, op, literal = 'i64', 8, {'addf': 'addi', 'subf': 'subi', 'mulf': 'muli'}[kind], f'{int(c)} : i64'
    elif x['dtype'] == 'torch.float32' and out['dtype'] == 'torch.float32':
        ty, width, op, literal = 'f32', 4, kind, f'0x{f32(float(c)):08X} : f32'
    else:
        raise Unsupported(operation, f"scalar {kind} on {x['dtype']}")
    in_place = (x['storage'], x['storage_offset']) == (out['storage'], out['storage_offset'])
    words = max(1, n)
    args = [f'%buf0: memref<{words}x{ty}>'] + ([] if in_place else [f'%buf1: memref<{words}x{ty}>'])
    store = '%buf0' if in_place else '%buf1'
    text = ('module attributes {gpu.container_module} {\n  gpu.module @device {\n'
            f'    gpu.func @tensor_op({", ".join(args)}, %count: index) kernel {{\n'
            '      %zero = arith.constant 0 : index\n      %one = arith.constant 1 : index\n'
            f'      %scalar = arith.constant {literal}\n'
            '      scf.for %i = %zero to %count step %one {\n'
            f'        %x0 = memref.load %buf0[%i] : memref<{words}x{ty}>\n'
            f'        %r = arith.{op} %x0, %scalar : {ty}\n'
            f'        memref.store %r, {store}[%i] : memref<{words}x{ty}>\n'
            '      }\n      gpu.return\n    }\n  }\n}\n')
    buffers = [(width * words, in_place)] + ([] if in_place else [(width * words, True)])
    contract = {'schema': 'kcert.source-contract/v1',
                'buffers': [{'argument': j, 'alignment': width, 'readable': j == 0, 'writable': w,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', width * words]}]
                             if j == 0 else []} for j, (_, w) in enumerate(buffers)],
                'scalars': [{'argument': len(buffers), 'lower': 0, 'upper': n}],
                'separations': [] if in_place else [[0, 1]]}
    arguments = [('buffer', x['storage'], x['storage_offset'])] + ([] if in_place else [('buffer', out['storage'], out['storage_offset'])])
    kernel = Kernel(family='elementwise', source=text.encode(), contract=contract, witness=witness(buffers, [n]),
                    steps=[('loop.parallelize', [3], [max(1, min(65535, math.ceil(n / BLOCK))), BLOCK], [])],
                    arguments=arguments + [('integer', n)],
                    notes={'op': f'{kind}-scalar', 'n': n, 'in_place': in_place, 'operands': 1, 'dtype': ty,
                           'scalar': float(c), 'args': []})
    if ty == 'f32':       # an FP32 `x op c` anchors elementwise chains (fused_pointwise): the same load, op and constant
        kernel.pointwise = {'n': n, 'inputs': [(words, [], '%i')], 'arguments': [(x['storage'], x['storage_offset'])],
                            'body': [f'%r = arith.{op} %x0, %scalar : f32'], 'result': '%r',
                            'constants': {'%scalar': f32(float(c))}, 'in_place': in_place,
                            'out': (out['storage'], out['storage_offset'])}
    return kernel


def scalar_value(operation, value):
    """A Python scalar argument as FP32 (masked_fill's value arrives as {'scalar_float': '-inf'})."""
    if isinstance(value, dict):
        value = value.get('scalar_float', value.get('scalar_int'))
    try:
        return float(value)
    except (TypeError, ValueError):
        raise Unsupported(operation, f'scalar {value!r}')


def masked_ops(node, values):
    """`eq.Scalar` (FP32 view -> bool) and `masked_fill.Scalar` (FP32 view, bool mask broadcast, FP32 value) with the
    construction kernels' operations: eq stores extui(x <= c and c <= x) as one byte; masked_fill stores
    select(mask != 0, value, x). One flat loop over the contiguous output; inputs at their (broadcast, strided)
    indices (broadcast_index: div/rem coordinates, no modular wrap)."""
    operation = node['op']
    out = values[node['outputs']['tensor']]
    if not contiguous(out['shape'], out['stride']):
        raise Unsupported(operation, 'strided output')
    shape, n = list(out['shape']), math.prod(out['shape'])
    x = tensor(values, node['args'][0])
    require_f32(operation, x)
    if operation == 'aten.eq.Scalar':
        if out['dtype'] != 'torch.bool':
            raise Unsupported(operation, f"output {out['dtype']}")
        views, types = [x], ['f32']
        word = f32(scalar_value(operation, node['args'][1]))
        constants = [f'%fc = arith.constant 0x{word:08X} : f32']
        body = ['%lo = arith.cmpf ole, %x0, %fc : f32', '%hi = arith.cmpf ole, %fc, %x0 : f32',
                '%p = arith.andi %lo, %hi : i1', '%r = arith.extui %p : i1 to i8']
        out_type, kind = 'i8', 'eq'
    else:
        mask = tensor(values, node['args'][1])
        if mask['dtype'] != 'torch.bool':
            raise Unsupported(operation, f"mask {mask['dtype']}")
        require_f32(operation, out)
        views, types = [x, mask], ['f32', 'i8']
        word = f32(scalar_value(operation, node['args'][2]))
        constants = [f'%fv = arith.constant 0x{word:08X} : f32', '%zb = arith.constant 0 : i8']
        body = ['%m = arith.cmpi ne, %x1, %zb : i8', '%r = arith.select %m, %fv, %x0 : f32']
        out_type, kind = 'f32', 'masked_fill'
    if any(v['storage'] == out['storage'] for v in views):
        raise Unsupported(operation, 'an operand aliases the output storage')
    width = {'f32': 4, 'i8': 1}
    inputs = [broadcast_index(f'a{j}', v, shape) for j, v in enumerate(views)]
    inputs = [(extent, lines, index) for lines, index, extent in inputs]
    args = [f'%buf{j}: memref<{e}x{t}>' for j, ((e, _, _), t) in enumerate(zip(inputs, types))]
    args.append(f'%buf{len(views)}: memref<{n}x{out_type}>')
    index_constants = sorted({int(t[2:]) for _, lines, _ in inputs for line in lines
                              for t in line.replace(',', ' ').split() if t.startswith('%c') and t[2:].isdigit()})
    lines = ['      %zero = arith.constant 0 : index', '      %one = arith.constant 1 : index']
    lines += [f'      %c{v} = arith.constant {v} : index' for v in index_constants]
    lines += [f'      {c}' for c in constants]
    site = len(lines)
    lines.append('      scf.for %i = %zero to %count step %one {')
    for j, ((e, index_lines, index), t) in enumerate(zip(inputs, types)):
        lines += [f'        {l}' for l in index_lines]
        lines.append(f'        %x{j} = memref.load %buf{j}[{index}] : memref<{e}x{t}>')
    lines += [f'        {line}' for line in body]
    lines += [f'        memref.store %r, %buf{len(views)}[%i] : memref<{n}x{out_type}>', '      }', '      gpu.return']
    source = ('module attributes {gpu.container_module} {\n  gpu.module @device {\n'
              f'    gpu.func @tensor_op({", ".join(args)}, %count: index) kernel {{\n' + '\n'.join(lines) +
              '\n    }\n  }\n}\n').encode()
    buffers = [(width[t] * e, False) for (e, _, _), t in zip(inputs, types)] + [(width[out_type] * n, True)]
    count = len(buffers)
    contract = {'schema': 'kcert.source-contract/v1',
                'buffers': [{'argument': j, 'alignment': width[out_type] if j == count - 1 else width[types[j]],
                             'readable': j < count - 1, 'writable': j == count - 1,
                             'initialized': [{'start': ['view_offset', j], 'length': ['constant', size]}]
                             if j < count - 1 else []} for j, (size, _) in enumerate(buffers)],
                'scalars': [{'argument': count, 'lower': 0, 'upper': n}],
                'separations': [[j, count - 1] for j in range(count - 1)]}
    arguments = [('buffer', v['storage'], v['storage_offset']) for v in views] + \
        [('buffer', out['storage'], out['storage_offset']), ('integer', n)]
    kernel = Kernel(family='elementwise', source=source, contract=contract, witness=witness(buffers, [n]),
                    steps=[('loop.parallelize', [site], [max(1, min(65535, math.ceil(n / BLOCK))), BLOCK], [])],
                    arguments=arguments, notes={'op': kind, 'n': n, 'in_place': False, 'operands': len(views), 'args': []})
    if kind == 'masked_fill':     # as a fused tail (fused_pointwise): the mask view, the output shape, the fill word
        kernel.masked = {'mask': {k: views[1][k] for k in ('shape', 'stride')}, 'shape': shape, 'word': word}
    return kernel


def external_samples(node, values):
    """`aten.randn.default` (#35's h0/c0, drawn inside forward): no random words are generated on the device. The
    construction records the samples as an external RNG input (record['external_rng'], storage
    `external_random_samples_<node>`); the stage copies them into the node's output, and the runner binds that
    storage to the values the pinned eager forward draws (runner.bind_external_rng)."""
    operation = node['op']
    out = values[node['outputs']['tensor']]
    require_f32(operation, out)
    if not contiguous(out['shape'], out['stride']):
        raise Unsupported(operation, 'strided output')
    if node['kwargs'].get('dtype') not in (None, 'torch.float32'):
        raise Unsupported(operation, f"dtype {node['kwargs'].get('dtype')}")
    sample = {'storage': f"external_random_samples_{node['index']}", 'storage_offset': 0, 'shape': list(out['shape']),
              'stride': list(out['stride']), 'dtype': 'torch.float32'}
    copy = {'op': 'aten.clone.default', 'args': [{'tensor': '__external_sample'}], 'kwargs': {},
            'outputs': node['outputs']}
    return pointwise(copy, dict(values, __external_sample=sample))


EXTERNAL_RNG_OPS = {'aten.randn.default': external_samples}

COUNTER_OP = 'kcert.counter_batch'          # a batch of counter updates (batch_counters)
LOWERINGS = {'aten.clamp.Tensor': lambda node, values: pointwise(node, values), 'aten.addmm.default': addmm, **EXTERNAL_RNG_OPS, **{op: pointwise for op in (*UNARY_OPS, *BINARY_OPS, *COPY_OPS)},
             'aten.eq.Scalar': masked_ops, 'aten.masked_fill.Scalar': masked_ops,
             COUNTER_OP: lambda node, values: counter_batch(node, values)}


RECIPES = Path(__file__).with_name('recipes.json')


def recipes():
    """The recipe log: stage signature -> promoted schedule (DESIGN.md, "Per-model search", step 7)."""
    return {entry['signature']: entry for entry in json.loads(RECIPES.read_text())} if RECIPES.exists() else {}


def parts(sequence):
    """For each sequence entry, how many earlier entries lower the same graph node (a node such as batch norm has
    several construction stages: part 0 the statistics, part 1 the normalization)."""
    seen, result = {}, []
    for stage in sequence:
        result.append(seen.get(stage['node'], 0))
        seen[stage['node']] = result[-1] + 1
    return result


def whole(op):
    """Whether op's family lowers its node whole (extensions WHOLE), not one construction stage at a time."""
    import extensions
    module = extensions.for_op(op)
    return bool(module) and op in getattr(module, 'WHOLE', ())


def stages(sequence, nodes, values=None):
    """(entries, parts): the construction sequence with the entries of a node lowered whole merged into one entry
    (at its first entry's position; the record lists a node's entries consecutively), part None for it; other
    entries as they are, with parts(sequence)."""
    entries, result_parts = [], []
    for stage, part in zip(sequence, parts(sequence)):
        if whole(nodes[stage['node']]['op']):
            if part:
                previous = entries[-1]
                if previous['node'] != stage['node']:
                    raise ValueError(f"node {stage['node']}: its construction stages are not consecutive")
                previous['storages'] = previous['storages'] + [s for s in stage['storages'] if s not in previous['storages']]
                previous['count'] += stage['count']
                continue
            entries.append(dict(stage, kernel=None, storages=list(stage['storages'])))
            result_parts.append(None)
        else:
            entries.append(stage)
            result_parts.append(part)
    if values is not None:
        entries, result_parts = chains(entries, result_parts, nodes, values)
        if os.environ.get('KCERT_L3_MASK_HOIST', '1') != '0':
            entries, result_parts = hoist_masks(entries, result_parts, nodes, values)
    return entries, result_parts


MASK_OPS = ('aten.eq.Scalar',)


def node_storages(node, values):
    """(read storages, written storages) of a graph node: its tensor arguments and its output tensor(s)."""
    reads = {values[a['tensor']]['storage'] for a in node['args'] if isinstance(a, dict) and 'tensor' in a}
    outputs = node['outputs'] if isinstance(node['outputs'], list) else [node['outputs']]
    writes = {values[o['tensor']]['storage'] for o in outputs if isinstance(o, dict) and 'tensor' in o}
    return reads, writes


def hoist_masks(entries, entry_parts, nodes, values):
    """Move a mask stage (`eq.Scalar`) one position earlier when its only reader is the stage right after it and
    the stage before it neither writes what it reads nor touches what it writes (#43/#50: `mul` of the scores,
    then `eq` of the causal buffer, then `masked_fill`): the scores' `mul`, `masked_fill` (and a following ReLU)
    become adjacent, so the elementwise chain (fused_pointwise) can take them. Independent stages commute: every
    stage reads and writes the same words as before."""
    entries, entry_parts = list(entries), list(entry_parts)
    for j in range(1, len(entries) - 1):
        node = nodes[entries[j]['node']]
        if node['op'] not in MASK_OPS or entry_parts[j] not in (0, None) or entry_parts[j - 1] not in (0, None):
            continue
        before = nodes[entries[j - 1]['node']]
        if before['op'] in MASK_OPS or entries[j - 1]['node'] == entries[j]['node']:
            continue
        reads, writes = node_storages(node, values)
        b_reads, b_writes = node_storages(before, values)
        if writes & (b_reads | b_writes) or b_writes & reads:
            continue
        readers = [k for k in range(j + 1, len(entries))
                   if writes & node_storages(nodes[entries[k]['node']], values)[0]]
        if readers != [j + 1]:
            continue
        entries[j - 1], entries[j] = entries[j], entries[j - 1]
        entry_parts[j - 1], entry_parts[j] = entry_parts[j], entry_parts[j - 1]
    return entries, entry_parts


def chains(entries, entry_parts, nodes, values):
    """Merge runs of in-place elementwise stages on one buffer, at least one of them on a strided view (an LSTM's
    gate bias add and its four gate activations on the column slices of one [10, 1024] buffer), into one stage
    of a synthetic node `kcert.span_chain` (family_span): one launch over the run's span instead of one per stage.
    The node is added to `nodes` under the key 'chain:<first node>'; its args list the members' tensors (the
    in-place reads), kwargs['nodes'] the member nodes in order. With `values` only (the executors); check_stage
    checks the members one by one."""
    import family_span
    merged, merged_parts, i = [], [], 0
    while i < len(entries):
        members = family_span.chain_members(entries, nodes, values, i) if entry_parts[i] in (0, None) and \
            all(entry_parts[k] == 0 for k in [i]) else [i]
        members = [k for k in members if entry_parts[k] == 0]
        if len(members) < 2 or members != list(range(i, i + len(members))):
            merged.append(entries[i])
            merged_parts.append(entry_parts[i])
            i += 1
            continue
        member_nodes = [nodes[entries[k]['node']] for k in members]
        key = f"chain:{member_nodes[0]['index']}"
        nodes[key] = {'index': key, 'op': family_span.CHAIN_OP, 'module': member_nodes[0].get('module', ''),
                      'args': [a for m in member_nodes for a in m['args'] if isinstance(a, dict) and 'tensor' in a],
                      'kwargs': {'nodes': member_nodes}, 'outputs': member_nodes[-1]['outputs'], 'writes_arguments': []}
        storages = []
        for k in members:
            storages += [s for s in entries[k]['storages'] if s not in storages]
        merged.append(dict(entries[i], node=key, kernel=None, storages=storages,
                           count=sum(entries[k]['count'] for k in members)))
        merged_parts.append(None)
        i += len(members)
    return merged, merged_parts


def written_arguments(node):
    """Argument positions the node updates in place: the graph's writes_arguments, or the family's WRITES."""
    import extensions
    module = extensions.for_op(node['op'])
    declared = getattr(module, 'WRITES', {}).get(node['op'], []) if module else []
    return sorted(set(node.get('writes_arguments', [])) | set(declared))


def lower(node, values, *, log=None, part=0):
    function = LOWERINGS.get(node['op'])
    module = None
    if function is None:
        import extensions
        module = extensions.for_op(node['op'])
        function = module.LOWERINGS[node['op']] if module else None
    if function is None:
        raise Unsupported(node['op'], 'no GPU source generator yet')
    kernel = function(node, values, part=part) if getattr(module, 'PARTS', False) and part is not None \
        else function(node, values)
    entry = (recipes() if log is None else log).get(kernel.signature())
    if entry is not None:
        kernel.steps = [tuple(step) for step in entry['steps']]
        kernel.notes = dict(kernel.notes, recipe=entry['name'])
    return kernel


# ---------------------------------------------------------------- record rewrites (before lower.stages)

def rewrite_record(record, nodes, values, *, dead=None):
    """The record-level rewrites every executor applies before `stages` (engine.Executor, check_stage, coverage):
    the concat-recurrence split (split_concat_recurrence, #34; on by default, KCERT_L3_RNN_SPLIT=0 turns it off), the
    input-projection hoist (on by default; KCERT_L3_HOIST=0 turns it off), the counter batch (batch_counters;
    KCERT_L3_COUNTERS=0 turns it off), dead-stage elimination (eliminate_dead_stages, #1377; `dead`, by default on
    unless KCERT_L3_DEAD=0) and, opt-in with KCERT_L3_RESIDUAL_ONEPASS=1, the residual sink (sink_residual_applies,
    #1522). Mutates record, nodes and values; returns {'hoisted': number of groups, 'counters': number of counter
    stages batched, 'concat_recurrences': number of recurrences split, 'dead': number of dead stages dropped}, plus
    'sunk' (number of normalization stages moved) only with the flag."""
    import os
    result = {'hoisted': 0, 'counters': 0, 'concat_recurrences': 0, 'dead': 0}
    if os.environ.get('KCERT_L3_RNN_SPLIT', '1') != '0':
        result['concat_recurrences'] = split_concat_recurrence(record, nodes, values)
    if os.environ.get('KCERT_L3_HOIST', '1') != '0':
        result['hoisted'] = hoist_input_projections(record, nodes, values)
    if os.environ.get('KCERT_L3_COUNTERS', '1') != '0':
        result['counters'] = batch_counters(record, nodes, values)
    if dead is None:
        dead = os.environ.get('KCERT_L3_DEAD', '1') != '0'
    if dead:
        result['dead'] = eliminate_dead_stages(record, nodes, values)
    if os.environ.get('KCERT_L3_RESIDUAL_ONEPASS', '0') == '1':
        # #1522 (opt-in): the key is present only with the flag, so default reports are unchanged
        result['sunk'] = sink_residual_applies(record, nodes, values)
    return result


BN_OP = 'aten.native_batch_norm.default'
RESIDUAL_ADD_OPS = ('aten.add_.Tensor',)


def sink_residual_applies(record, nodes, values):
    """#1522 (opt-in, KCERT_L3_RESIDUAL_ONEPASS=1): move a batch norm's normalization stage down to the residual join
    it feeds, so that ResNet's relu_(add_(bn2(y2), bnD(yD))) becomes four adjacent stages [bnD's normalization, bn2's
    normalization, add_, relu_] that one inline group computes in one pass (fusion_inline.residual_ranges).

    For an in-place `add_(X, Y)` stage k whose previous stage k - 1 is the last stage of a batch norm node writing Y
    (its normalized output), and whose X is the normalized output of another batch norm node whose last stage j is
    the last stage before k - 1 touching X, stage j moves to position k - 1 (right before the add_) when no stage
    between j and k (k - 1 included) touches a storage stage j touches (each stage's record storage list and its
    node's tensor arguments and outputs, _stage_storages). Stages over disjoint storages commute: every stage reads
    and writes the same words as before and the model's outputs are bitwise unchanged. Stage j stays after its
    node's earlier stages (the statistics), so the parts (lower.parts) are unchanged. Mutates record['sequence'];
    returns the number of stages moved."""
    sequence = record['sequence']
    moved = 0

    def last_of_node(i):
        return all(s['node'] != sequence[i]['node'] for s in sequence[i + 1:])

    def bn_output(i):
        node = nodes[sequence[i]['node']]
        if node['op'] != BN_OP or not last_of_node(i):
            return None
        outputs = node['outputs'] if isinstance(node['outputs'], list) else [node['outputs']]
        if not outputs or not isinstance(outputs[0], dict) or 'tensor' not in outputs[0]:
            return None
        return values[outputs[0]['tensor']]['storage']

    for k in range(2, len(sequence)):
        node = nodes[sequence[k]['node']]
        if node['op'] not in RESIDUAL_ADD_OPS:
            continue
        operands = [a for a in node['args'][:2] if isinstance(a, dict) and 'tensor' in a]
        if len(operands) != 2:
            continue
        x, y = (values[a['tensor']]['storage'] for a in operands)
        if x == y or bn_output(k - 1) != y:
            continue
        touching = [i for i in range(k - 1) if x in _stage_storages(sequence[i], nodes[sequence[i]['node']], values)]
        if not touching:
            continue
        j = touching[-1]
        if bn_output(j) != x or sequence[j]['node'] == sequence[k - 1]['node']:
            continue
        touched = _stage_storages(sequence[j], nodes[sequence[j]['node']], values)
        if any(touched & _stage_storages(sequence[i], nodes[sequence[i]['node']], values) for i in range(j + 1, k)):
            continue
        sequence.insert(k - 1, sequence.pop(j))
        moved += 1
    return moved


def _tensor_storages(tree, values):
    """The storages of every tensor named in a nested argument or output structure."""
    if isinstance(tree, dict):
        if 'tensor' in tree:
            return {values[tree['tensor']]['storage']}
        return set().union(*(_tensor_storages(x, values) for x in tree.values()))
    if isinstance(tree, (list, tuple)):
        return set().union(*(_tensor_storages(x, values) for x in tree))
    return set()


def eliminate_dead_stages(record, nodes, values):
    """Drop the stages whose results nothing observes (#1377: #31's head mean of the attention weights, which
    nn.MultiheadAttention computes with need_weights=True and the model discards: 7.46 ms of its 174 ms route).

    The stages of a graph node (all of them: a softmax's statistics and apply parts) are dead when
      - the node is not in place (no written arguments), not a counter batch and not an external random draw;
      - no output of the node is a storage it reads;
      - every storage the stages touch other than the node's tensor arguments (its outputs and the record's
        scratch storages) is no model output, returned state, bound value (parameter, input, buffer, state) or
        external sample, and no other stage of the record touches it (record storage lists and node views).
    No other stage then reads a word they write and the model returns none, so dropping them leaves every other
    stage's words and the outputs bitwise unchanged. Repeats until no node is dead (a node whose only reader was
    dead is dead next), then drops the storages that only dead stages touched. Mutates record (sequence,
    storages); returns the number of stages dropped."""
    import collections
    protected = {values[name]['storage'] for name in refs_of(record.get('outputs'))} | \
        {values[name]['storage'] for name in refs_of(record.get('state_after'))} | \
        {v.get('storage') for v in values.values() if v.get('label')} | \
        {record['values'][f"random_samples_{entry['node']}"]['storage'] for entry in record.get('external_rng', [])}
    unused, dropped = set(), 0
    while True:
        sequence = record['sequence']
        users, units = collections.defaultdict(set), collections.defaultdict(list)
        for i, stage in enumerate(sequence):
            units[stage['node']].append(i)
            for name in _stage_storages(stage, nodes[stage['node']], values):
                users[name].add(i)
        dead = set()
        for key, positions in units.items():
            node = nodes[key]
            if node['op'] in EXTERNAL_RNG_OPS or node['op'] == COUNTER_OP or written_arguments(node):
                continue
            reads = _tensor_storages(node.get('args', []), values) | _tensor_storages(node.get('kwargs', {}), values)
            if _tensor_storages(node.get('outputs', {}), values) & reads:
                continue
            results = set().union(*(_stage_storages(sequence[i], node, values) for i in positions)) - reads
            if results and not results & protected and all(users[name] <= set(positions) for name in results):
                dead.update(positions)
                unused |= results
        if not dead:
            break
        record['sequence'] = [stage for i, stage in enumerate(sequence) if i not in dead]
        dropped += len(dead)
    for name in unused:
        record['storages'].pop(name, None)
    return dropped


def stage_keys(entries):
    """A name for each stage entry (lower.stages) that does not depend on its position: (node, number of earlier
    entries of the same node)."""
    seen, keys = {}, []
    for entry in entries:
        keys.append((entry['node'], seen.get(entry['node'], 0)))
        seen[entry['node']] = keys[-1][1] + 1
    return keys


def remap_groups(groups, before, after):
    """Configuration groups over the stage entries `before` moved onto the entries `after`, which are `before`
    without the stages eliminate_dead_stages dropped (a beam.json saved before #1377): for each group, the group at
    its new position, or None when every stage it covers is dead. Raises ValueError for a group that covers dead and
    live stages, or whose live stages are not consecutive."""
    index = {key: i for i, key in enumerate(stage_keys(after))}
    keys = stage_keys(before)
    result = []
    for group in groups:
        live = [index[key] for key in keys[group['first']:group['first'] + group['count']] if key in index]
        if not live:
            result.append(None)
        elif live == list(range(live[0], live[0] + group['count'])):
            result.append(dict(group, first=live[0]))
        else:
            raise ValueError(f"group at stage {group['first']} ({group['count']} stages) covers dead stages and "
                             'live ones; search again, or replay it with KCERT_L3_DEAD=0')
    return result


def _stage_storages(stage, node, values):
    """Every storage a stage touches: its record list and the storages of its node's tensor arguments and outputs."""
    names = set(stage['storages'])

    def walk(a):
        if isinstance(a, dict) and 'tensor' in a:
            names.add(values[a['tensor']]['storage'])
        elif isinstance(a, dict):
            for x in a.values():
                walk(x)
        elif isinstance(a, (list, tuple)):
            for x in a:
                walk(x)
    walk(node.get('args', []))
    walk(node.get('kwargs', {}))
    walk(node.get('outputs', {}))
    return names


def counter_member(node, values):
    """Whether a node is an in-place `x += c` on a one-element int64 tensor (batch norm's num_batches_tracked += 1
    in training mode): (storage, offset) of x, or None."""
    if node['op'] not in ('aten.add_.Tensor', 'aten.add.Tensor') or len(node['args']) != 2 or \
            set(node['kwargs']) - {'alpha'} or node['kwargs'].get('alpha', 1) != 1:
        return None
    x, c = node['args']
    if not (isinstance(x, dict) and 'tensor' in x) or isinstance(c, (dict, list, bool)) or not isinstance(c, int):
        return None
    out = node.get('outputs', {})
    if not (isinstance(out, dict) and 'tensor' in out):
        return None
    xv, ov = values[x['tensor']], values[out['tensor']]
    if xv['dtype'] != 'torch.int64' or ov['dtype'] != 'torch.int64' or math.prod(xv['shape']) != 1 or \
            math.prod(ov['shape']) != 1 or (xv['storage'], xv['storage_offset']) != (ov['storage'], ov['storage_offset']):
        return None
    return xv['storage'], xv['storage_offset']


def batch_counters(record, nodes, values):
    """Batch the model's counter updates (batch norm's `num_batches_tracked += 1`, one per batch norm in training
    mode: 20-52 one-thread launches in #9, #19-#23) into one kernel at the first one's position (generic-fusion
    M0). A member is a stage whose node is `counter_member` and whose storage no other stage touches (record
    storage lists and node views): nothing reads the counter during the forward, it is returned state only, so
    updating it earlier than its own position is unobservable, and its final word is the same `x + c` (int64
    addi) of the same word. The batch is one flat loop of count 1 with one load, addi and store per counter, each
    into its own buffer argument, pairwise separated (loop.parallelize: stores into different arguments need a
    separation, family_cell). Mutates record (sequence), nodes (adds `counters:<first node>`); returns the number of
    counter stages batched (0 when fewer than two qualify)."""
    import collections
    sequence = record['sequence']
    users = collections.defaultdict(set)
    for i, stage in enumerate(sequence):
        for name in _stage_storages(stage, nodes[stage['node']], values):
            users[name].add(i)
    members, seen = [], set()
    for i, stage in enumerate(sequence):
        node = nodes[stage['node']]
        location = counter_member(node, values)
        if location is None or users[location[0]] != {i} or location[0] in seen or stage['count'] != 1:
            continue
        seen.add(location[0])
        members.append(i)
    if len(members) < 2:
        return 0
    member_nodes = [nodes[sequence[i]['node']] for i in members]
    key = f"counters:{member_nodes[0]['index']}"
    nodes[key] = {'index': key, 'op': COUNTER_OP, 'module': member_nodes[0].get('module', ''),
                  'args': [m['args'][0] for m in member_nodes], 'kwargs': {'nodes': member_nodes},
                  'outputs': {'list': [m['outputs'] for m in member_nodes]},
                  'writes_arguments': list(range(len(member_nodes)))}
    storages = []
    for i in members:
        storages += [x for x in sequence[i]['storages'] if x not in storages]
    first = members[0]
    sequence[first] = {'node': key, 'kernel': None, 'count': 1, 'offsets': [], 'storages': storages}
    drop = set(members[1:])
    record['sequence'] = [stage for i, stage in enumerate(sequence) if i not in drop]
    return len(members)


def counter_batch(node, values):
    """The kernel of a counter batch (batch_counters): for i < count (= 1), buf_j[i] = buf_j[i] + c_j (int64)."""
    members = node['kwargs']['nodes']
    k = len(members)
    views = [tensor(values, m['args'][0]) for m in members]
    params = [f'%buf{j}: memref<1xi64>' for j in range(k)]
    lines = ['      %zero = arith.constant 0 : index', '      %one = arith.constant 1 : index']
    lines += [f"      %scalar{j} = arith.constant {int(m['args'][1])} : i64" for j, m in enumerate(members)]
    site = len(lines)
    lines.append('      scf.for %i = %zero to %count step %one {')
    for j in range(k):
        lines += [f'        %x{j} = memref.load %buf{j}[%i] : memref<1xi64>',
                  f'        %r{j} = arith.addi %x{j}, %scalar{j} : i64',
                  f'        memref.store %r{j}, %buf{j}[%i] : memref<1xi64>']
    lines += ['      }', '      gpu.return']
    text = ('module attributes {gpu.container_module} {\n  gpu.module @device {\n'
            f'    gpu.func @tensor_op({", ".join(params)}, %count: index) kernel {{\n' + '\n'.join(lines) +
            '\n    }\n  }\n}\n')
    contract = {'schema': 'kcert.source-contract/v1',
                'buffers': [{'argument': j, 'alignment': 8, 'readable': True, 'writable': True,
                             'initialized': [{'start': ['view_offset', j], 'length': ['constant', 8]}]} for j in range(k)],
                'scalars': [{'argument': k, 'lower': 0, 'upper': 1}],
                'separations': [[a, b] for a in range(k) for b in range(a + 1, k)]}
    return Kernel(family='elementwise', source=text.encode(), contract=contract, witness=witness([(8, True)] * k, [1]),
                  steps=[('loop.parallelize', [site], [1, 32], [])],
                  arguments=[('buffer', v['storage'], v['storage_offset']) for v in views] + [('integer', 1)],
                  notes={'op': 'counters', 'n': 1, 'in_place': True, 'operands': k, 'dtype': 'i64', 'args': []})


def _written_storages(node, values):
    out = node.get('outputs', {})
    names = [out['tensor']] if isinstance(out, dict) and 'tensor' in out else []
    for k in node.get('writes_arguments', []):      # positions, or 'self' for the first argument
        arg = node['args'][0 if k == 'self' else k] if isinstance(k, int) or k == 'self' else None
        if isinstance(arg, dict) and 'tensor' in arg:
            names.append(arg['tensor'])
    return [values[name]['storage'] for name in names]


def hoist_input_projections(record, nodes, values):
    """Batch each RNN layer's input projections x_t W_ih^T + b_ih (one addmm per timestep, independent of the
    recurrence) into one addmm over all timesteps, M = T * B (RNN step 1a; study/compiler_requests/rnn-step1).

    A group is two or more addmm stages (three tensor arguments, no alpha/beta) with the same mat1 storage, mat1
    shape [B, K] and row stride s, and the same weight and bias views, such that
      - every mat1 view is [B, K] / [s, 1] with s and every offset (relative to the lowest, off0) multiples of K:
        all of them are rows of one row-major [R, K] matrix at off0, R = the highest row read + 1, which lies in
        the mat1 storage;
      - no stage at or after the group's first position writes the mat1, weight or bias storage (the batched
        addmm reads them all at that position, earlier than every member but the first);
      - each member's output is a fresh contiguous [B, N] buffer at offset 0 that only that member writes, that is
        no model output and no bound (parameter, input, buffer, state) storage, and whose every view is [B, w] /
        [N, 1] at a column offset with offset + w <= N (columns of the rows the member writes).
    The batched addmm (node and storage `hoist:<first node>`, [R, N]) runs at the first member's position and the
    other members are dropped; every view of each member's output is remapped to its rows there (offset
    row0 * N + column offset, stride [row step * N, 1]), so its consumers read the same words at strided addresses.
    Each output element is the same FP32 dot from +0 in increasing k, then + bias: the stage stays 'ordered' and
    every later stage's words are bitwise unchanged (hoist_check.py). Returns the number of groups hoisted."""
    import collections
    sequence = record['sequence']
    writers = collections.defaultdict(list)          # storage -> sequence indices whose node writes it
    for i, stage in enumerate(sequence):
        for name in _written_storages(nodes[stage['node']], values):
            writers[name].append(i)
    by_storage = collections.defaultdict(list)       # storage -> value names viewing it
    for name, v in values.items():
        by_storage[v.get('storage')].append(name)
    pinned = {values[name]['storage'] for name in refs_of(record.get('outputs'))} | \
        {values[name]['storage'] for name in refs_of(record.get('state_after'))} | \
        {v.get('storage') for v in values.values() if v.get('label')}
    groups = collections.defaultdict(list)
    for i, stage in enumerate(sequence):
        node = nodes[stage['node']]
        if node['op'] != 'aten.addmm.default' or len(node['args']) != 3 or node['kwargs'] or \
                not all(isinstance(x, dict) and 'tensor' in x for x in node['args']):
            continue
        bias, a, w = (values[x['tensor']] for x in node['args'])
        if a['dtype'] != 'torch.float32' or len(a['shape']) != 2 or a['stride'][1:] != [1]:
            continue
        key = (a['storage'], tuple(a['shape']), a['stride'][0],
               w['storage'], w['storage_offset'], tuple(w['shape']), tuple(w['stride']),
               bias['storage'], bias['storage_offset'], tuple(bias['shape']), tuple(bias['stride']))
        groups[key].append(i)
    hoisted, drop = 0, set()
    replace = {}
    for key, members in groups.items():
        if len(members) < 2:
            continue
        first = members[0]
        a_views = [values[nodes[sequence[i]['node']]['args'][1]['tensor']] for i in members]
        b, k = a_views[0]['shape']
        s = a_views[0]['stride'][0]
        off0 = min(v['storage_offset'] for v in a_views)
        if not s or s % k or any((v['storage_offset'] - off0) % k for v in a_views):
            continue
        if any(j >= first for storage in (key[0], key[3], key[7]) for j in writers[storage]):
            continue
        row_step = s // k
        rows = max((v['storage_offset'] - off0) // k + (b - 1) * row_step for v in a_views) + 1
        if off0 + rows * k > record['storages'][key[0]]['elements']:
            continue
        outs = [values[nodes[sequence[i]['node']]['outputs']['tensor']] for i in members]
        n = outs[0]['shape'][1]
        if any(o['dtype'] != 'torch.float32' or list(o['shape']) != [b, n] or not contiguous(o['shape'], o['stride'])
               or o['storage_offset'] or writers[o['storage']] != [i] or o['storage'] in pinned
               for o, i in zip(outs, members)) or len({o['storage'] for o in outs}) != len(outs):
            continue
        views = []
        for o in outs:          # every view of each output buffer: rows [B, w] / [N, 1] at a column offset < N
            for name in by_storage[o['storage']]:
                v = values[name]
                shape, stride = list(v['shape']), list(v['stride'])
                if len(shape) != 2 or shape[0] != b or (b > 1 and stride[0] != n) or stride[1] != 1 or \
                        v['storage_offset'] + shape[1] > n:
                    views = None
                    break
                views.append(name)
            if views is None:
                break
        if views is None:
            continue
        storage = f"hoist:{nodes[sequence[first]['node']]['index']}"
        record['storages'][storage] = {'dtype': 'torch.float32', 'elements': rows * n}
        anchor = nodes[sequence[first]['node']]
        a_name, c_name = f'{storage}:a', f'{storage}:c'
        values[a_name] = {key_: v_ for key_, v_ in a_views[0].items() if key_ != 'label'}
        values[a_name].update(shape=[rows, k], stride=[k, 1], storage_offset=off0)
        values[c_name] = {'dtype': 'torch.float32', 'shape': [rows, n], 'stride': [n, 1], 'storage': storage,
                          'storage_offset': 0}
        for i, o, av in zip(members, outs, a_views):
            row0 = (av['storage_offset'] - off0) // k
            for name in by_storage[o['storage']]:
                v = values[name]
                values[name] = dict(v, storage=storage, storage_offset=row0 * n + v['storage_offset'],
                                    stride=[row_step * n, 1] if b > 1 else list(v['stride']))
            replace[o['storage']] = storage
        node = {'index': storage, 'op': 'aten.addmm.default', 'module': anchor.get('module', ''),
                'args': [anchor['args'][0], {'tensor': a_name}, anchor['args'][2]], 'kwargs': {},
                'outputs': {'tensor': c_name}, 'writes_arguments': [], 'hoisted': [sequence[i]['node'] for i in members]}
        nodes[storage] = node
        sequence[first] = {'node': storage, 'kernel': None, 'count': rows * n, 'offsets': [],
                           'storages': [key[7], a_views[0]['storage'], key[3], storage]}
        drop.update(members[1:])
        hoisted += 1
    record['sequence'] = [dict(stage, storages=[replace.get(x, x) for x in stage['storages']])
                          for i, stage in enumerate(sequence) if i not in drop]
    return hoisted


def _single_tensor(argument):
    return argument['tensor'] if isinstance(argument, dict) and 'tensor' in argument else None


def split_concat_recurrence(record, nodes, values):
    """Rewrite a single-state concat RNN (A100 L3 #34, issue #1368) whose timestep t is

        c_t = cat([x_t, h_t], 1);  p_t = addmm(b, c_t, W^T);  h_{t+1} = tanh(p_t);  o_t = addmm(b_o, h_{t+1}, W_o^T)

    and whose output is stack([o_0 .. o_{T-1}], 0) into
      - a pack of W_x = W[:, :I] (aten.clone of the column slice; W's rows are I + H words apart),
      - gx = addmm(b, X, W_x^T) over all timesteps, X = the x_t as one row-major [T * B, I] matrix,
      - per timestep one family_rnnstep.RNN_STEP_OP stage: h_{t+1} = tanh(h_t W_h^T + gx_t) with W_h^T the view of
        W[:, I:] (stride [1, I + H]), into row block t of one [T * B, H] buffer,
      - out = addmm(b_o, Hs, W_o^T) over that buffer, written straight into the stack's output storage.
    Every stage is lowered by the sealed compiler (pointwise clone, the GEMM families, family_rnnstep). The FP32 sum
    of each i2h output is split into the x part (with the bias) and the h part: a reordering of the model's sum,
    gated by the model's strict confirmation like any 'reordered' plan.

    Conditions: the steps form one chain (step t's h_t is step t-1's tanh output; h_0 any [B, H] row-major view
    nothing writes); every step uses the same W, b, W_o and b_o views; the x_t are consecutive row blocks of one
    storage; c_t, p_t, h_{t+1} and o_t are fresh contiguous buffers each read only inside its step (h_{t+1}: by o_t's
    addmm and the next cat) and none is a model output or a bound storage; the stack is the model output, contiguous,
    and the last stage. Returns the number of recurrences rewritten (0 or 1)."""
    import collections
    import family_rnnstep
    sequence = record['sequence']
    readers = collections.defaultdict(set)           # storage -> node indices reading it
    writers = collections.defaultdict(set)
    for stage in sequence:
        node = nodes[stage['node']]
        for a in node.get('args', []):
            for name in ([_single_tensor(x) for x in a] if isinstance(a, list) else [_single_tensor(a)]):
                if name is not None:
                    readers[values[name]['storage']].add(node['index'])
        for name in _written_storages(node, values):
            writers[name].add(node['index'])
    outputs = refs_of(record.get('outputs'))
    if len(outputs) != 1:
        return 0
    pinned = {values[name]['storage'] for name in refs_of(record.get('state_after'))} | \
        {v.get('storage') for v in values.values() if v.get('label')}
    order = []
    for stage in sequence:
        if not order or order[-1] != stage['node']:
            order.append(stage['node'])
    if not order or nodes[order[-1]]['op'] != 'aten.stack.default':
        return 0
    stack = nodes[order[-1]]
    if list(stack['args'][1:]) not in ([], [0]) or stack['kwargs'] or _single_tensor(stack['outputs']) != outputs[0]:
        return 0
    body = order[:-1]
    if len(body) % 4 or not body:
        return 0
    steps = len(body) // 4
    stacked = [_single_tensor(a) for a in stack['args'][0]]
    if len(stacked) != steps:
        return 0

    def fresh(name, reader_nodes):
        v = values[name]
        return v['dtype'] == 'torch.float32' and contiguous(v['shape'], v['stride']) and v['storage_offset'] == 0 and \
            v['storage'] not in pinned and readers[v['storage']] <= set(reader_nodes) and len(writers[v['storage']]) == 1

    key, x_views, h0 = None, [], None
    for t in range(steps):
        cat, i2h, act, h2o = (nodes[i] for i in body[4 * t:4 * t + 4])
        if (cat['op'], i2h['op'], act['op'], h2o['op']) != ('aten.cat.default', 'aten.addmm.default',
                                                             'aten.tanh.default', 'aten.addmm.default'):
            return 0
        if len(cat['args']) != 2 or cat['args'][1] not in (1, -1) or len(cat['args'][0]) != 2 or cat['kwargs']:
            return 0
        x_name, h_name = (_single_tensor(a) for a in cat['args'][0])
        c_name = _single_tensor(cat['outputs'])
        if len(i2h['args']) != 3 or i2h['kwargs'] or len(h2o['args']) != 3 or h2o['kwargs'] or len(act['args']) != 1:
            return 0
        b_name, a_name, w_name = (_single_tensor(a) for a in i2h['args'])
        p_name, n_name = _single_tensor(i2h['outputs']), _single_tensor(act['outputs'])
        bo_name, ho_name, wo_name = (_single_tensor(a) for a in h2o['args'])
        o_name = _single_tensor(h2o['outputs'])
        if None in (x_name, h_name, c_name, b_name, w_name, p_name, n_name, bo_name, wo_name, o_name) or \
                a_name != c_name or _single_tensor(act['args'][0]) != p_name or ho_name != n_name or o_name != stacked[t]:
            return 0
        x, w = values[x_name], values[w_name]
        step_key = tuple(json.dumps({k_: values[n][k_] for k_ in ('storage', 'storage_offset', 'shape', 'stride')},
                                    sort_keys=True) for n in (b_name, w_name, bo_name, wo_name))
        if key is None:
            key = step_key
        elif step_key != key:
            return 0
        if t == 0:
            h0 = h_name
        elif h_name != previous_h:
            return 0
        nxt = body[4 * t + 4] if t + 1 < steps else None
        if not (fresh(c_name, [i2h['index']]) and fresh(p_name, [act['index']]) and
                fresh(n_name, [h2o['index']] + ([nxt] if nxt is not None else [])) and fresh(o_name, [stack['index']])):
            return 0
        x_views.append(x)
        previous_h = n_name
    b, i = x_views[0]['shape']
    hv = values[h0]
    w = values[w_name]
    h = hv['shape'][1] if len(hv['shape']) == 2 else None
    if h is None or hv['shape'][0] != b or not contiguous(hv['shape'], hv['stride']) or writers[hv['storage']]:
        return 0
    if w['shape'] != [i + h, h] or w['stride'] != [1, i + h] or w['storage_offset']:
        return 0
    off0 = x_views[0]['storage_offset']
    if any(list(x['shape']) != [b, i] or not contiguous(x['shape'], x['stride']) or x['storage'] != x_views[0]['storage']
           or x['storage_offset'] != off0 + t * b * i for t, x in enumerate(x_views)) or writers[x_views[0]['storage']]:
        return 0
    out = values[outputs[0]]
    o = values[wo_name]['shape'][1]
    if out['shape'] != [steps, b, o] or not contiguous(out['shape'], out['stride']) or out['storage_offset']:
        return 0
    if writers[w['storage']] or writers[values[b_name]['storage']] or writers[values[bo_name]['storage']] or \
            writers[values[wo_name]['storage']]:
        return 0
    # the new storages, views and nodes
    first = body[0]
    tag = f'rnn:{first}'
    record['storages'].update({f'{tag}:wx': {'dtype': 'torch.float32', 'elements': h * i},
                               f'{tag}:gx': {'dtype': 'torch.float32', 'elements': steps * b * h},
                               f'{tag}:h': {'dtype': 'torch.float32', 'elements': steps * b * h}})

    def view(name, storage, offset, shape, stride):
        values[name] = {'dtype': 'torch.float32', 'storage': storage, 'storage_offset': offset, 'shape': shape,
                        'stride': stride}
        return {'tensor': name}

    module = nodes[first].get('module', '')
    new = []
    pack = {'index': f'{tag}:pack', 'op': 'aten.clone.default', 'module': module,
            'args': [view(f'{tag}:w_x', w['storage'], 0, [h, i], [i + h, 1])], 'kwargs': {},
            'outputs': view(f'{tag}:wx', f'{tag}:wx', 0, [h, i], [i, 1]), 'writes_arguments': []}
    new.append((pack, h * i, [w['storage'], f'{tag}:wx']))
    gx = {'index': f'{tag}:gx', 'op': 'aten.addmm.default', 'module': module,
          'args': [{'tensor': b_name}, view(f'{tag}:x', x_views[0]['storage'], off0, [steps * b, i], [i, 1]),
                   view(f'{tag}:wx_t', f'{tag}:wx', 0, [i, h], [1, i])], 'kwargs': {},
          'outputs': view(f'{tag}:gx', f'{tag}:gx', 0, [steps * b, h], [h, 1]), 'writes_arguments': []}
    new.append((gx, steps * b * h, [values[b_name]['storage'], x_views[0]['storage'], f'{tag}:wx', f'{tag}:gx']))
    view(f'{tag}:w_h', w['storage'], i, [h, h], [1, i + h])
    for t in range(steps):
        h_in = {'tensor': h0} if t == 0 else view(f'{tag}:h{t - 1}', f'{tag}:h', (t - 1) * b * h, [b, h], [h, 1])
        node = {'index': f'{tag}:step{t}', 'op': family_rnnstep.RNN_STEP_OP, 'module': module,
                'args': [h_in, {'tensor': f'{tag}:w_h'}, view(f'{tag}:gx{t}', f'{tag}:gx', t * b * h, [b, h], [h, 1])],
                'kwargs': {}, 'outputs': view(f'{tag}:out{t}', f'{tag}:h', t * b * h, [b, h], [h, 1]),
                'writes_arguments': []}
        new.append((node, b * h, [values[h_in['tensor']]['storage'], w['storage'], f'{tag}:gx', f'{tag}:h']))
    project = {'index': f'{tag}:h2o', 'op': 'aten.addmm.default', 'module': module,
               'args': [{'tensor': bo_name}, view(f'{tag}:hs', f'{tag}:h', 0, [steps * b, h], [h, 1]), {'tensor': wo_name}],
               'kwargs': {}, 'outputs': view(f'{tag}:o', out['storage'], 0, [steps * b, o], [o, 1]),
               'writes_arguments': []}
    new.append((project, steps * b * o, [values[bo_name]['storage'], f'{tag}:h', values[wo_name]['storage'],
                                         out['storage']]))
    for node, _, _ in new:
        nodes[node['index']] = node
    record['sequence'] = [{'node': node['index'], 'kernel': None, 'count': count, 'offsets': [], 'storages': storages}
                          for node, count, storages in new]
    record['concat_recurrence'] = {'steps': steps, 'batch': b, 'input': i, 'hidden': h, 'output': o,
                                   'replaced_nodes': len(order)}
    return 1


def refs_of(tree):
    """Value names of a nested output/state structure (runner.refs, without importing runner)."""
    if isinstance(tree, dict):
        if 'tensor' in tree:
            return [tree['tensor']]
        return [name for item in (tree.get('tuple', tree.get('list')) if ('tuple' in tree or 'list' in tree)
                                  else tree.values()) for name in refs_of(item)]
    if isinstance(tree, (list, tuple)):
        return [name for item in tree for name in refs_of(item)]
    return []
