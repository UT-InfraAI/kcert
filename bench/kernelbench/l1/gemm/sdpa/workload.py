"""KernelBench L1 #97, ``scaled_dot_product_attention(Q, K, V)``, as a nine-stage KDSL source pipeline (#426).

The pinned Model takes FP32 ``Q, K, V`` of shape ``[32, 32, 512, 1024]`` from ``torch.rand``, with no mask,
no dropout and the default scale ``1/sqrt(1024) = 2^-5``. The ``32 * 32 = 1024`` (batch, head) pairs are
flattened into ``R = 1024 * 512`` rows: Q, K, V and O are row-major ``[R, D]``, the scores S, the scaled
scores X and the probabilities P are row-major ``[R, L]`` with ``L = 512`` and ``D = 1024``. Row ``r``
belongs to pair ``r / L``.

| Stage | Source | Computation |
| --- | --- | --- |
| 0 ``qk`` | ordered GEMM, transposed and batched B (#411) | ``S[r, c] = fma-chain_k Q[r, k] * K[(r/L)*L + c, k]`` from +0, k ascending |
| 1 ``scale`` | pointwise | ``X[i] = S[i] * 0x3D000000`` (``2^-5``, one strict nearest-even product) |
| 2-7 | the online-partials Softmax (#365) at the tree ``(R, L, 16, 16, 2)`` | ``P = softmax(X)`` per row, ``fp32-exp-approx/v1`` |
| 8 ``pv`` | ordered GEMM, batched B (#411) | ``O[r, d] = fma-chain_j P[r, j] * V[(r/L)*L + j, d]`` from +0, j ascending |

The GEMM sources are the unchanged ``LayoutShape`` forms of ``bench/kernelbench/l1/gemm/gemm_layouts`` and
the Softmax stages are the unchanged sources of ``bench/kernelbench/l1/norm/softmax/online/workload.py``.
Every operation is one nearest-even FP32 operation fixed by the source (the GEMMs use ``math.fma``).

The h100@v0 wgmma forms (#1052, ``wgmma``) are composed from existing stages only:
- ``'inkernel'``: the nine stages of the split pipeline (#433) unchanged; qk and pv are mapped by
  ``contraction.tf32_wgmma [grid] ["presplit-inkernel"]`` instead of ``contraction.split_tf32_mma`` (their
  contracts with every buffer 16-byte aligned, ``presplit_inkernel.aligned_contract``);
- ``'presplit'``: thirteen stages. Before each GEMM, two exact pre-split stages
  (``kernelbench_tf32_wgmma/presplit.py``, the wide pre-pass) write the hi/lo workspaces of its operands, and
  the GEMM is the batched pre-split GEMM (``presplit_gemm.py``, ``batch_rows = L``) mapped by
  ``contraction.tf32_wgmma [grid] ["presplit"]``: W_Q is Q row-major (``'a'``), W_K the batched TN B K
  (``'tn'``, the stack of the pairs' [L, D] blocks), W_P is P (``'a'``) and W_V the batched NN B V
  (``'bnn'``, G = D). The workspaces are allocations 13 to 16 and caller arguments 15 to 18 (after the two
  scalars, so every other stage binds as before).
"""
from __future__ import annotations

import copy
import json
from pathlib import Path
import struct

from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
from bench.kernelbench.l1.gemm.split_tf32.workload import SplitShape
from bench.kernelbench.l1.norm.softmax.online import workload as softmax
from bench.kernelbench.l1.gemm.tf32_wgmma.presplit import Presplit, POISON as PRESPLIT_POISON
from bench.kernelbench.l1.gemm.tf32_wgmma.presplit_gemm import PresplitGemmShape
from bench.kernelbench.l1.gemm.tf32_wgmma.presplit_inkernel import aligned_contract

PACKAGE = Path(__file__).resolve().parent
UPSTREAM_FILE = '97_ScaledDotProductAttention.py'
SCALE_BITS = 0x3D000000  # 2^-5 = 1/sqrt(1024), exact
STAGES = ('qk', 'scale') + softmax.STAGES + ('pv',)
NAMES = ('q', 'k', 'v', 's', 'x', 'pm', 'ps', 'qmax', 'maximum', 't', 'inverse', 'p', 'o')
ROWS_ARGUMENT, COUNT_ARGUMENT = 13, 14
GUARD = 16
# Softmax argument positions -> shared allocation (x, pm, ps, q, maximum, t, inverse, y) and scalars.
_SOFTMAX = {0: 4, 1: 5, 2: 6, 3: 7, 4: 8, 5: 9, 6: 10, 7: 11, 8: ROWS_ARGUMENT, 9: COUNT_ARGUMENT}
PATTERNS = ([0], [0], [0], [0x3c], [0x3d]) + softmax.PATTERNS[1:7] + ([0xa5], [0xa6])
# The h100@v0 wgmma forms (#1052).
WGMMA_FORMS = ('presplit', 'inkernel')
WGMMA_REQUEST = {'presplit': 'presplit', 'inkernel': 'presplit-inkernel'}
PRESPLIT_STAGES = ('presplit_q', 'presplit_k', 'qk', 'scale') + softmax.STAGES + ('presplit_p', 'presplit_v', 'pv')
WORKSPACE_NAMES = ('wq', 'wk', 'wp', 'wv')
WQ, WK, WP, WV = 15, 16, 17, 18      # caller arguments of the workspaces (allocations 13 to 16)
WORKSPACE_ALLOCATIONS = (13, 14, 15, 16)
PRESPLIT_PRODUCERS = {'qk': [{'stage': 0}, {'stage': 1}, None, None, None, None],
                      'pv': [{'stage': 10}, {'stage': 11}, None, None, None, None]}


class Shape:
    """``pairs`` (batch, head) pairs of ``length`` positions and head dimension ``dim``; Softmax tree tail."""

    def __init__(self, pairs, length, dim, steps=16, lanes=16, rows2=2, model_shape=None, split=False, wgmma=None,
                 prepass_width=8):
        self.pairs, self.length, self.dim = pairs, length, dim
        self.rows = pairs * length
        self.tree = (self.rows, length, steps, lanes, rows2)
        softmax.dimensions(*self.tree)
        self.model_shape = tuple(model_shape) if model_shape else (pairs, 1, length, dim)
        if self.model_shape[0] * self.model_shape[1] != pairs or self.model_shape[2:] != (length, dim):
            raise ValueError('model shape differs from the flattened pairs')
        # split: qk and pv are the split-TF32 sources (#433) of the same layouts
        # wgmma: the h100@v0 forms (#1052) of the split pipeline, 'inkernel' or 'presplit'
        if wgmma is not None:
            if wgmma not in WGMMA_FORMS:
                raise ValueError(f'unknown wgmma form {wgmma!r}: one of {WGMMA_FORMS}')
            if length % 128:
                raise ValueError('a batched wgmma GEMM needs a multiple of 128 rows per pair (a block tile lies in one '
                                 'pair)')
            split = True
        self.split, self.wgmma, self.prepass_width = split, wgmma, prepass_width
        gemm = SplitShape if split else LayoutShape
        self.qk = gemm(self.rows, length, dim, 'sdpa_qk', b_transposed=True, batch_rows=length)
        self.pv = gemm(self.rows, dim, length, 'sdpa_pv', batch_rows=length)
        if wgmma == 'presplit':
            # The four exact pre-split stages and the two batched pre-split GEMMs. D and L are multiples of 4, so
            # there are no leading zero terms (presplit.lead).
            if dim % 4 or length % 4:
                raise ValueError('the pre-split form needs D and L multiples of 4')
            w = prepass_width
            self.presplit_q = Presplit(self.rows, dim, 'a', width=w)
            self.presplit_k = Presplit(self.rows, dim, 'tn', width=w)
            self.presplit_p = Presplit(self.rows, length, 'a', width=w)
            self.presplit_v = Presplit(pairs * dim, length, 'bnn', group=dim, width=w)
            self.qk_gemm = PresplitGemmShape(self.rows, length, dim, 'sdpa_qk_presplit', batch_rows=length)
            self.pv_gemm = PresplitGemmShape(self.rows, dim, length, 'sdpa_pv_presplit', batch_rows=length)

    @property
    def stages(self):
        """The stage names, in pipeline order."""
        return PRESPLIT_STAGES if self.wgmma == 'presplit' else STAGES

    @property
    def producers(self):
        """The producer declarations of the budget stages, by stage name."""
        return PRESPLIT_PRODUCERS if self.wgmma == 'presplit' else SPLIT_PRODUCERS

    @property
    def names(self):
        """The allocation names."""
        return NAMES + (WORKSPACE_NAMES if self.wgmma == 'presplit' else ())

    def budget_stages(self):
        """The names of the budget (TF32 policy) stages."""
        return ('qk', 'pv') if self.split else ()

    def workspace_allocations(self):
        """The allocations of W_Q, W_K, W_P and W_V (the 'presplit' form)."""
        return WORKSPACE_ALLOCATIONS if self.wgmma == 'presplit' else ()

    def presplits(self):
        """(stage name, Presplit, operand allocation, workspace argument) of the pre-split stages."""
        return (('presplit_q', self.presplit_q, 0, WQ), ('presplit_k', self.presplit_k, 1, WK),
                ('presplit_p', self.presplit_p, 11, WP), ('presplit_v', self.presplit_v, 2, WV))

    def key(self):
        key = [self.pairs, self.length, self.dim, *self.tree[2:]]
        return key + [self.wgmma, self.prepass_width] if self.wgmma else key

    @property
    def count(self):
        return self.rows * self.length

    def sizes(self):
        """Bytes of the thirteen shared allocations."""
        sm = softmax.allocation_sizes(*self.tree)
        d = self.rows * self.dim * 4
        sizes = [d, d, d, self.count * 4] + sm[:7] + [sm[7], d]
        if self.wgmma == 'presplit':   # W_Q, W_K, W_P, W_V
            sizes += [4 * p.workspace for _, p, _, _ in self.presplits()]
        return sizes

    def bindings(self):
        """Stage argument -> shared caller argument (or literal index)."""
        a = lambda i: {'argument': i}
        scale = [a(3), a(4), a(COUNT_ARGUMENT)]
        sm = [[a(_SOFTMAX[i]) for i in stage] for stage in softmax.BINDINGS]
        if self.wgmma == 'presplit':
            pre = {name: p.bindings(operand, workspace) for name, p, operand, workspace in self.presplits()}
            qk = [a(WQ), a(WK), a(3), a(ROWS_ARGUMENT), {'index': self.length}, {'index': self.dim}]
            pv = [a(WP), a(WV), a(12), a(ROWS_ARGUMENT), {'index': self.dim}, {'index': self.length}]
            return ([pre['presplit_q'], pre['presplit_k'], qk, scale] + sm +
                    [pre['presplit_p'], pre['presplit_v'], pv])
        qk = [a(0), a(1), a(3), a(ROWS_ARGUMENT), {'index': self.length}, {'index': self.dim}]
        pv = [a(11), a(2), a(12), a(ROWS_ARGUMENT), {'index': self.dim}, {'index': self.length}]
        return [qk, scale] + sm + [pv]

    def scale_source(self):
        n = self.count
        return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @sdpa_scale(%s: memref<{n}xf32>, %x: memref<{n}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %factor = arith.constant 0x{SCALE_BITS:08X} : f32
      scf.for %index = %zero to %count step %one {{
        %v = memref.load %s[%index] : memref<{n}xf32>
        %scaled = arith.mulf %v, %factor : f32
        memref.store %scaled, %x[%index] : memref<{n}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''.encode()

    def scale_contract(self):
        size = self.count * 4
        return {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 2, 'lower': 0, 'upper': self.count}],
                'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', size]}]},
                            {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'separations': [[0, 1]]}

    def sources(self):
        if self.wgmma == 'presplit':
            return ((self.presplit_q.source(), self.presplit_k.source(), self.qk_gemm.source(), self.scale_source())
                    + softmax.sources(*self.tree) +
                    (self.presplit_p.source(), self.presplit_v.source(), self.pv_gemm.source()))
        return (self.qk.source(), self.scale_source()) + softmax.sources(*self.tree) + (self.pv.source(),)

    def contracts(self):
        if self.wgmma == 'presplit':
            return ((self.presplit_q.contract(), self.presplit_k.contract(), self.qk_gemm.contract(),
                     self.scale_contract()) + softmax.contracts(*self.tree) +
                    (self.presplit_p.contract(), self.presplit_v.contract(), self.pv_gemm.contract()))
        if self.wgmma == 'inkernel':   # the TMA maps need 16-byte aligned buffers
            return ((aligned_contract(self.qk.contract()), self.scale_contract()) + softmax.contracts(*self.tree) +
                    (aligned_contract(self.pv.contract()),))
        return (self.qk.contract(), self.scale_contract()) + softmax.contracts(*self.tree) + (self.pv.contract(),)

    def shared_caller(self, active=0):
        """Compact caller: thirteen allocations, then active rows and active score elements.

        Inputs and workspace are fixed patterns: the pipeline checker requires every read region to be
        initialized at setup."""
        allocations = []
        for identity, size in enumerate(self.sizes()):
            pattern = (list(struct.pack('<f', (0.5, 0.25, 0.75)[identity])) if identity < 3 else
                       PATTERNS[identity] if identity < 13 else [PRESPLIT_POISON])
            allocations.append({'identity': identity, 'base': (identity + 1) << 36,
                                'virtual_base': (identity + 1) << 36, 'size': size + GUARD, 'live': True,
                                'readable': True, 'writable': identity > 2,
                                'buffer': {'kind': 'segments', 'segments': [
                                    {'size': size, 'buffer': {'kind': 'pattern', 'bytes': pattern}},
                                    {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [0xd0 + identity]}}]}})
        return {'arguments': [{'allocation': i} for i in range(13)]
                + [{'integer': active}, {'integer': active * self.length}]
                + [{'allocation': i} for i in range(13, len(allocations))],
                'allocations': allocations}

    def stage_witness(self, caller, stage):
        bindings = self.bindings()[stage]
        return {'arguments': [copy.deepcopy(caller['arguments'][b['argument']]) if 'argument' in b
                              else {'integer': b['index']} for b in bindings],
                'allocations': copy.deepcopy(caller['allocations'])}

    def dense_caller(self, q, k, v, active=None):
        """Small dense caller with explicit FP32 inputs (numpy float32 arrays of R*D words)."""
        active = self.rows if active is None else active
        caller = self.shared_caller(active)
        for entry, words in zip(caller['allocations'], (q, k, v) + (None,) * (len(caller['allocations']) - 3)):
            segments = entry.pop('buffer')['segments']
            data = bytearray()
            for segment in segments:
                pattern = bytes(segment['buffer']['bytes'])
                data += (pattern * segment['size'])[:segment['size']]
            if words is not None:
                payload = words.astype('<f4').tobytes()
                data[:len(payload)] = payload
            entry['bytes'] = list(data)
        return caller


ORIGINAL = Shape(1024, 512, 1024, model_shape=(32, 32, 512, 1024))
# The split-TF32 variant (#433): qk and pv are a100-tf32-mma/v1 budget stages of a mixed pipeline. Their
# declared producers: qk reads the caller's Q and K; pv reads P from the normalize stage (7) and V from the caller.
ORIGINAL_SPLIT = Shape(1024, 512, 1024, model_shape=(32, 32, 512, 1024), split=True)
SPLIT_PRODUCERS = {'qk': ['caller', 'caller', None, None, None, None],
                   'pv': [{'stage': 7}, 'caller', None, None, None, None]}
# The h100@v0 wgmma forms of the split pipeline (#1052).
ORIGINAL_WGMMA = {form: Shape(1024, 512, 1024, model_shape=(32, 32, 512, 1024), wgmma=form) for form in WGMMA_FORMS}
# Smallest modeled shape: two pairs of 32 positions, head dimension 32; tree (64, 32, 2, 16, 1).
SMALL = Shape(2, 32, 32, steps=2, lanes=16, rows2=1)


def oracle(shape, q, k, v):
    """Independent NumPy trace of the nine stages (small shapes): S, X, the Softmax buffers and O."""
    import numpy as np
    from bench.kernelbench.l1.norm.softmax.online.workload import fma
    R, L, D = shape.rows, shape.length, shape.dim
    q, k, v = (np.asarray(a, dtype=np.float32).reshape(R, D) for a in (q, k, v))
    s = np.zeros((R, L), dtype=np.float32)
    for r in range(R):
        base = (r // L) * L
        acc = np.zeros(L, dtype=np.float32)
        for kk in range(D):
            acc = fma(np.full(L, q[r, kk], dtype=np.float32), k[base:base + L, kk], acc)
        s[r] = acc
    x = (s * np.float32(2.0 ** -5)).astype(np.float32)
    pm, ps, qm, maximum, t, inverse, p = softmax.oracle(x.reshape(-1).view(np.uint32), shape.tree)
    p = p.reshape(R, L)
    o = np.zeros((R, D), dtype=np.float32)
    for r in range(R):
        base = (r // L) * L
        acc = np.zeros(D, dtype=np.float32)
        for j in range(L):
            acc = fma(np.full(D, p[r, j], dtype=np.float32), v[base + j], acc)
        o[r] = acc
    return {'s': s, 'x': x, 'pm': pm, 'ps': ps, 'qmax': qm, 'maximum': maximum, 't': t, 'inverse': inverse,
            'p': p, 'o': o}


def save(directory, shape=SMALL):
    directory = Path(directory)
    caller = shape.shared_caller()
    for index, (name, source, contract) in enumerate(zip(STAGES, shape.sources(), shape.contracts())):
        target = directory / name
        target.mkdir(parents=True, exist_ok=True)
        target.joinpath('source.mlir').write_bytes(source)
        target.joinpath('contract.json').write_text(json.dumps(contract, indent=2) + '\n')
        target.joinpath('witness.json').write_text(json.dumps(shape.stage_witness(caller, index), indent=2) + '\n')
