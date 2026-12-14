#!/usr/bin/env python3
"""The pre-rounded, flag-gated TF32 convolution pipeline (design G2).

Stage 2 is the convolution source of workload.py, compiled with `contraction.tf32_window_prerounded [grid]`
(emit/Tf32ConvPrinter.v, `tp_native_plan_of`; machine spec/machine/Tf32ConvFlagged.v). Its input view holds
N + 1 words and its weight view K_w + 1 words: the data at [0, N) and a flag word at N, which never overlaps a
data word. The kernel reads both flag words once. When both are 1.0 (0x3f800000) every tile runs the fast tile
loop (staged words read as they are: no rounding pass, no guard fold, no vote, no fallback); otherwise every tile
runs the earlier guarded kernel on the same words. Its contract (kcert.source-contract/v2) carries the two flagged
premises (spec/problem/ValuePremise.v, `flag_premise_valid`): when the flag word of a view is 1.0, every word of
the view is a tf32-rna/v1 fixed point with |x| < 2^56.

The exact stages before it write the workspaces, every call, for each operand U (the input and the weight) of n
words:

- the flag stages F_1..F_k: F_1[c] = 1.0 if every word U[(c + j*C_1) mod n], j < FANIN, rounds (tf32-rna/v1) to a
  word with magnitude bits below 0x5b800000, else +0.0; F_i[c] = 1.0 if every F_{i-1}[(c + j*C_i) mod C_{i-1}] is
  1.0, else +0.0; C_i = ceil(C_{i-1} / FANIN), the last level one word. Each iteration reads FANIN words and stores
  one word at its loop index (the straight-line body `loop.parallelize` admits; an in-stage reduction is not);
- the rounding stage R: U'[i] = rna(U[i]) for i < n and U'[n] = F_k[0]. So the flag is rewritten every call:
  set, or cleared to +0.0. A stale flag cannot survive a call.

A rounded word is always a tf32-rna/v1 fixed point (Tf32Numerics.tf32_rna_word_tf32, tf32_rna_word_fixed), so
the flag is exactly the conjunction of the premise over the data words. That the exact stages write these words
(and so establish the flagged premises) is not proved: it is the trust boundary of the pipeline (as
PresplitStage.presplit_written is for the H100 pre-split pipeline), checked natively and word for word against the
host model by tf32_prerounded_check.py. The composition with the convolution is proved
(analyses/numerics/Tf32ConvPrerounded.v): the source chain and the budget over U' are those over U.

Bitwise identity with today's kernel: with the flags set, the fast path's instructions read the words the earlier
kernel's instructions read after its rounding pass, so outputs are bitwise equal. A raw word whose magnitude lies in
[2^56 - 2^43, 2^56) passes the earlier guard but rounds to 2^56 (ValuePremise.flag_band_rounds_out): its flag is
clear and the tiles that read it take the earlier guarded kernel on the rounded words, which falls back to the
exact source chain where today's kernel on the raw words takes its native chain. Both are within the contract;
outside that band the outputs are bitwise equal to today's kernel in every case.

Pipeline caller arguments: 0 input (N), 1 weight (K_w), then for the input the flag levels and X' (N + 1), then
for the weight the flag levels and W' (K_w + 1), then the output and the row count.
"""
from __future__ import annotations

import math
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv_standard import workload  # noqa: E402
from bench.kernelbench.l1.conv.conv_standard.workload import GUARD, POISON, POLICY  # noqa: E402

PASS = 'contraction.tf32_window_prerounded'
FANIN = 256
BLOCK = 256
FLAG = 0x3F800000
GUARD_LIMIT = 0x5B800000
RNA_CONSTANTS = [('magnitude', 'arith.constant 2147483647 : i32'), ('infinity', 'arith.constant 2139095040 : i32'),
                 ('half', 'arith.constant 4096 : i32'), ('keep', 'arith.constant -8192 : i32'),
                 ('canonical', 'arith.constant 2143289344 : i32')]


def rna(word):
    """tf32-rna/v1 of one binary32 word (Tf32Numerics.tf32_rna_word)."""
    return 0x7FC00000 if (word & 0x7FFFFFFF) > 0x7F800000 else ((word + 0x1000) & 0xFFFFE000) & 0xFFFFFFFF


def levels(n, fanin=FANIN):
    """The flag level counts C_1, ..., C_k (C_k = 1) of an operand of n words."""
    counts = [-(-n // fanin)]
    while counts[-1] > 1:
        counts.append(-(-counts[-1] // fanin))
    return counts


def _rna_lines(v, src):
    return [f'%{v}b = arith.bitcast %{src} : f32 to i32', f'%{v}m = arith.andi %{v}b, %magnitude : i32',
            f'%{v}n = arith.cmpi ugt, %{v}m, %infinity : i32', f'%{v}a = arith.addi %{v}b, %half : i32',
            f'%{v}k = arith.andi %{v}a, %keep : i32', f'%{v}s = arith.select %{v}n, %canonical, %{v}k : i32']


def _module(name, parameters, constants, body):
    root = ''.join(f'      %{n} = {v}\n' for n, v in constants)
    inner = ''.join(f'        {line}\n' for line in body)
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({parameters}) kernel {{
{root}      scf.for %i = %zero to %count step %one {{
{inner}      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def flag_source(n_in, count, rounded, fanin=FANIN):
    """F[c] for c < count: 1.0 when every read word passes (rounded: rna(word) below the guard limit; otherwise the
    word is 1.0), else +0.0. Iteration c reads words (c + j*count) mod n_in, j < fanin (every word once when
    fanin*count >= n_in)."""
    reads = min(fanin, n_in)
    constants = [('zero', 'arith.constant 0 : index'), ('one', 'arith.constant 1 : index'),
                 ('count', f'arith.constant {count} : index'), ('words', f'arith.constant {n_in} : index')]
    constants += [(f'o{j}', f'arith.constant {j * count} : index') for j in range(1, reads)]
    if rounded:
        constants += RNA_CONSTANTS + [('limit', f'arith.constant {GUARD_LIMIT} : i32')]
    else:
        constants += [('flagbits', f'arith.constant {FLAG} : i32')]
    constants += [('fset', 'arith.constant 1.0 : f32'), ('fclear', 'arith.constant 0.0 : f32')]
    body = []
    acc = 'fset'
    for j in range(reads):
        if j:
            body.append(f'%p{j} = arith.addi %i, %o{j} : index')
            body.append(f'%q{j} = arith.remui %p{j}, %words : index')
        else:
            body.append(f'%q{j} = arith.remui %i, %words : index')
        body.append(f'%x{j} = memref.load %input[%q{j}] : memref<{n_in}xf32>')
        if rounded:
            body += _rna_lines(f'r{j}', f'x{j}')
            body.append(f'%r{j}g = arith.andi %r{j}s, %magnitude : i32')
            body.append(f'%ok{j} = arith.cmpi ult, %r{j}g, %limit : i32')
        else:
            body.append(f'%b{j} = arith.bitcast %x{j} : f32 to i32')
            body.append(f'%ok{j} = arith.cmpi eq, %b{j}, %flagbits : i32')
        body.append(f'%a{j} = arith.select %ok{j}, %{acc}, %fclear : f32')
        acc = f'a{j}'
    body.append(f'memref.store %{acc}, %flags[%i] : memref<{count}xf32>')
    return _module('tf32_flag', f'%input: memref<{n_in}xf32>, %flags: memref<{count}xf32>', constants, body)


def round_source(n):
    """U'[i] = rna(U[i]) for i < n, U'[n] = F[0] (the last flag level)."""
    constants = [('zero', 'arith.constant 0 : index'), ('one', 'arith.constant 1 : index'),
                 ('count', f'arith.constant {n + 1} : index'), ('words', f'arith.constant {n} : index')] + RNA_CONSTANTS
    body = ['%k = arith.remui %i, %words : index', f'%x = memref.load %input[%k] : memref<{n}xf32>']
    body += _rna_lines('r', 'x')
    body += ['%rf = arith.bitcast %rs : i32 to f32', '%data = arith.cmpi ult, %i, %words : index',
             '%f = memref.load %flag[%zero] : memref<1xf32>', '%v = arith.select %data, %rf, %f : f32',
             f'memref.store %v, %output[%i] : memref<{n + 1}xf32>']
    return _module('tf32_round', f'%input: memref<{n}xf32>, %flag: memref<1xf32>, %output: memref<{n + 1}xf32>',
                   constants, body)


def loop_site(text: bytes):
    """The loop's position: the number of root constants before it."""
    head = text.decode().split('scf.for %i =')[0]
    return sum(1 for line in head.splitlines() if '= arith.constant' in line)


def exact_contract(readable, writable):
    """readable / writable: [(argument, words)]."""
    buffers = [{'argument': a, 'alignment': 4, 'readable': True, 'writable': False,
                'initialized': [{'start': ['view_offset', a], 'length': ['constant', 4 * n]}]} for a, n in readable]
    buffers += [{'argument': a, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []} for a, _ in writable]
    return {'schema': 'kcert.source-contract/v1', 'scalars': [], 'buffers': buffers,
            'separations': [[r, w] for r, _ in readable for w, _ in writable]}


def pattern(identity, words, fill, readable, writable):
    return {'identity': identity, 'base': (identity + 1) * 0x1000000000, 'virtual_base': (identity + 1) * 0x1000000000,
            'size': 4 * words + GUARD, 'live': True, 'readable': readable, 'writable': writable,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': 4 * words, 'buffer': {'kind': 'pattern', 'bytes': [fill]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [POISON]}}]}}


def exact_witness(views):
    """views: [(words, readable)] in argument order."""
    return {'arguments': [{'allocation': i, 'extent': n} for i, (n, _) in enumerate(views)],
            'allocations': [pattern(i, n, 0 if r else POISON, r, not r) for i, (n, r) in enumerate(views)]}


# ** Stage 2: the convolution over the workspaces
def conv_source(g):
    """The convolution source with an input view of N + 1 words and a weight view of K_w + 1 words (the flags)."""
    import re
    text = workload.source(g).decode()
    for view, n in (('input', g.inputs), ('weight', g.weights)):
        signature = f'%{view}: memref<{n}xf32>'
        assert text.count(signature) == 1
        text = text.replace(signature, f'%{view}: memref<{n + 1}xf32>')
        text, count = re.subn(rf'(memref\.load %{view}\[[^\]]*\] : )memref<{n}xf32>', rf'\g<1>memref<{n + 1}xf32>', text)
        assert count >= 1, view
    return text.encode()


def conv_contract(g):
    c = workload.contract(g)
    a = g.arguments
    for buffer in c['buffers']:
        if buffer['argument'] == a['input']:
            buffer['initialized'][0]['length'] = ['constant', 4 * (g.inputs + 1)]
        if buffer['argument'] == a['weight']:
            buffer['initialized'][0]['length'] = ['constant', 4 * (g.weights + 1)]
    c['schema'] = 'kcert.source-contract/v2'
    c['values'] = [{'argument': a['input'], 'kind': 'tf32-flagged', 'format': 'f32', 'flag_index': g.inputs},
                   {'argument': a['weight'], 'kind': 'tf32-flagged', 'format': 'f32', 'flag_index': g.weights}]
    return c


def conv_views(g):
    return [(g.inputs + 1, True), (g.weights + 1, True), (g.outputs, False)]


def conv_witness(g):
    w = exact_witness(conv_views(g))
    w['arguments'].append({'integer': 0})
    return w


class Layout:
    """The pipeline caller arguments."""

    def __init__(self, g):
        assert not g.bias
        self.g = g
        self.levels = {'x': levels(g.inputs), 'w': levels(g.weights)}
        self.words = {'x': g.inputs, 'w': g.weights}
        position = 2
        self.flag_args, self.work = {}, {}
        for op in ('x', 'w'):
            self.flag_args[op] = list(range(position, position + len(self.levels[op])))
            position += len(self.levels[op])
            self.work[op] = position
            position += 1
        self.output, self.rows = position, position + 1
        self.source = {'x': 0, 'w': 1}

    def views(self):
        """(words, readable) of every buffer argument, in order."""
        v = [(self.g.inputs, True), (self.g.weights, True)]
        for op in ('x', 'w'):
            v += [(c, True) for c in self.levels[op]] + [(self.words[op] + 1, True)]
        return v + [(self.g.outputs, False)]

    def caller(self, x_words, w_words, rows):
        """Dense small caller: explicit input and weight bytes; poisoned workspaces and output; 4096-byte guards."""
        views = self.views()
        allocations = []
        for identity, (n, readable) in enumerate(views):
            entry = pattern(identity, n, POISON, True, identity >= 2)
            entry.pop('buffer')
            data = (struct.pack(f'<{n}I', *x_words) if identity == 0 else struct.pack(f'<{n}I', *w_words) if identity == 1
                    else bytes([POISON]) * (4 * n))
            entry['bytes'] = list(data + bytes([POISON]) * GUARD)
            allocations.append(entry)
        return {'arguments': [{'allocation': i, 'extent': n} for i, (n, _) in enumerate(views)] + [{'integer': rows}],
                'allocations': allocations}

    def witness(self):
        views = self.views()
        w = {'arguments': [{'allocation': i, 'extent': n} for i, (n, _) in enumerate(views)] + [{'integer': 0}],
             'allocations': [pattern(i, n, 0 if i < 2 else POISON, True, i >= 2) for i, (n, _) in enumerate(views)]}
        return w


def stage_sessions(*args, **kwargs):
    raise RuntimeError('stage_sessions is retired; use kcert.Session')


def pipeline(*args, **kwargs):
    raise RuntimeError('pipeline is retired; use kcert.Session')


# ** Host model of the exact stages (the words they write)
def host_flags(words, counts, fanin=FANIN):
    """Every flag level of an operand, as the stages compute it."""
    out, prev, n, rounded = [], words, len(words), True
    for count in counts:
        reads = min(fanin, n)
        level = []
        for c in range(count):
            ok = all(((rna(prev[(c + j * count) % n]) & 0x7FFFFFFF) < GUARD_LIMIT) if rounded
                     else prev[(c + j * count) % n] == FLAG for j in range(reads))
            level.append(FLAG if ok else 0)
        out.append(level)
        prev, n, rounded = level, count, False
    return out


def host_workspace(words, counts):
    flags = host_flags(words, counts)
    return [rna(w) for w in words] + [flags[-1][0]], flags


def rna_tensor(torch, t):
    bits = t.view(torch.int32)
    nan = (bits & 0x7FFFFFFF) > 0x7F800000
    rounded = (bits + 0x1000) & -8192
    return torch.where(nan, torch.full_like(bits, 0x7FC00000), rounded).view(torch.float32)
