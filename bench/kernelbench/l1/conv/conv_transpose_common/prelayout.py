#!/usr/bin/env python3
"""The weight pre-layout pipeline of a stride-1 transposed convolution (#443).

A stride-1, one-group transposed convolution is the padded direct convolution of the flipped kernel with
the in and out channels exchanged (README). Instead of reading the caller's [IC, OC, taps] weight at the
reversed tap inside the TF32 kernel (#431, 4-byte A copies), a two-stage mixed SourcePipeline:

- stage 0 (exact policy, `loop.parallelize`): the pre-layout, a pure gather
  `prelaid[oc*TERMS + ic*TAPS + t] = weight[(ic*OC + oc)*TAPS + (TAPS-1-t)]`, with the reversed tap spelled
  `((t+1)*(TAPS-1)) mod TAPS` (index subtraction has no bounded admission rule);
- stage 1 (a100-tf32-mma/v1, `contraction.tf32_mma`): the padded direct convolution of
  bench/kernelbench/l1/conv/conv_standard on the pre-laid weight, whose weight view is declared as
  produced by stage 0. Its 16-byte A copies, aligned input staging, interior tiles and fitted slots are
  the `tg_splitb` class of emit/Tf32ConvPrinter.v.

Shared caller arguments: 0 input, 1 weight (original layout), 2 pre-laid weight (workspace), 3 output,
4 rows. The composition's semantics is the transposed convolution: stage 0 is bitwise the permutation and
stage 1 relates by `tf32-output-budget/v1` to the declared source chain on the words stage 0 wrote.
"""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv_standard import workload as standard  # noqa: E402

GUARD, POISON = standard.GUARD, standard.POISON
INPUT, WEIGHT, PRELAID, OUTPUT, ROWS = range(5)
PRELAYOUT_SITE = 7  # the prefix constants before the gather loop
PRELAYOUT_BLOCK = 256
# The rounding pre-layout (#454) adds five i32 constants before the gather loop.
ROUNDED_SITE = PRELAYOUT_SITE + 5
STAGE0_BINDINGS = [{'argument': WEIGHT}, {'argument': PRELAID}]
STAGE1_BINDINGS = [{'argument': INPUT}, {'argument': PRELAID}, {'argument': OUTPUT}, {'argument': ROWS}]
STAGE1_PRODUCERS = ['caller', {'stage': 0}, None, None]


RNA_CONSTANTS = """      %magnitude = arith.constant 2147483647 : i32
      %infinity = arith.constant 2139095040 : i32
      %half = arith.constant 4096 : i32
      %keep = arith.constant -8192 : i32
      %canonical = arith.constant 2143289344 : i32
"""
RNA_BODY = """        %wb = arith.bitcast %w : f32 to i32
        %wm = arith.andi %wb, %magnitude : i32
        %wn = arith.cmpi ugt, %wm, %infinity : i32
        %wa = arith.addi %wb, %half : i32
        %wk = arith.andi %wa, %keep : i32
        %ws = arith.select %wn, %canonical, %wk : i32
        %wr = arith.bitcast %ws : i32 to f32
"""


def source(g, rounded=False) -> bytes:
    """The stage-0 gather over the transposed geometry g (workload.ConvTranspose, one group). With
    `rounded` (#454) every gathered word is written as tf32-rna/v1 of the weight word, spelled as in the TF32
    sources. tf32-rna/v1 is idempotent (Tf32Numerics.tf32_rna_word_tf32 and tf32_rna_word_fixed), so stage 1's
    declared chain on these words, which rounds them again, is the chain of the original weight words; and every
    word is a TF32 word, so the split-class kernel skips its in-place A rounding (emit/Tf32ConvPrinter.v)."""
    text = _source(g)
    if not rounded:
        return text
    text = text.decode()
    head = f'      %out_channels = arith.constant {g.oc} : index\n'
    store = '        memref.store %w, %prelaid[%i]'
    assert text.count(head) == 1 and text.count(store) == 1
    text = text.replace(head, head + RNA_CONSTANTS).replace(store, RNA_BODY + '        memref.store %wr, %prelaid[%i]')
    return text.encode()


def _source(g) -> bytes:
    n, terms, taps, oc = g.weights, g.terms, g.taps, g.oc
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @weight_prelayout(%weight: memref<{n}xf32>, %prelaid: memref<{n}xf32>) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %count = arith.constant {n} : index
      %terms = arith.constant {terms} : index
      %taps = arith.constant {taps} : index
      %last_tap = arith.constant {taps - 1} : index
      %out_channels = arith.constant {oc} : index
      scf.for %i = %zero to %count step %one {{
        %oc = arith.divui %i, %terms : index
        %term = arith.remui %i, %terms : index
        %ic = arith.divui %term, %taps : index
        %tap = arith.remui %term, %taps : index
        %tap_next = arith.addi %tap, %one : index
        %flip_product = arith.muli %tap_next, %last_tap : index
        %flipped = arith.remui %flip_product, %taps : index
        %row0 = arith.muli %ic, %out_channels : index
        %row = arith.addi %row0, %oc : index
        %base = arith.muli %row, %taps : index
        %index = arith.addi %base, %flipped : index
        %w = memref.load %weight[%index] : memref<{n}xf32>
        memref.store %w, %prelaid[%i] : memref<{n}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def contract(g):
    return {'schema': 'kcert.source-contract/v1', 'scalars': [],
            'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                         'initialized': [{'start': ['view_offset', 0], 'length': ['constant', 4 * g.weights]}]},
                        {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 1]]}


def pattern(identity, elements, fill, readable, writable):
    return {'identity': identity, 'base': (identity + 1) * 0x1000000000, 'virtual_base': (identity + 1) * 0x1000000000,
            'size': 4 * elements + GUARD, 'live': True, 'readable': readable, 'writable': writable,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': 4 * elements, 'buffer': {'kind': 'pattern', 'bytes': [fill]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [POISON]}}]}}


def witness(g):
    """Compact stage-0 witness: a zero weight and a poisoned pre-laid view, 4096-byte guards."""
    return {'arguments': [{'allocation': 0, 'extent': g.weights}, {'allocation': 1, 'extent': g.weights}],
            'allocations': [pattern(0, g.weights, 0, True, False), pattern(1, g.weights, POISON, False, True)]}


def shared_witness(g, rows=0):
    """Compact pipeline caller: zero input and weight, poisoned workspace and output, 4096-byte guards."""
    counts = [g.inputs, g.weights, g.weights, g.outputs]
    allocations = [pattern(i, n, POISON if i in (PRELAID, OUTPUT) else 0, True, i in (PRELAID, OUTPUT))
                   for i, n in enumerate(counts)]
    return {'arguments': [{'allocation': i, 'extent': n} for i, n in enumerate(counts)] + [{'integer': rows}],
            'allocations': allocations}


def sessions(*args, **kwargs):
    raise RuntimeError('sessions is retired; use kcert.Session')


def build(*args, **kwargs):
    raise RuntimeError('build is retired; use kcert.Session')


def prelaid_reference(torch, g, weight, rounded=False):
    """The words stage 0 writes, from the caller's [IC, OC, K...] weight: [OC, IC, K...] with every spatial
    dim reversed (the equivalent direct convolution's weight); with `rounded`, tf32-rna/v1 of each word."""
    prelaid = weight.reshape((g.ic, g.oc) + g.kernel).transpose(0, 1).flip(dims=tuple(range(2, 2 + g.dims))).contiguous()
    if rounded:
        from bench.kernelbench.l1.conv.conv_standard.prerounded import rna_tensor
        prelaid = rna_tensor(torch, prelaid)
    return prelaid
