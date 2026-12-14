"""Split-TF32 (3xTF32) GEMM sources (#433) for contraction.split_tf32_mma.

The source is the ordered GEMM template of kernelbench_gemm_layouts (row-major or transposed A,
row-major or transposed B, batched B; analyses/ordered_gemm/GemmSourceTemplate.v) with the split body:
every K step loads a = A[ia(r,k)] and b = B[ib(r,k,c)] and computes

  ah = rna(a);  al = rna(a - ah);  bh = rna(b);  bl = rna(b - bh)
  acc = fma(al, bh, acc);  acc = fma(ah, bl, acc);  acc = fma(ah, bh, acc)

from +0, where rna is the declared tf32-rna/v1 rounding written with integer operations
(bitcast, andi, cmpi ugt, addi, andi, select, bitcast) and the subtractions are strict FP32 arith.subf.
"""
from dataclasses import dataclass
import struct

import numpy as np

from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape

CONSTANTS = ['%magnitude = arith.constant 2147483647 : i32', '%infinity = arith.constant 2139095040 : i32',
             '%half = arith.constant 4096 : i32', '%keep = arith.constant -8192 : i32',
             '%canonical = arith.constant 2143289344 : i32']


def rna_lines(word, name):
    return [f'%{name}b = arith.bitcast %{word} : f32 to i32', f'%{name}m = arith.andi %{name}b, %magnitude : i32',
            f'%{name}n = arith.cmpi ugt, %{name}m, %infinity : i32', f'%{name}a = arith.addi %{name}b, %half : i32',
            f'%{name}k = arith.andi %{name}a, %keep : i32', f'%{name}s = arith.select %{name}n, %canonical, %{name}k : i32',
            f'%{name} = arith.bitcast %{name}s : i32 to f32']


SPLIT_BODY = (rna_lines('av', 'ah') + ['%ad = arith.subf %av, %ah : f32'] + rna_lines('ad', 'al') +
              rna_lines('bv', 'bh') + ['%bd = arith.subf %bv, %bh : f32'] + rna_lines('bd', 'bl') +
              ['%t1 = math.fma %al, %bh, %carry : f32', '%t2 = math.fma %ah, %bl, %t1 : f32',
               '%next = math.fma %ah, %bh, %t2 : f32'])


@dataclass(frozen=True)
class SplitShape(LayoutShape):
    """A LayoutShape whose source has the split-TF32 body."""

    def source(self, *, arith='split'):
        if arith != 'split':
            return LayoutShape.source(self, arith=arith)
        text = LayoutShape.source(self, arith='fma').decode()
        fma = '            %next = math.fma %av, %bv, %carry : f32\n'
        if text.count(fma) != 1:
            raise AssertionError('unexpected layout source')
        text = text.replace(fma, ''.join(' ' * 12 + line + '\n' for line in SPLIT_BODY))
        anchor = '      %initial = arith.constant 0.0 : f32\n'
        text = text.replace(anchor, ''.join(' ' * 6 + line + '\n' for line in CONSTANTS) + anchor)
        return text.encode()


# ----- host model of the declared source chain (bit exact) -----
def rna_bits(bits):
    """tf32-rna/v1 on uint32 words."""
    bits = np.asarray(bits, dtype=np.uint32)
    nan = (bits & np.uint32(0x7fffffff)) > np.uint32(0x7f800000)
    rounded = (bits + np.uint32(0x1000)) & np.uint32(0xffffe000)
    return np.where(nan, np.uint32(0x7fc00000), rounded).astype(np.uint32)


def split_words(values):
    """(hi, lo) float32 arrays of the split of float32 values."""
    values = np.asarray(values, dtype=np.float32)
    hi = rna_bits(values.view(np.uint32)).view(np.float32)
    with np.errstate(invalid='ignore', over='ignore'):
        diff = (values - hi).astype(np.float32)
    lo = rna_bits(diff.view(np.uint32)).view(np.float32)
    return hi, lo


def word(value):
    return struct.unpack('<I', struct.pack('<f', value))[0]


U23 = 2.0 ** -23
FLUSH = 2.0 ** -126
UNIT = 2.0 ** -298
ALLOWANCES = 10


def envelope(norm, k):
    """Upper bound of chain_budget(3*ceil(k/8), norm) for FP64 norms, plus the FP64 summation slack."""
    n = 3 * ((k + 7) // 8) * ALLOWANCES
    return norm * (math.expm1(n * math.log1p(U23)) * (1 + 1e-9) + 3 * k * 2.0 ** -52) + n * (FLUSH + UNIT)
