"""The TF32 Conv1d source (#366): the #359 source with the declared rounding tf32-rna/v1 spelled on both operands.

Per output: a +0 FP32 accumulator updated by 192 single-rounding FP32 FMAs
acc = fma(rna(w[oc,ic,k]), rna(x[b,ic,j+k]), acc), ic outer and k inner, where
rna maps a NaN word to 0x7fc00000 and every other word to (bits + 0x1000) & 0xffffe000. This is the source the tensor-core recipe refines;
the contract and witness are the #359 ones.
"""
from __future__ import annotations
import json
import math
import struct

from bench.kernelbench.l1.conv.conv1d.workload import fixture, SMALL

CONSTANTS = '''      %magnitude = arith.constant 2147483647 : i32
      %infinity = arith.constant 2139095040 : i32
      %half = arith.constant 4096 : i32
      %keep = arith.constant -8192 : i32
      %canonical = arith.constant 2143289344 : i32
'''
RNA = '''            %{v}b = arith.bitcast %{v} : f32 to i32
            %{v}m = arith.andi %{v}b, %magnitude : i32
            %{v}n = arith.cmpi ugt, %{v}m, %infinity : i32
            %{v}a = arith.addi %{v}b, %half : i32
            %{v}k = arith.andi %{v}a, %keep : i32
            %{v}s = arith.select %{v}n, %canonical, %{v}k : i32
            %{v}r = arith.bitcast %{v}s : i32 to f32
'''
POLICY = 'a100-tf32-mma/v1'
PASS = 'contraction.tf32_mma'


def tf32_fixture(rows=SMALL[0], out_channels=SMALL[1], in_channels=SMALL[2], length=SMALL[3]):
    source, contract, witness = fixture(rows, out_channels, in_channels, length)
    text = source.decode()
    anchor = '      %zero_float = arith.constant 0.0 : f32\n'
    fma = '            %next = math.fma %w, %x, %acc : f32\n'
    assert text.count(anchor) == 1 and text.count(fma) == 1
    text = text.replace(anchor, anchor + CONSTANTS)
    text = text.replace(fma, RNA.format(v='w') + RNA.format(v='x') + '            %next = math.fma %wr, %xr, %acc : f32\n')
    return text.encode(), contract, witness


def rna(raw):
    """tf32-rna/v1 on an FP32 word."""
    if (raw & 0x7FFFFFFF) > 0x7F800000:
        return 0x7FC00000
    return (raw + 0x1000) & 0xFFFFE000


def save_tf32_fixture(directory, shape=SMALL):
    source, contract, witness = tf32_fixture(*shape)
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'source-tf32.mlir').write_bytes(source)
    return source


def device_budget_factor(terms):
    """Real-valued multiplier m with budget <= m*T + noise for tc_output_budget (FP64, rounded up)."""
    source = math.expm1(terms * math.log1p(2.0 ** -24))
    native = math.expm1((terms // 8) * 10 * math.log1p(2.0 ** -23))
    noise = terms * (2.0 ** -150 + 2.0 ** -298) + (terms // 8) * 10 * (2.0 ** -126 + 2.0 ** -298)
    return (source + native) * (1 + 2.0 ** -30), noise * 1.001 + 2.0 ** -149


if __name__ == '__main__':
    from bench.kernelbench.l1.conv.conv1d.workload import PACKAGE
    save_tf32_fixture(PACKAGE, SMALL)
    print(json.dumps({'source': 'source-tf32.mlir', 'rna_check': hex(rna(struct.unpack('<I', struct.pack('<f', 1.0))[0]))}))
