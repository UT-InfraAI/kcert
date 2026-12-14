"""Single-TF32 GEMM sources (#581) for contraction.tf32_wgmma.

The source is the ordered GEMM template of kernelbench_gemm_layouts (analyses/ordered_gemm/GemmSourceTemplate.v)
with a row-major A, a row-major (NN) or transposed (TN) B, no batch and the single-TF32 body: every K step loads
a = A[r*K + k] and b = B[k*N + c] (or B[c*K + k]) and computes

  ar = rna(a);  br = rna(b);  acc = fma(ar, br, acc)

from +0, k ascending, where rna is the declared tf32-rna/v1 rounding written with integer operations
(bitcast, andi, cmpi ugt, addi, andi, select, bitcast). The source is exact FP32 code: every session can
execute it as written. On a target with the wgmma capability (h100@v0) the request maps it to a persistent
launch of one warpgroup per block, and a TF32-policy session prints the wgmma kernel of
emit/WgmmaTf32GemmPrinter.v.
"""
from dataclasses import dataclass

from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
from bench.kernelbench.l1.gemm.split_tf32.workload import CONSTANTS, rna_lines

TF32_BODY = rna_lines('av', 'ar') + rna_lines('bv', 'br') + ['%next = math.fma %ar, %br, %carry : f32']


@dataclass(frozen=True)
class Tf32Shape(LayoutShape):
    """A LayoutShape whose source has the single-TF32 body."""

    def source(self, *, arith='tf32'):
        if arith != 'tf32':
            return LayoutShape.source(self, arith=arith)
        if self.batch_rows:
            raise ValueError('the single-TF32 request takes an A without batches (row-major, or transposed: #1333)')
        text = LayoutShape.source(self, arith='fma').decode()
        fma = '            %next = math.fma %av, %bv, %carry : f32\n'
        if text.count(fma) != 1:
            raise AssertionError('unexpected layout source')
        text = text.replace(fma, ''.join(' ' * 12 + line + '\n' for line in TF32_BODY))
        anchor = '      %initial = arith.constant 0.0 : f32\n'
        text = text.replace(anchor, ''.join(' ' * 6 + line + '\n' for line in CONSTANTS) + anchor)
        return text.encode()

