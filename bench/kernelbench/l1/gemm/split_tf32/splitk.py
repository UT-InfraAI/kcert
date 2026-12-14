"""Pure source definition for Split-TF32 partial products with exact ordered reduction."""
from __future__ import annotations

from bench.kernelbench.l1.gemm.large_k_matmul.split import Split
from bench.kernelbench.l1.gemm.split_tf32.workload import CONSTANTS, SPLIT_BODY

PASS = "contraction.split_tf32_mma"
POLICY = "a100-tf32-mma/v1"


class SplitTf32Split(Split):
    """Split-K sources with the split-TF32 body in the partial stage."""

    def partials_source(self):
        text = Split.partials_source(self).decode()
        fma = "            %next = math.fma %av, %bv, %carry : f32\n"
        anchor = "      %initial = arith.constant 0.0 : f32\n"
        if text.count(fma) != 1 or text.count(anchor) != 1:
            raise AssertionError("unexpected partials source")
        text = text.replace(fma, "".join(" " * 12 + line + "\n" for line in SPLIT_BODY))
        text = text.replace(anchor, "".join(" " * 6 + line + "\n" for line in CONSTANTS) + anchor)
        return text.encode()
