#!/usr/bin/env python3
"""Registered contraction.ordered_fp32_tiles GEMM on KernelBench L1 #13, [4096,4096] @ [4096,4096] (#388).

Same shape and computation as #1: the schedule (pass and tile) is #1's, imported from
kernelbench_square_matmul. The inputs follow the pinned get_inputs (symmetrized torch.rand); the contract
and the proof do not use symmetry.

usage: CUDA_VISIBLE_DEVICES=1 python3 bench/kernelbench/l1/gemm/symmetric_matmul/tiled.py --output DIR --data DIR --seed S
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.gemm.irregular_matmul import tiled  # noqa: E402
from bench.kernelbench.l1.gemm.square_matmul.tiled import TILE  # noqa: E402,F401  (shared with #1)
from bench.kernelbench.l1.gemm.symmetric_matmul.workload import SHAPE, GENERATION, symmetric_inputs  # noqa: E402

MODEL = Path(__file__).parent / 'upstream/13_Matmul_for_symmetric_matrices.py'


def main(argv=None):
    tiled.main(argv, shape=SHAPE, model_path=MODEL, tile=TILE, generate=symmetric_inputs, generation=GENERATION,
               description=__doc__)


if __name__ == '__main__':
    main()
