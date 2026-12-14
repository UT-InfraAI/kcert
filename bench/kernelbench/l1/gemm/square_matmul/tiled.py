#!/usr/bin/env python3
"""Registered contraction.ordered_fp32_tiles GEMM on KernelBench L1 #1, [4096,4096] @ [4096,4096] (#386).

The phases are those of the irregular package's tiled.py (#240, #252): public intake, the registered pass,
contract-facts emission, fresh replay in an independent process, the receipt-bound cubin, complete
validation against the independent CPU ordered-FMA oracle and the pinned Model, and interleaved timing.

usage: CUDA_VISIBLE_DEVICES=1 python3 bench/kernelbench/l1/gemm/square_matmul/tiled.py --output DIR --data DIR --seed S
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.gemm.irregular_matmul import tiled  # noqa: E402
from bench.kernelbench.l1.gemm.square_matmul.workload import SHAPE  # noqa: E402

# Re-tuned for this shape; #13 (kernelbench_symmetric_matmul) shares it.
TILE = (64, 128, 8, 32, 64, 4, 3)
MODEL = Path(__file__).parent / 'upstream/1_Square_matrix_multiplication_.py'


def main(argv=None):
    tiled.main(argv, shape=SHAPE, model_path=MODEL, tile=TILE, description=__doc__)


if __name__ == '__main__':
    main()
