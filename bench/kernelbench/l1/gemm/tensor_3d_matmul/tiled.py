#!/usr/bin/env python3
"""Registered contraction.ordered_fp32_tiles GEMM on KernelBench L1 #10, torch.matmul(A, B) with A [16,1024,2048] and B [2048,768] (#411).

The phases are those of bench/kernelbench/l1/gemm/gemm_layouts/tiled.py: public intake, the registered
pass, contract-facts emission, fresh replay in an independent process, the receipt-bound cubin, complete
validation against the independent CPU ordered-FMA oracle and the pinned Model, and interleaved timing.

usage: CUDA_VISIBLE_DEVICES=1 python3 bench/kernelbench/l1/gemm/tensor_3d_matmul/tiled.py --output DIR --data DIR --seed S
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.gemm.gemm_layouts import tiled  # noqa: E402
from bench.kernelbench.l1.gemm.tensor_3d_matmul.workload import SHAPE  # noqa: E402

TILE = (64, 128, 8, 32, 64, 4, 2)
MODEL = Path(__file__).parent / 'upstream/10_3D_tensor_matrix_multiplication.py'


def main(argv=None):
    tiled.main(argv, shape=SHAPE, model_path=MODEL, tile=TILE, description=__doc__)


if __name__ == '__main__':
    main()
