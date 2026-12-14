#!/usr/bin/env python3
"""GPU phase of KernelBench L1 #14: triu(A @ B) of upper-triangular FP32 [4096,4096] inputs.

The phases are those of the irregular package's tiled.py (#240, #252): public intake, the registered
contraction.ordered_fp32_tiles pass, contract-facts emission, fresh replay in an independent process, the
receipt-bound cubin, complete validation against the independent CPU ordered-FMA oracle and the pinned
Model, and interleaved timing. Inputs follow the pinned get_inputs sequence. TILE is the first
candidate of `kernelbench_gemm_preload/candidates.py`, the best tile of the GPU sweep.

usage: CUDA_VISIBLE_DEVICES=1 python3 bench/kernelbench/l1/gemm/upper_triangular_matmul/tiled.py --output DIR --data DIR --seed S
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.gemm.irregular_matmul import tiled  # noqa: E402
from bench.kernelbench.l1.gemm.gemm_preload.candidates import CANDIDATES  # noqa: E402
from bench.kernelbench.l1.gemm.gemm_preload.workload import PROBLEMS, model_path, shape  # noqa: E402

NAME = 'kernelbench_upper_triangular_matmul'
TILE = tuple(CANDIDATES[NAME][0])


def main(argv=None):
    problem = PROBLEMS[NAME]
    tiled.main(argv, shape=shape(NAME), model_path=model_path(NAME), tile=TILE, generate=problem['generate'],
               generation=problem['generation'], description=__doc__)


if __name__ == '__main__':
    main()
