#!/usr/bin/env python3
"""GPU phase of KernelBench L1 #14 and #15 on the faithful masked sources (#425).

The source is `triu` (#14) or `tril` (#15) of the k-ascending FMA chain: the template chain, then
`arith.select` of the source's own predicate and +0 before the store (`workload.MaskedShape`). The
phases are those of the irregular package's tiled.py (#240, #252): public intake, the registered
`contraction.ordered_fp32_tiles` pass (its masked epilogue skips the tiles the predicate discards
entirely), contract-facts emission, fresh replay in an independent process, the receipt-bound cubin,
complete validation and interleaved timing. Inputs follow the pinned get_inputs sequence.

The expected output is derived from the independent CPU ordered-FMA oracle of the full product by
storing +0 where the predicate discards the chain (`masked_oracle`). The diagnostics record how
many discarded oracle words were not already +0 (on the pinned triangular inputs, none).

usage: CUDA_VISIBLE_DEVICES=1 python3 bench/kernelbench/l1/gemm/gemm_masked/tiled.py --problem 14|15 --output DIR --data DIR --seed S
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))

from bench.kernelbench.l1.gemm.irregular_matmul import tiled  # noqa: E402
from bench.kernelbench.l1.gemm.gemm_preload.workload import PROBLEMS, model_path  # noqa: E402
from bench.kernelbench.l1.gemm.gemm_masked.workload import MaskedShape, zero_tiles  # noqa: E402

NAMES = {'14': 'kernelbench_upper_triangular_matmul', '15': 'kernelbench_lower_triangular_matmul'}
# [BM, BN, BK, WM, WN, LM, blocks]: #1's tile at #1's shape (the template's best, kernelbench_gemm_preload).
TILE = (64, 128, 8, 32, 64, 4, 3)
ROWS = 256


def masked_oracle(shape, data):
    """Write the masked expected output next to the full-product oracle, streamed by row blocks."""
    import numpy as np
    full = np.memmap(data / 'ordered-fma-output.bin', dtype='<f4', mode='r', shape=(shape.m, shape.n))
    path = data / f'masked-{shape.triangle}-output.bin'
    out = np.memmap(path, dtype='<f4', mode='w+', shape=(shape.m, shape.n))
    columns = np.arange(shape.n)
    nonzero_discarded = 0
    for start in range(0, shape.m, ROWS):
        rows = np.arange(start, min(start + ROWS, shape.m))[:, None]
        keep = columns[None, :] >= rows if shape.triangle == 'upper' else columns[None, :] <= rows
        block = np.array(full[start:start + ROWS])
        nonzero_discarded += int(np.count_nonzero(block.view('<u4')[~keep]))
        block[~keep] = 0.0
        out[start:start + ROWS] = block
    out.flush()
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    (data / f'masked-{shape.triangle}-oracle.json').write_text(json.dumps({
        'derived_from': 'ordered-fma-output.bin', 'triangle': shape.triangle, 'sha256': digest,
        'discarded_words_not_plus_zero_in_full_chain': nonzero_discarded}, indent=1) + '\n')
    return path


def main(argv=None):
    p = argparse.ArgumentParser(add_help=False)
    p.add_argument('--problem', choices=sorted(NAMES), required=True)
    known, rest = p.parse_known_args(argv)
    name = NAMES[known.problem]
    problem = PROBLEMS[name]
    m, n, k = problem['shape']
    shape = MaskedShape(m, n, k, name, triangle=problem['triangle'])
    print(json.dumps({'event': 'masked-source', 'problem': name, 'triangle': shape.triangle,
                      'zero_tiles': zero_tiles(m, n, TILE[0], TILE[1], shape.triangle),
                      'tiles': ((m + TILE[0] - 1) // TILE[0]) * ((n + TILE[1] - 1) // TILE[1])}), flush=True)
    tiled.main(rest, shape=shape, model_path=model_path(name), tile=TILE, generate=problem['generate'],
               generation=problem['generation'], description=__doc__, oracle=masked_oracle)


if __name__ == '__main__':
    main()
