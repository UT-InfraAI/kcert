"""Registered pass plans for the cumulative-sum source.

Plans contain only public pass requests; the compiler checks every premise."""
from __future__ import annotations

# The outer row loop is the fifth top-level instruction: three index constants and the FP32 initial carry precede it.
ROW_LOOP = [4]

PLANS = {
    # Unchanged serial source: one thread executes every row in order.
    'serial': {'shapes': [(3, 5), (2, 1), (1, 7)], 'requests': lambda rows, columns: []},
    # Staged row scan: R rows per 32-lane workgroup, tiles of K 32-column chunks staged through workgroup memory with
    # three barriers per tile. The columns must be a whole number of tiles.
    'staged': {'shapes': [(3, 64), (2, 32), (5, 96)], 'requests': lambda rows, columns: [('loop.stage_row_scans', ROW_LOOP, [2, 1], [])]},
    'staged_p8k2': {'shapes': [(3, 128), (9, 64)], 'requests': lambda rows, columns: [('loop.stage_row_scans', ROW_LOOP, [8, 2], [])]},
    'staged_p8k4': {'shapes': [(3, 128), (9, 256)], 'requests': lambda rows, columns: [('loop.stage_row_scans', ROW_LOOP, [8, 4], [])]},
    'staged_p8k8': {'shapes': [(3, 256), (9, 256)], 'requests': lambda rows, columns: [('loop.stage_row_scans', ROW_LOOP, [8, 8], [])]},
    'staged_p4k8': {'shapes': [(3, 256), (5, 256)], 'requests': lambda rows, columns: [('loop.stage_row_scans', ROW_LOOP, [4, 8], [])]},
}


def apply_plan(compiler, plan, rows, columns):
    for name, sites, integers, strings in PLANS[plan]['requests'](rows, columns):
        compiler.apply(compiler.propose(name, sites, integers=integers, strings=strings))
    return compiler
