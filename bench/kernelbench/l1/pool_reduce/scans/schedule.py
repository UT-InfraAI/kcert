"""Registered pass plans for the four scan sources.

Plans contain only public pass requests; the compiler checks every premise."""
from __future__ import annotations


def row_loop(variant):
    """Top-level index of the row loop: three index constants and the FP32 carry precede it."""
    return [4]


PLANS = {
    # Unchanged serial source: one thread executes every row in order.
    'serial': {'shapes': [(3, 5), (2, 1), (1, 7)], 'masked_shapes': [(3, 4), (2, 8), (1, 12)], 'requests': lambda variant: []},
    # Staged row scan: R rows per 32-lane workgroup, tiles of K 32-column chunks staged through workgroup memory
    # with three barriers per tile. The columns must be a whole number of tiles.
    'staged': {'shapes': [(3, 64), (2, 32), (5, 96)],
               'requests': lambda variant: [('loop.stage_row_scans', row_loop(variant), [2, 1], [])]},
    'staged_p8k2': {'shapes': [(3, 128), (9, 64)],
                    'requests': lambda variant: [('loop.stage_row_scans', row_loop(variant), [8, 2], [])]},
    # A masked tile also stages one 32-bit mask word per lane per four chunks, so its chunks come in fours.
    'staged_p8k4': {'shapes': [(3, 128), (9, 256)],
                    'requests': lambda variant: [('loop.stage_row_scans', row_loop(variant), [8, 4], [])]},
    'staged_p8k8': {'shapes': [(3, 256), (9, 256)],
                    'requests': lambda variant: [('loop.stage_row_scans', row_loop(variant), [8, 8], [])]},
    'staged_p16k4': {'shapes': [(3, 128), (17, 128)],
                     'requests': lambda variant: [('loop.stage_row_scans', row_loop(variant), [16, 4], [])]},
    'staged_p4k8': {'shapes': [(3, 256), (5, 256)],
                    'requests': lambda variant: [('loop.stage_row_scans', row_loop(variant), [4, 8], [])]},
}


def plan_shapes(plan, variant):
    """Small checked shapes; the masked source reads its mask as 32-bit words, so its rows are multiples of 4."""
    return PLANS[plan].get('masked_shapes', PLANS[plan]['shapes']) if variant == 'masked' else PLANS[plan]['shapes']


def apply_plan(compiler, plan, variant):
    for name, sites, integers, strings in PLANS[plan]['requests'](variant):
        compiler.apply(compiler.propose(name, sites, integers=integers, strings=strings))
    return compiler
