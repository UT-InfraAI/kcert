"""Exact FP32 convolution stages of Level 2 pipelines (#481), from the Level 1 generators, without bias.

- `transposed_stage`: the strict gather form of a transposed convolution
  (`kernelbench_conv_transpose_common.workload.source(g, rounded=False, grouped=True)`), mapped by
  `contraction.ordered_fp32_conv` with a phase launch `[MB, C, TR, NT, grid]` (#453). With one group the source
  is printed with the grouped row prefix (group 0 for every channel), which the exact phase template accepts.
- `direct_stage`: the strict direct convolution (`kernelbench_conv_standard.workload.source(g, rounded=False)`),
  mapped by `contraction.ordered_fp32_conv` with a GEMM tile `[BM, BN, BK, WM, WN, LM, blocks]` (#434).

Both are exact against their own source (`source_api_ordered_phase_conv_refinement`,
`source_api_ordered_tile_conv_refinement`; no device premise). The module bias is a separate source
operation of the next stage: `y + bias[c]`, one FP32 addition.
"""
from __future__ import annotations
from math import ceil

from bench.kernelbench.l2.common.pipeline import Stage

PASS = 'contraction.ordered_fp32_conv'


def phase_tiles(g, mb, c, tr):
    """Tiles of the phase machine: batch x channel blocks x phase classes x phase-domain planes x TR x C."""
    count = 0
    for rd in range(g.stride[0]):
        for rh in range(g.stride[1]):
            for rw in range(g.stride[2]):
                qd = len(range(rd, g.out[0], g.stride[0]))
                qh = len(range(rh, g.out[1], g.stride[1]))
                qw = len(range(rw, g.out[2], g.stride[2]))
                count += qd * ceil(qh / tr) * ceil(qw / c)
    return g.batches * (g.oc // mb) * count


def transposed_stage(g, launch, *, x='x', w='w', y='y', rows='rows'):
    from bench.kernelbench.l1.conv.conv_transpose_common import workload as transposed
    launch = list(launch)
    if launch[4] == 0:
        launch[4] = phase_tiles(g, launch[0], launch[1], launch[2])
    stage = Stage('conv', transposed.source(g, rounded=False, grouped=True), transposed.contract(g),
                  [x, w, y, ('scalar', rows)], [(PASS, [], launch, [])], marker=b'%kxq_')
    return stage, launch


def direct_stage(g, tile, *, x='x', w='w', y='y', rows='rows'):
    from bench.kernelbench.l1.conv.conv_standard import workload as standard
    stage = Stage('conv', standard.source(g, rounded=False), standard.contract(g),
                  [x, w, y, ('scalar', rows)], [(PASS, [], list(tile), [])], marker=b'%kgt_cp0')
    return stage, list(tile)


def _bits(values):
    import numpy as np
    return [int(v) for v in np.asarray(values, np.float32).view(np.uint32)]


def transposed_oracle(g, x, w, rows):
    """The integer-rational strict oracle of the transposed convolution (L1 #431), as float32 [rows, *out]."""
    import numpy as np
    from bench.kernelbench.l1.conv.conv_transpose_common import reference
    bits = reference.conv_transpose(g, _bits(x), _bits(w), rows=rows, rounded=False)
    return np.array(bits, dtype=np.uint32).view(np.float32).reshape((rows,) + g.out)


def direct_oracle(g, x, w, rows):
    """The integer-rational strict oracle of the direct convolution (L1 #423), as float32 [rows, *out]."""
    import numpy as np
    from bench.kernelbench.l1.conv.conv_standard import reference
    bits = reference.conv(g, _bits(x), _bits(w), rows=rows, rounded=False)
    return np.array(bits, dtype=np.uint32).view(np.float32).reshape((rows,) + g.out)
