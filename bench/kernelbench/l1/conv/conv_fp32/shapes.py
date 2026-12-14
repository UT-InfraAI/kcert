"""Small checked capacities of `contraction.ordered_fp32_conv` (#434), each with its tile.

The tiles exercise one and two row tiles, a shifted last column tile (OP not a multiple of BN),
partial last K windows (TERMS not a multiple of BK), 2D and 3D windows, and the original-shape tile
of #54 and #59 (schedule.TILES) with the kernels of #54 (3x3x3) and #59 (3x3x1)."""
from __future__ import annotations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv_standard.workload import Conv
from bench.kernelbench.l1.conv.conv_fp32.schedule import TILES

SMALL = [
    # 2D, OC 8, OP 64 = BN, TERMS 18 (windows 8, 8, 2), two row tiles.
    ('2d-oc8', Conv(16, 8, 2, (10, 10), (3, 3)), [8, 64, 8, 8, 64, 2, 1]),
    # 3D 3x3x3, OC 16, OP 100 (shifted second column tile), TERMS 81 (ten windows and one term).
    ('3d-oc16', Conv(32, 16, 3, (4, 7, 12), (3, 3, 3)), [16, 64, 8, 16, 64, 2, 1]),
    # The #59 tile and kernel 3x3x1: OP 140 (shifted second tile), TERMS 27 (one window of 16 and 11).
    ('3d-k331-production', Conv(128, 64, 3, (6, 9, 5), (3, 3, 1)), TILES[59]),
    # The #54 tile and kernel 3x3x3: OP 180, TERMS 81 (three windows of 24 and 9).
    ('3d-k333-production', Conv(128, 64, 3, (5, 8, 12), (3, 3, 3)), TILES[54]),
]
# Small enough for the modeled source and mapped-candidate executions (the second with three value families):
# 3D 2x2x3, OC 8, OP 100 (shifted second column tile), TERMS 36 (windows 8, 8, 8, 8 and 4).
MODELED = [SMALL[0], ('3d-oc8-modeled', Conv(16, 8, 3, (3, 3, 27), (2, 2, 3)), [8, 64, 8, 8, 64, 2, 1])]
MODELED_FAMILIES = {'3d-oc8-modeled': ('uniform', 'quiet_nan', 'channel_order')}
