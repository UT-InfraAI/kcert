"""The opt-in strict-FP32 GEMM route of the split-TF32 Level 2 GEMM runners (#29, #81, #95, #37, #88, #94, #66).

`--fp32` or `--fp32-tile BM BN BK WM WN LM B` replaces the split-TF32 contraction stage (and, for #88, #94 and #66, the
split-K partials and their join) by the single ordered-FP32 GEMM of `contraction.ordered_fp32_tiles`, the stage
kernelbench_l2_gemm builds for its 30 chains. Ordered FP32 forbids reassociating K, so the route is never split-K.
Later stages are unchanged. Without either flag the runner builds exactly the pipeline it built before.
The `--cp-async-stages` flag selected the cp.async ring of that pass, which was retired (#1697); the route always
uses the register-staged stage-0 kernel.
"""

TILE_NAMES = ('BM', 'BN', 'BK', 'WM', 'WN', 'LM', 'B')


def add_arguments(parser):
    parser.add_argument('--fp32', action='store_true',
                        help='the strict ordered-FP32 GEMM (contraction.ordered_fp32_tiles) with the default tile, in '
                             'place of the split-TF32 GEMM; no TF32, no split-TF32, no split-K')
    parser.add_argument('--fp32-tile', type=int, nargs=7, metavar=TILE_NAMES,
                        help='--fp32 with this tile (BM BN BK WM WN LM BLOCKS), e.g. 128 128 8 64 64 4 2 on the GH200')


def resolve(parser, args, default_tile, *, grid_option='split_grid', grid_default=None):
    """The ordered tile selected by the flags (a tuple), or None for the split-TF32 route. Rejects options of the
    split route; on the ordered route sets ``args.<grid_option>`` to 0 where the runner has one."""
    tile = tuple(args.fp32_tile) if args.fp32_tile else tuple(default_tile) if args.fp32 else None
    if tile is None:
        return None
    clashes = [name for name, bad in (
        ('--tile', getattr(args, 'tile', None)), ('--presplit-grid', getattr(args, 'presplit_grid', 0)),
        ('--slices', getattr(args, 'slices', None) not in (None, 1)),
        (f'--{grid_option.replace("_", "-")}', getattr(args, grid_option, None) not in (None, 0, grid_default))) if bad]
    if clashes:
        parser.error(f'--fp32/--fp32-tile is the unsplit ordered-FP32 GEMM and excludes {", ".join(clashes)}')
    if min(tile) < 1:
        parser.error('--fp32-tile entries must be positive')
    return tile
