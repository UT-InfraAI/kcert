"""2D convolution family (`aten.convolution.default`, transposed=False) of the Level 3 sweep (extensions.py).

Every strict plan applies the construction kernel's FP32 operations in its order: output (b, oc, oh, ow) starts
from +0 and applies `fma(x, w, acc)` over the ICg*KH*KW terms of its group, ic outer and the taps row-major inside,
where a padded tap reads x = +0 (`select(inside, load, +0)`); then `+ bias[oc]` when the node has a bias, then the
fused tail (ReLU: `cmpf ole x, 0 -> select 0, x`). The plans differ only in which kernels compute those words:

  {'kind': 'conv_direct', 'tile': [BM, BN, BK, WM, WN, LM, blocks], 'block': B}
      stride 1, dilation 1, groups 1: [pad: a copy of the input with zero borders into a workspace] ->
      `contraction.ordered_fp32_conv` (implicit GEMM) into the output -> [epilogue: bias and tail in place,
      loop.parallelize with `block`]. A padded word enters the chain as fma(+0, w, acc), as in the construction.
  {'kind': 'conv_gemm', 'body': 'fma' | 'split' | 'single', 'chunk': batches, 'slices': S, 'partials': tile | [grid],
   'block': B}
      groups 1: per chunk of batches, im2col into a [chunk*P, K] workspace -> the Linear-layout split-K partials
      of splitk.py (A = columns, B = the [OC, K] weight) -> a permuting reduce (sum of the S slices from +0,
      then bias and tail) into the NCHW output. S = 1 with the FMA body is 'ordered' (the reduce adds nothing);
      S > 1 is 'reordered'; the split body (3xTF32, `contraction.split_tf32_mma`) is 'tf32'.
  {'kind': 'conv_nhwc_row_run', 'grid': G}
      the row-run geometries (NHWC_ROW_RUN_GEOMETRIES: #5 conv2-conv5, #27's 56 x 56 layers; issue #1446): exact
      NCHW-to-NHWC and OIHW-to-KRSC packing, one packed row-run TF32 launch per 128 output channels, then the NCHW
      permute with bias and tail. The convolution visits (kh, kw, ic) in order.
  {'kind': 'conv_grouped', 'tile': [BM, BN, BK, WM, WN, LM, blocks], 'block': B}
      groups > 1 (not depthwise), stride 1, dilation 1, at most GROUPED_LAUNCHES batch x group pairs: [pad, as
      conv_direct] -> one `contraction.ordered_fp32_conv` launch per (batch, group) on its contiguous channel
      slices (input x[b, g*ICg:(g+1)*ICg], weight rows g*OCg.., output out[b, g*OCg:(g+1)*OCg]) as an ungrouped
      batch-1 convolution of OCg rows -> [epilogue: bias and tail]. The same chain per output as the
      construction (ICg*KH*KW terms of its group from +0), so 'ordered'. BM divides OCg.
  {'kind': 'conv_grouped_gemm', 'tile': [BM, BN, BK, WM, WN, LM, blocks], 'block': B}
      grouped (not depthwise) 1x1, stride 1, no padding, at most GROUPED_LAUNCHES batch x group pairs: per
      (batch, group) the NCHW product out[b, g] (OCg x P) = W_g (OCg x ICg) . X[b, g] (ICg x P), row-major B,
      as one `contraction.ordered_fp32_tiles` launch over the ordered FMA GEMM source of kernelbench_gemm_layouts
      (LayoutShape NN), straight into the output slice -> [epilogue: bias and tail]. Each output is the FMA chain
      over ICg ascending from +0, the construction's: 'ordered'. Faster than conv_grouped (GEMM tiles need not
      divide OCg): #25 st10 2.33 -> 1.57 ms, #26 st194 0.92 -> 0.67 ms.
  {'kind': 'conv_grouped_tf32', 'grid': G, 'block': B}
      as conv_grouped_gemm, but with OCg >= 128 and ICg <= 16384 (what contraction.tf32_mma_gemm admits): per
      (batch, group) one single-pass TF32 GEMM (Tf32Shape NN, `contraction.tf32_mma_gemm [G]`) straight into the
      output slice -> [epilogue]. 'tf32'. cuDNN does not use TF32 for these grouped convolutions, so the group gate
      is the 1e-2 exception (engine.TORCH_NOT_TF32_LIMIT). #25 st10: 1.28 ms vs cuDNN 1.54 ms.
  {'kind': 'conv_folds', 'grid': G, 'block': B}
      any geometry: one kernel, rows (b, oc) by positions, the whole chain with bias and tail
      (`loop.map_output_folds`). Also the single-kernel lowering of LOWERINGS (runner.py).
  {'kind': 'conv_folds', 'map': 'tiled', 'groups': R, 'block': B, 'tiles': T, 'narrow': bool, 'unroll': U}
      depthwise (groups == IC == OC) only, opt-in through moves() (#1365): the same source and words, scheduled as
      the Level 1 depthwise package (#269): [index.narrow_readonly i32] and loop.unroll_hint U at the tap fold, then
      loop.map_output_folds_tiled [R, B, T] static_launch at the row loop (one plane per row). 'ordered', bitwise
      the untiled plan. #21's 5x5 stride-2 depthwise stage: 2.56 -> 1.42 ms (torch eager 2.31 ms).
  {'kind': 'conv_gemv_warp', 'lanes': L, 'warps': W}
      a 1x1 convolution at 1x1 spatial size with at most gemv_warp.ROWS_MAX images (the squeeze-excitation
      convolutions of #24): the GEMV out[b, oc] = tail(bias[oc] + sum_ic x[b, ic] W[oc, ic]) in the merged
      loop.warp_fold_tree form (gemv_warp.py, issue #1472): one warp per output, 32 lane carries over
      ic = 32 L s + L j + l, an explicit tree, the bias carried as a second family, the tail lane-uniform.
      IC a multiple of 32 L. 'reordered'; a move only.
  {'kind': 'conv_gemv_ordered_lanes', 'unroll': U, 'mapping': [RB, CB, RL, CL]}
      a bias-free 1x1 convolution at 1x1 spatial size as an ordered GEMM with transposed B.
      The lane map assigns outputs to threads and keeps the serial FMA chain over input channels.
  {'kind': 'conv_tf32', 'pass': 'contraction.tf32_mma' | 'contraction.tf32_window_narrow'
                               | 'contraction.tf32_window_prerounded'
                               | 'contraction.tf32_window_prerounded_periodic', 'grid': G, 'block': B}
      stride 1, dilation 1, groups 1: the bias-free TF32 direct convolution (kernelbench_conv_standard, padded
      taps skipped) as an a100-tf32-mma/v1 budget stage with the guarded contract -> epilogue in place.
      The explicit periodic plan uses the same flag and rounding stages as the original pre-rounded plan.
      With 'chunk': C < OC (the pass admits OC <= 128): one launch per C output channels (rows B*C, weight rows
      from c*C) into a [OC/C][B][C][P] workspace -> permute to NCHW with the bias and tail. When C does not
      divide OC (GoogLeNet's 208 = 128 + 64 + 16), the remainder runs as further admitted chunks and the bias/tail
      copy back to NCHW is one flat launch per (batch, chunk) (tf32_mixed_kernels). 'chunk': OC > 128 (a multiple
      of 64) is one launch over the printer's OC blocks straight to NCHW, and 'chunk': OC // 64 * 64 for other
      OC > 128 is that launch for the leading channels plus the remainder chunk (moves only; issue #1361).
  {'kind': 'conv_1x1_tf32', 'grid': G, 'block': B, 'fold': F}
      1x1 kernel, stride 1, no padding, dilation 1, groups 1, OC >= 128 and OH*OW >= 128: per image n, the NCHW
      convolution is the GEMM out[n] (OC x P) = W (OC x IC) . X[n] (IC x P) with a row-major B (Tf32Shape NN), so
      one `contraction.tf32_mma_gemm [G]` per image writes straight into the output (no im2col, no partials
      workspace, no permute) -> [epilogue: bias and tail in place, only when the node has a bias or a tail].
      With 'fold' (OC a multiple of 128: the printed tile never crosses an image), the batch is one launch: the
      batched source of batched_workload.Tf32SharedA (rows n*OC + o, the shared weight at batch stride 0, X[n]
      at batch stride IC*P, the NCHW output as [B*OC, P]), bitwise the per-image launches.
      Each output is one TF32 product per input channel accumulated from +0 in FP32: 'tf32'.
  {'kind': 'conv_1x1_rne', 'grid': G, 'k_unroll': 4, 'raster': 'column-first', 'block': B}
      h100@v0 tf32 track only (#1426): conv_1x1_tf32's per-image NN GEMM out[n] (OC x P) = W (OC x IC) . X[n]
      (IC x P) as the direct-RNE register-A WGMMA placement of #1384 (wgmma_rne), straight into the output ->
      [epilogue: bias and tail in place]. 'tf32'. The compiler decides admissibility; refused builds are dropped.
  {'kind': 'conv_wgmma', 'variant': 'conv-premised' | 'conv-pingpong' | 'conv', 'grid': G, 'block': B, 'oc_tile': BN}
      h100@v0 TF32. The rounded NCHW-to-NHWC transpose and KRSC weight pack feed
      `contraction.tf32_wgmma`. Each convolution launch covers BN output channels
      and can apply bias and activation in its store. The planner defaults to
      128 or 64 channels on wide layers. An explicit BN of 256 uses the guarded
      m64n256k8 kernel. The direct strided variant uses rectangular TMA loads on
      complete strided input columns. The premised variants use a dense im2col
      convolution followed by exact subsampling. A final gather restores NCHW
      for batched channel tiles. A single tile can write the caller output.
      The emission check requires WGMMA instructions, TMA loads and dynamic
      shared memory for every convolution tile. Guard-free im2col variants
      additionally require the stage's TF32 input premise.
  {'kind': 'conv_winograd', 'launch': [TR, groups, grid], 'block': B}
      3x3, stride 1, dilation 1, groups 1, padding <= 2, IC a multiple of 8: the FP32
      Winograd F(2x2, 3x3) source of #466 (bench/kernelbench/l1/conv/conv_transpose_common/winograd.py) under
      `contraction.ordered_fp32_conv [TR, groups, grid]`, once per 32-channel slice of OC. The checked template
      (analyses/winograd/WinogradTemplate.v) fixes the source's weight layout to the transposed, flipped
      w'[ic, oc, 2-k, 2-l] and its printer (emit/WinogradConvPrinter.v) to OC = 32, IC % 8 = 0, an even input
      height and an input width that is a multiple of 4. So the group is: [weight: w'[s][ic][oc][a][b] =
      w[32s + oc, ic, 2-a, 2-b] into a workspace] -> [pad: the input with zero rows/columns appended on the high
      side up to (even H, W rounded up to 4), only when needed; an appended +0 is the word the source's inside
      flag would select] -> per slice s, the Winograd stage over rows (b, oc mod 32) with low padding P = p
      (transposed padding 2 - p) into a [OC/32][B*32][OH'*OW'] workspace -> [gather: crop to OH x OW, permute to
      NCHW, + bias, tail]. OC not a multiple of 32 (GoogLeNet's 208) runs ceil(OC/32) slices over a weight
      workspace whose channels past OC are +0; the gather never reads them. Every output is (B^T d B) (.) (G g G^T) chained over ic by FMA, then A^T M A: other
      strict FP32 operations, so 'reordered'. TR is 2 or 4 (TR 1, 8 and 16 are admitted but exceed the printed
      kernel's 48 KiB workgroup memory, so emission keeps the slow unfused output-fold selection; groups 2 is
      refused: the printed kernel runs one group).
  {'kind': 'conv_winograd_gemm', 'tile': [BM, BN, BK, WM, WN, LM, blocks], 'block': B}
      3x3, stride 1, dilation 1, groups 1, padding <= 1: the unfused Winograd F(2x2, 3x3) of winograd_gemm.py, the
      #466 source's operations in four kernels: weight transform and input transform (loop.parallelize, one store
      per xi into 16 separated workspace slices), the 16 channel sums as one batched ordered_fp32_tiles GEMM (BM
      divides OC), and the output transform with bias and tail. The words of conv_winograd; 'reordered'.
  {'kind': 'conv_s2d', 'tile': [BM, BN, BK, WM, WN, LM, blocks], 'block': B}
      square stride s >= 2, groups 1, dilation 1: space_to_depth.py regroups the padded input into s*s phases per
      channel and the filter into a ceil(K/s) kernel (zero taps past it), so the convolution is a stride-1 unpadded
      one that contraction.ordered_fp32_conv maps as an implicit GEMM, then the epilogue (bias, tail). No im2col
      workspace (AlexNet's 11x11 stride-4 stem). The terms in another order plus fma(y, +0, acc) taps: 'reordered'.
  {'kind': 'conv_fft', 'n': N, 'tiles': {stage: tile}, 'block': B, 'weight': [grid, block]}
      stride 1, dilation 1, groups 1, kernel at least 5 x 5, padded planes within N x N (N = 16, 32, 64): the FFT
      convolution of conv_fft.py, a pipeline of exact FP32 kernels: twiddle tables, the input's forward transform
      as two GEMMs (contraction.ordered_fp32_tiles), a re-layout per frequency, the filter transform (two folds), the
      complex channel product as one real GEMM per frequency, the inverse as two GEMMs, then crop, bias and tail.
      'reordered'.

Workspaces are shared by size (`ws:conv-<what>:<elements>`): groups run one at a time on one stream.
"""
from __future__ import annotations

import math
import os
import sys
from dataclasses import dataclass, replace
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import lower  # noqa: E402
import depthwise_nhwc  # noqa: E402
import space_to_depth  # noqa: E402
import splitk  # noqa: E402
import winograd_gemm  # noqa: E402
import gemv_warp  # noqa: E402
from bench.kernelbench.l1.conv.conv_standard import workload as standard  # noqa: E402
from bench.kernelbench.l1.conv.conv_standard.workload import Conv  # noqa: E402
from bench.kernelbench.l1.conv.conv_standard import nhwc, prerounded  # noqa: E402
from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape  # noqa: E402
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape  # noqa: E402
from bench.kernelbench.l1.gemm.tf32_mma_gemm.batched_workload import Tf32SharedA, batch_fits  # noqa: E402
from bench.kernelbench.l1.gemm.tf32_mma_gemm.splitk_workload import Tf32SplitK  # noqa: E402

FAMILY = 'conv'
KINDS = {'conv_direct', 'conv_gemm', 'conv_folds', 'conv_tf32', 'conv_1x1_tf32', 'conv_1x1_rne', 'conv_wgmma',
         'conv_winograd', 'conv_fft',
         'conv_grouped', 'conv_grouped_gemm', 'conv_grouped_tf32', 'conv_winograd_gemm', 'conv_s2d', 'conv_nhwc_row_run',
         'conv_gemv_warp', 'conv_gemv_ordered_lanes', 'conv_depthwise_nhwc'}
TAIL_OPS = {'relu', 'hardtanh', 'silu'}      # hardtanh (ReLU6) with its bounds in the tail name (lower.tail_name)
TF32_POLICY = 'a100-tf32-mma/v1'
# The TF32 direct-convolution passes; the pre-rounded one (design G2) runs exact flag and rounding stages first
TF32_PASSES = ('contraction.tf32_mma', 'contraction.tf32_window_narrow', prerounded.PASS)
NARROW_PASS = 'contraction.tf32_window_narrow'
PERIODIC_PASS = 'contraction.tf32_window_prerounded_periodic'
OP = 'aten.convolution.default'

# Implicit-GEMM tiles of contraction.ordered_fp32_conv (BM must divide OC): the #54/#59 tiles, the small-shape
# tiles of kernelbench_conv_fp32/shapes.py, and GEMM tiles of plans.TILES. BM = 6 (LeNet's OC) is refused
# (unproved-premise for every 6-row tile tried), so OC 6 takes the GEMM or fold lowering.
CONV_TILES = [(64, 128, 16, 16, 64, 2, 1), (64, 128, 24, 16, 64, 2, 1), (64, 128, 8, 16, 64, 2, 1),
              (64, 64, 16, 32, 32, 4, 1), (64, 64, 8, 32, 32, 4, 1), (32, 128, 16, 16, 64, 2, 1),
              (32, 64, 16, 16, 32, 2, 1), (128, 128, 16, 32, 64, 4, 1), (128, 64, 16, 32, 32, 4, 2),
              (16, 64, 8, 16, 64, 2, 1), (16, 128, 8, 16, 64, 2, 1), (8, 64, 8, 8, 64, 2, 1),
              (8, 128, 8, 8, 64, 2, 1),
              # BN = 32 for small planes (7 x 7 = 49 positions: BN must not exceed the plane)
              (64, 32, 16, 32, 32, 4, 1), (32, 32, 16, 32, 32, 4, 1), (16, 32, 8, 16, 32, 4, 1),
              # BM = 96 for OC a multiple of 96 but not of 64 (AlexNet's 96, 192, 384; probed for conv_s2d)
              (96, 128, 16, 48, 64, 4, 1), (96, 128, 8, 48, 64, 4, 1), (96, 64, 16, 48, 32, 4, 1),
              (96, 128, 16, 96, 32, 8, 1), (96, 32, 16, 48, 32, 4, 1), (96, 64, 8, 48, 32, 4, 1)]
GEMM_TILES = [(64, 64, 16, 32, 32, 4, 1), (128, 64, 16, 32, 32, 4, 2), (128, 128, 16, 32, 64, 4, 2),
              (64, 128, 16, 32, 64, 4, 1), (64, 64, 8, 32, 32, 4, 1), (128, 128, 16, 32, 64, 4, 1),
              (64, 32, 16, 32, 32, 4, 1), (32, 64, 8, 16, 32, 4, 1),
              # narrow N (small OC): one warp column; BN need not divide N (the last column tile is guarded)
              (128, 16, 8, 128, 16, 32, 1), (64, 16, 8, 64, 16, 16, 1), (128, 4, 8, 128, 4, 32, 1),
              # short M (BM must divide chunk*P: 14 x 14 planes in batches of 10 give 1960 = 8 * 245)
              (16, 64, 8, 16, 64, 2, 1), (8, 64, 8, 8, 64, 2, 1)]
BLOCKS = (128, 256, 512)
GROUPED_LAUNCHES = 256         # conv_grouped: at most this many (batch, group) launches in one group
FOLD_BLOCKS = (64, 128, 256)
TF32_GRIDS = (108, 216, 432, 864, 1728, 3456)   # moves only (tf32_plan's default grid stays 216); 1728/3456 for
                                                 # many-tile stages (#13's OC = 64 1x1: 65,536 tiles, 2026-11-30)
NHWC_ROW_RUN_GRIDS = (432, 864, 1728)
# The packed row-run move (conv_nhwc_row_run) is offered for these (IC, OC, spatial, kernel, padding) geometries only:
# where #1446 measured it faster than the direct kernel per stage (#5 conv2 -21%, conv3 -24%, conv4 -24%, conv5 -19%
# at batch 1024; #27's 128->256 and 256->256 at 56 x 56, batch 8, -12% and -7%). The beam still chooses per stage
# (VGG's 56 x 56 layers share #27's geometry at batch 10, where the move measured +14%).
NHWC_ROW_RUN_GEOMETRIES = frozenset({
    (96, 256, (27, 27), (5, 5), (2, 2)), (256, 384, (13, 13), (3, 3), (1, 1)), (384, 384, (13, 13), (3, 3), (1, 1)),
    (384, 256, (13, 13), (3, 3), (1, 1)), (128, 256, (56, 56), (3, 3), (1, 1)), (256, 256, (56, 56), (3, 3), (1, 1))})
SLICES = (1, 2, 4, 8)
SPLIT_GRIDS = (108, 216, 432, 864)
SPLIT_K_LIMIT = 10240
SPLIT_BM = (128, 64)            # sg_print_tiles of contraction.split_tf32_mma: BM in {128, 64} dividing the rows
SPLIT_BN_MIN = 32               # ... and BN in {128, 96, 64, 32} with BN <= N = OC (the first valid tile is taken)
# The single-pass TF32 GEMM (contraction.tf32_mma_gemm, #834/#841): rows padded to 128, OC >= 128, K/S <= 16384.
SINGLE_BM, SINGLE_MIN = 128, 128
SINGLE_K_LIMIT = 65536 if lower.TF32_PREMISE else 16384   # tm_free_kact_limit under the v2 premise
SINGLE_GRIDS = (108, 216, 432, 864)
# Plain TF32 direct convolutions (contraction.tf32_mma / tf32_window_narrow: one TF32 product per term) miss the
# absolute allclose(1e-4, 1e-4) gate as cuDNN TF32 does; the tf32 track holds them to PyTorch's pinned error on the
# same stage (engine.pinned_stage_error), so they are offered there. KCERT_CONV_TF32_DIRECT=0 withholds them.
TF32_DIRECT = os.environ.get('KCERT_CONV_TF32_DIRECT', '1') == '1'
# The OC-block conv_tf32 moves for OC > 128 (tf32_chunks, tf32_blocked_plans; issue #1361). KCERT_CONV_TF32_OCBLOCK=0
# withholds them (the search space before #1361).
TF32_OC_BLOCKS = os.environ.get('KCERT_CONV_TF32_OCBLOCK', '1') == '1'
TF32_OC = 128                  # tf32_mma geometry (Tf32ConvPrinter tg_select_geometry): one OC block of all channels,
TF32_CHUNKS = (64, 128)        # OC <= 64 or (OC <= 128 and OC % 32 = 0); wider layers run per OC chunk, or (a move,
                               # tf32_chunks) as one launch over OC blocks
CHUNK_WORDS = 1 << 28          # at most this many words in one chunk's im2col workspace (1 GiB)
INDEX_LIMIT = 1 << 31          # implicit-GEMM views and im2col workspaces keep 32-bit term offsets
WINOGRAD_TR = (2, 4)           # printed tile rows (32/TR even, workgroup words within 48 KiB)
WINOGRAD_GRIDS = (108, 216, 432, 864, 1728)
WINOGRAD_OC = 32               # output channels of the printed kernel (one launch per slice)
WINOGRAD_KC = 8                # input-channel chunk of the printed kernel


# ---------------------------------------------------------------- geometry

@dataclass(frozen=True)
class Geometry:
    batch: int
    ic: int
    oc: int
    spatial: tuple
    kernel: tuple
    stride: tuple
    padding: tuple
    dilation: tuple
    groups: int
    bias: bool

    @property
    def out(self):
        return tuple((s + 2 * p - d * (k - 1) - 1) // st + 1 for s, k, st, p, d in
                     zip(self.spatial, self.kernel, self.stride, self.padding, self.dilation))

    @property
    def icg(self):
        return self.ic // self.groups

    @property
    def ocg(self):
        return self.oc // self.groups

    @property
    def plane(self):
        return math.prod(self.spatial)

    @property
    def out_plane(self):
        return math.prod(self.out)

    @property
    def taps(self):
        return math.prod(self.kernel)

    @property
    def terms(self):
        return self.icg * self.taps

    @property
    def inputs(self):
        return self.batch * self.ic * self.plane

    @property
    def weights(self):
        return self.oc * self.terms

    @property
    def outputs(self):
        return self.batch * self.oc * self.out_plane

    @property
    def padded_spatial(self):
        return tuple(s + 2 * p for s, p in zip(self.spatial, self.padding))

    @property
    def padded(self):
        return any(self.padding)

    @property
    def unit(self):
        """The class of the implicit-GEMM and TF32 direct passes (padding is staged or skipped)."""
        return self.groups == 1 and all(s == 1 for s in self.stride) and all(d == 1 for d in self.dilation)

    def notes(self):
        return {'batch': self.batch, 'ic': self.ic, 'oc': self.oc, 'spatial': list(self.spatial),
                'kernel': list(self.kernel), 'stride': list(self.stride), 'padding': list(self.padding),
                'dilation': list(self.dilation), 'groups': self.groups, 'has_bias': self.bias}

    @classmethod
    def of(cls, info):
        return cls(info['batch'], info['ic'], info['oc'], tuple(info['spatial']), tuple(info['kernel']),
                   tuple(info['stride']), tuple(info['padding']), tuple(info['dilation']), info['groups'],
                   info['has_bias'])


def image_out(info, g, b):
    """The output words before image b: b*OC*OH*OW, or b*info['out_pitch'] when the output of each image is a slot
    of a wider tensor (family_catslots 'pitched' branches, issue #1408). Only plans whose every store to the output
    is one launch per image honour it; family_catslots checks that the stores tile the cat output."""
    return b * info.get('out_pitch', g.oc * g.out_plane)


def as_2d(view):
    """A rank-3 (Conv1d) view [N, C, L] as [N, C, L, 1]."""
    return dict(view, shape=list(view['shape']) + [1], stride=list(view['stride']) + [1])


def geometry(node, values):
    args = list(node['args']) + [None] * (9 - len(node['args']))
    x, w = lower.tensor(values, args[0]), lower.tensor(values, args[1])
    if len(x['shape']) == 3 and len(w['shape']) == 3 and len(values[node['outputs']['tensor']]['shape']) == 3 \
            and not args[6]:
        # Conv1d: the 2D convolution over [N, C, L, 1] with a [K, 1] kernel (same words, same order)
        node = dict(node, args=[args[0], args[1], args[2], list(args[3]) + [1], list(args[4]) + [0],
                                list(args[5]) + [1], args[6], list(args[7]) + [0], args[8]])
        values = dict(values, **{args[0]['tensor']: as_2d(x), args[1]['tensor']: as_2d(w),
                                 node['outputs']['tensor']: as_2d(values[node['outputs']['tensor']])})
        args = list(node['args'])
        x, w = lower.tensor(values, args[0]), lower.tensor(values, args[1])
    b = values[args[2]['tensor']] if isinstance(args[2], dict) and 'tensor' in args[2] else None
    out = values[node['outputs']['tensor']]
    lower.require_f32(OP, x, w, out, *([b] if b else []))
    stride, padding, dilation, transposed, output_padding, groups = args[3:9]
    if node['kwargs']:
        raise lower.Unsupported(OP, 'keyword arguments')
    if transposed:
        raise lower.Unsupported(OP, 'transposed convolution')
    if len(x['shape']) != 4 or len(w['shape']) != 4:
        raise lower.Unsupported(OP, f"rank {len(x['shape'])} (2D only)")
    for name, v in (('input', x), ('weight', w), ('output', out)):
        if not lower.contiguous(v['shape'], v['stride']):
            raise lower.Unsupported(OP, f'strided {name}')
    if b is not None and (len(b['shape']) != 1 or not lower.contiguous(b['shape'], b['stride'])):
        raise lower.Unsupported(OP, 'bias layout')
    batch, ic, h, wd = x['shape']
    oc, icg, kh, kw = w['shape']
    g = Geometry(batch, ic, oc, (h, wd), (kh, kw), tuple(stride), tuple(padding), tuple(dilation), groups,
                 b is not None)
    if icg * groups != ic or oc % groups or list(out['shape']) != [batch, oc, *g.out]:
        raise lower.Unsupported(OP, 'inconsistent shapes')
    # Keep the original geometry envelope for the other convolution plans.
    if any(p > s for p, s in zip(g.padding, g.spatial)) and not depthwise_nhwc.admissible(g):
        raise lower.Unsupported(OP, 'padding above the extent')
    return g, x, w, b, out


# ---------------------------------------------------------------- sources

HEADER = 'module attributes {gpu.container_module} {\n  gpu.module @device {\n'
FOOTER = '      gpu.return\n    }\n  }\n}\n'


class Body:
    """Root constants (deduplicated by value) and body lines of a generated source."""

    def __init__(self):
        self.constants, self.names = [], {}

    def index(self, value):
        key = ('index', value)
        if key not in self.names:
            self.names[key] = f'%c{value}'
            self.constants.append(f'%c{value} = arith.constant {value} : index')
        return self.names[key]

    def f32(self, word):
        key = ('f32', word)
        if key not in self.names:
            self.names[key] = f'%f{word:08x}'
            self.constants.append(f'%f{word:08x} = arith.constant 0x{word:08X} : f32')
        return self.names[key]

    def root(self):
        return ['%zero = arith.constant 0 : index', '%one = arith.constant 1 : index'] + self.constants


def indent(lines, spaces):
    return ''.join(' ' * spaces + line + '\n' for line in lines)


def tail_lines(body, value, tail, prefix='e'):
    """The fused elementwise ops after the anchor, with lower.unary_body's operations (ReLU: ole -> select +0;
    ReLU6/hardtanh: the two ordered compares and selects against its bounds, lower.tail_name), constants as root
    constants of `body`."""
    import re
    lines = []
    for i, op in enumerate(tail):
        kind, args = lower.tail_kind(op)
        if kind == 'relu':
            zero = body.f32(0)
            lines += [f'%{prefix}p{i} = arith.cmpf ole, {value}, {zero} : f32',
                      f'%{prefix}r{i} = arith.select %{prefix}p{i}, {zero}, {value} : f32']
        elif kind in ('hardtanh', 'silu'):
            unary, constants = lower.unary_body(kind, args)
            names = {name: body.f32(word) for name, word in constants.items()}

            def rename(match, i=i, value=value, names=names):
                token = match.group(0)
                return names.get(token) or (value if token == '%x0' else f'%{prefix}r{i}' if token == '%r'
                                            else f'%{prefix}{i}_{token[1:]}')
            lines += [re.sub(r'%[A-Za-z_][A-Za-z0-9_]*', rename, line) for line in unary]
        else:
            raise lower.Unsupported(OP, f'no fused tail for {op}')
        value = f'%{prefix}r{i}'
    return lines, value


def window_lines(body, g, oh, ow, kh, kw):
    """Input row/column of a tap and its inside flag, with the construction's wrap: c = o*s + k*d (padded
    coordinate), inside = P <= c < S + P, column = (c + S - P) mod S."""
    lines, coords, flags = [], [], []
    for a, o, k, s, st, p, d in zip('hw', (oh, ow), (kh, kw), g.spatial, g.stride, g.padding, g.dilation):
        so, kd = o, k
        if st > 1:
            so = f'%so_{a}'
            lines.append(f'{so} = arith.muli {o}, {body.index(st)} : index')
        if d > 1:
            kd = f'%kd_{a}'
            lines.append(f'{kd} = arith.muli {k}, {body.index(d)} : index')
        lines.append(f'%pc_{a} = arith.addi {so}, {kd} : index')
        if p:
            lines += [f'%lo_{a} = arith.cmpi uge, %pc_{a}, {body.index(p)} : index',
                      f'%hi_{a} = arith.cmpi ult, %pc_{a}, {body.index(s + p)} : index',
                      f'%in_{a} = arith.andi %lo_{a}, %hi_{a} : i1',
                      f'%sh_{a} = arith.addi %pc_{a}, {body.index(s - p if p <= s else (-p) % s)} : index',
                      f'%ic_{a} = arith.remui %sh_{a}, {body.index(s)} : index']
            coords.append(f'%ic_{a}')
            flags.append(f'%in_{a}')
        else:
            coords.append(f'%pc_{a}')
    if len(flags) == 2:
        lines.append('%inside = arith.andi %in_h, %in_w : i1')
        flag = '%inside'
    else:
        flag = flags[0] if flags else None
    return lines, coords, flag


def folds_source(g: Geometry, tail):
    """One kernel: rows r = b*OC + oc (caller bound), positions p, the ordered chain, bias, tail, one store."""
    body = Body()
    n_in, n_w, n_out = g.inputs, g.weights, g.outputs
    oc, ocg = body.index(g.oc), body.index(g.ocg)
    row = [f'%batch = arith.divui %r, {oc} : index', f'%channel = arith.remui %r, {oc} : index',
           f'%group = arith.divui %channel, {ocg} : index',
           f'%bbase = arith.muli %batch, {body.index(g.ic * g.plane)} : index',
           f'%gbase = arith.muli %group, {body.index(g.icg * g.plane)} : index',
           '%base = arith.addi %bbase, %gbase : index',
           f'%wbase = arith.muli %channel, {body.index(g.terms)} : index',
           f'%obase = arith.muli %r, {body.index(g.out_plane)} : index']
    position = [f'%oh = arith.divui %p, {body.index(g.out[1])} : index',
                f'%ow = arith.remui %p, {body.index(g.out[1])} : index']
    term = [f'%icl = arith.divui %t, {body.index(g.taps)} : index', f'%tap = arith.remui %t, {body.index(g.taps)} : index',
            f'%kh = arith.divui %tap, {body.index(g.kernel[1])} : index',
            f'%kw = arith.remui %tap, {body.index(g.kernel[1])} : index']
    lines, (ch, cw), flag = window_lines(body, g, '%oh', '%ow', '%kh', '%kw')
    term += lines
    term += [f'%chan = arith.muli %icl, {body.index(g.plane)} : index',
             f'%rowo = arith.muli {ch}, {body.index(g.spatial[1])} : index',
             f'%a0 = arith.addi %base, %chan : index', '%a1 = arith.addi %a0, %rowo : index',
             f'%address = arith.addi %a1, {cw} : index',
             f'%xl = memref.load %input[%address] : memref<{n_in}xf32>']
    if flag:
        term.append(f'%x = arith.select {flag}, %xl, {body.f32(0)} : f32')
    x = '%x' if flag else '%xl'
    term += ['%widx = arith.addi %wbase, %t : index', f'%w = memref.load %weight[%widx] : memref<{n_w}xf32>',
             f'%next = math.fma {x}, %w, %acc : f32']
    epilogue, value = [], '%sum'
    if g.bias:
        epilogue += [f'%bv = memref.load %bias[%channel] : memref<{g.oc}xf32>', '%biased = arith.addf %sum, %bv : f32']
        value = '%biased'
    more, value = tail_lines(body, value, tail)
    epilogue += more
    epilogue += ['%oidx = arith.addi %obase, %p : index', f'memref.store {value}, %output[%oidx] : memref<{n_out}xf32>']
    zero = body.f32(0)
    bias_parameter = f', %bias: memref<{g.oc}xf32>' if g.bias else ''
    root = body.root()
    text = (HEADER + f'    gpu.func @conv_folds(%input: memref<{n_in}xf32>, %weight: memref<{n_w}xf32>{bias_parameter}, '
            f'%output: memref<{n_out}xf32>, %rows: index) kernel {{\n' + indent(root, 6) +
            '      scf.for %r = %zero to %rows step %one {\n' + indent(row, 8) +
            f'        scf.for %p = %zero to {body.index(g.out_plane)} step %one {{\n' + indent(position, 10) +
            f'          %sum = scf.for %t = %zero to {body.index(g.terms)} step %one iter_args(%acc = {zero}) -> (f32) {{\n' +
            indent(term, 12) + '            scf.yield %next : f32\n          }\n' + indent(epilogue, 10) +
            '        }\n      }\n' + FOOTER)
    # body.index() during the loop headers may append constants after `root` was taken: rebuild once more.
    root2 = body.root()
    if root2 != root:
        text = text.replace(indent(root, 6), indent(root2, 6), 1)
    return text.encode(), len(root2)


def pad_source(g: Geometry):
    """y[i] over (b, ic, hp, wp) of the padded input: x at the wrapped coordinate, or +0 outside."""
    body = Body()
    hp, wp = g.padded_spatial
    n_in, n_pad = g.inputs, g.batch * g.ic * hp * wp
    lines = [f'%bc = arith.divui %i, {body.index(hp * wp)} : index', f'%rest = arith.remui %i, {body.index(hp * wp)} : index',
             f'%oh = arith.divui %rest, {body.index(wp)} : index', f'%ow = arith.remui %rest, {body.index(wp)} : index']
    unit = Geometry(g.batch, g.ic, g.oc, g.spatial, (1, 1), (1, 1), g.padding, (1, 1), 1, False)
    more, (ch, cw), flag = window_lines(body, unit, '%oh', '%ow', '%zero', '%zero')
    lines += more
    lines += [f'%chan = arith.muli %bc, {body.index(g.plane)} : index',
              f'%rowo = arith.muli {ch}, {body.index(g.spatial[1])} : index',
              '%a1 = arith.addi %chan, %rowo : index', f'%address = arith.addi %a1, {cw} : index',
              f'%xl = memref.load %input[%address] : memref<{n_in}xf32>',
              f'%x = arith.select {flag}, %xl, {body.f32(0)} : f32',
              f'memref.store %x, %output[%i] : memref<{n_pad}xf32>']
    root = body.root()
    text = (HEADER + f'    gpu.func @conv_pad(%input: memref<{n_in}xf32>, %output: memref<{n_pad}xf32>, %count: index) kernel {{\n'
            + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    return text.encode(), len(root), n_pad


def epilogue_source(g: Geometry, tail):
    """In place over the NCHW output: v = out[i] (+ bias[(i / OP) mod OC]) then the tail."""
    body = Body()
    n = g.outputs
    lines = [f'%v = memref.load %output[%i] : memref<{n}xf32>']
    value = '%v'
    if g.bias:
        lines += [f'%plane = arith.divui %i, {body.index(g.out_plane)} : index',
                  f'%channel = arith.remui %plane, {body.index(g.oc)} : index',
                  f'%bv = memref.load %bias[%channel] : memref<{g.oc}xf32>', '%biased = arith.addf %v, %bv : f32']
        value = '%biased'
    more, value = tail_lines(body, value, tail)
    lines += more + [f'memref.store {value}, %output[%i] : memref<{n}xf32>']
    root = body.root()
    bias_parameter = f', %bias: memref<{g.oc}xf32>' if g.bias else ''
    text = (HEADER + f'    gpu.func @conv_epilogue(%output: memref<{n}xf32>{bias_parameter}, %count: index) kernel {{\n'
            + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    return text.encode(), len(root)


def im2col_source(g: Geometry, chunk, rows=None):
    """col[(b*P + p)*K + k] for the chunk's batches: the (zero-padded) input word of term k at position p. With
    `rows` > chunk*P (rows padded to the partials tile), the extra rows wrap b modulo chunk: they repeat input
    words, and no reduce reads their partials."""
    body = Body()
    k, P = g.terms, g.out_plane
    rows = rows or chunk * P
    n_in, n_col = chunk * g.ic * g.plane, rows * k
    batch = [f'%b = arith.divui %bp, {body.index(P)} : index'] if rows == chunk * P else \
        [f'%bq = arith.divui %bp, {body.index(P)} : index', f'%b = arith.remui %bq, {body.index(chunk)} : index']
    lines = [f'%k = arith.remui %i, {body.index(k)} : index', f'%bp = arith.divui %i, {body.index(k)} : index',
             *batch, f'%p = arith.remui %bp, {body.index(P)} : index',
             f'%oh = arith.divui %p, {body.index(g.out[1])} : index', f'%ow = arith.remui %p, {body.index(g.out[1])} : index',
             f'%icl = arith.divui %k, {body.index(g.taps)} : index', f'%tap = arith.remui %k, {body.index(g.taps)} : index',
             f'%kh = arith.divui %tap, {body.index(g.kernel[1])} : index',
             f'%kw = arith.remui %tap, {body.index(g.kernel[1])} : index']
    more, (ch, cw), flag = window_lines(body, g, '%oh', '%ow', '%kh', '%kw')
    lines += more
    lines += [f'%bb = arith.muli %b, {body.index(g.ic * g.plane)} : index',
              f'%chan = arith.muli %icl, {body.index(g.plane)} : index',
              f'%rowo = arith.muli {ch}, {body.index(g.spatial[1])} : index',
              '%a0 = arith.addi %bb, %chan : index', '%a1 = arith.addi %a0, %rowo : index',
              f'%address = arith.addi %a1, {cw} : index',
              f'%xl = memref.load %input[%address] : memref<{n_in}xf32>']
    value = '%xl'
    if flag:
        lines.append(f'%x = arith.select {flag}, %xl, {body.f32(0)} : f32')
        value = '%x'
    lines.append(f'memref.store {value}, %output[%i] : memref<{n_col}xf32>')
    root = body.root()
    text = (HEADER + f'    gpu.func @conv_im2col(%input: memref<{n_in}xf32>, %output: memref<{n_col}xf32>, %count: index) kernel {{\n'
            + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    return text.encode(), len(root), n_in, n_col


def reduce_source(g: Geometry, chunk, slices, tail, rows=None):
    """out[(b*OC + oc)*P + p] = tail((+0 + W[0][(b*P + p)*OC + oc]) + ... (+ bias[oc])) for the chunk's batches.
    One slice: the partial word itself (one flat loop). More: rows (b, oc) by positions with the slice fold.
    `rows`: the partials rows per slice (chunk*P, or padded up to the tile)."""
    body = Body()
    P, oc = g.out_plane, g.oc
    m = rows or chunk * P
    n_w, n_out = slices * m * oc, chunk * oc * P
    bias_parameter = f', %bias: memref<{oc}xf32>' if g.bias else ''
    if slices == 1:
        lines = [f'%p = arith.remui %i, {body.index(P)} : index', f'%r = arith.divui %i, {body.index(P)} : index',
                 f'%channel = arith.remui %r, {body.index(oc)} : index', f'%b = arith.divui %r, {body.index(oc)} : index',
                 f'%bp0 = arith.muli %b, {body.index(P)} : index', '%bp = arith.addi %bp0, %p : index',
                 f'%s0 = arith.muli %bp, {body.index(oc)} : index', '%src = arith.addi %s0, %channel : index',
                 f'%v = memref.load %w[%src] : memref<{n_w}xf32>']
        value = '%v'
        if g.bias:
            lines += [f'%bv = memref.load %bias[%channel] : memref<{oc}xf32>', '%biased = arith.addf %v, %bv : f32']
            value = '%biased'
        more, value = tail_lines(body, value, tail)
        lines += more + [f'memref.store {value}, %out[%i] : memref<{n_out}xf32>']
        root = body.root()
        text = (HEADER + f'    gpu.func @conv_reduce(%w: memref<{n_w}xf32>, %out: memref<{n_out}xf32>{bias_parameter}, %count: index) kernel {{\n'
                + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
        return text.encode(), len(root), n_w, n_out
    zero = body.f32(0)
    row = [f'%channel = arith.remui %r, {body.index(oc)} : index', f'%b = arith.divui %r, {body.index(oc)} : index',
           f'%bp0 = arith.muli %b, {body.index(P)} : index', f'%obase = arith.muli %r, {body.index(P)} : index']
    position = ['%bp = arith.addi %bp0, %p : index', f'%s0 = arith.muli %bp, {body.index(oc)} : index',
                '%src = arith.addi %s0, %channel : index']
    fold = [f'%qo = arith.muli %q, {body.index(m * oc)} : index', '%qi = arith.addi %qo, %src : index',
            f'%x = memref.load %w[%qi] : memref<{n_w}xf32>', '%next = arith.addf %acc, %x : f32']
    epilogue, value = [], '%total'
    if g.bias:
        epilogue += [f'%bv = memref.load %bias[%channel] : memref<{oc}xf32>', '%biased = arith.addf %total, %bv : f32']
        value = '%biased'
    more, value = tail_lines(body, value, tail)
    epilogue += more + ['%oidx = arith.addi %obase, %p : index', f'memref.store {value}, %out[%oidx] : memref<{n_out}xf32>']
    bounds = (body.index(P), body.index(slices))
    root = body.root()
    text = (HEADER + f'    gpu.func @conv_reduce(%w: memref<{n_w}xf32>, %out: memref<{n_out}xf32>{bias_parameter}, %rows: index) kernel {{\n'
            + indent(root, 6) + '      scf.for %r = %zero to %rows step %one {\n' + indent(row, 8) +
            f'        scf.for %p = %zero to {bounds[0]} step %one {{\n' + indent(position, 10) +
            f'          %total = scf.for %q = %zero to {bounds[1]} step %one iter_args(%acc = {zero}) -> (f32) {{\n' +
            indent(fold, 12) + '            scf.yield %next : f32\n          }\n' + indent(epilogue, 10) +
            '        }\n      }\n' + FOOTER)
    return text.encode(), len(root), n_w, n_out


# ---------------------------------------------------------------- contracts and kernels

def flat_contract(sizes, scalar_upper, *, readable_written=()):
    """Buffers (elements, role) with role 'in' (read-only, initialized), 'out' (write-only) or 'inout'."""
    buffers = []
    for i, (elements, role) in enumerate(sizes):
        buffers.append({'argument': i, 'alignment': 4, 'readable': role != 'out', 'writable': role != 'in',
                        'initialized': [{'start': ['view_offset', i], 'length': ['constant', 4 * elements]}]
                        if role != 'out' else []})
    separations = [[i, j] for i in range(len(sizes)) for j in range(i + 1, len(sizes))
                   if sizes[i][1] != 'in' or sizes[j][1] != 'in']
    return {'schema': 'kcert.source-contract/v1', 'buffers': buffers,
            'scalars': [{'argument': len(sizes), 'lower': 0, 'upper': scalar_upper}],
            'separations': separations}


def flat_witness(sizes):
    return lower.witness([(4 * elements, role != 'in') for elements, role in sizes], [0])


def kernel(family, source, contract, witness, steps, arguments, notes, policy='exact', **extra):
    return lower.Kernel(family=family, source=source, contract=contract, witness=witness, steps=steps,
                        arguments=arguments, policy=policy, notes=notes, **extra)


def pad_kernel(g, info, workspace, block):
    source, site, n_pad = pad_source(g)
    sizes = [(g.inputs, 'in'), (n_pad, 'out')]
    return kernel('conv_pad', source, flat_contract(sizes, n_pad), flat_witness(sizes),
                  [('loop.parallelize', [site], [min(65535, math.ceil(n_pad / block)), block], [])],
                  [('buffer', *info['a']), ('buffer', workspace, 0), ('integer', n_pad)],
                  {'n': n_pad, 'padding': list(g.padding)})


def epilogue_kernel(g, info, out, tail, block):
    source, site = epilogue_source(g, tail)
    sizes = [(g.outputs, 'inout')] + ([(g.oc, 'in')] if g.bias else [])
    arguments = [('buffer', *out)] + ([('buffer', *info['bias'])] if g.bias else []) + [('integer', g.outputs)]
    contract = flat_contract(sizes, g.outputs)
    if g.outputs % 4 == 0 and int(out[1]) % 4 == 0:
        contract['buffers'][0]['alignment'] = 16
        grid = max(1, min(65535, math.ceil((g.outputs // 4) / block)))
        steps = [
            ('loop.parallelize', [site], [grid, block], []),
            ('loop.vectorize', [site + 7], [4], []),
        ]
    else:
        steps = [('loop.parallelize', [site], [min(65535, math.ceil(g.outputs / block)), block], [])]
    return kernel('conv_epilogue', source, contract, flat_witness(sizes), steps,
                  arguments, {'n': g.outputs, 'oc': g.oc, 'bias': g.bias, 'tail': list(tail)})


def template_conv(g: Geometry):
    """The kernelbench_conv_standard geometry of the bias-free direct convolution (the input already padded
    when `padded` is False below)."""
    return Conv(g.batch * g.oc, g.oc, g.ic, g.spatial, g.kernel, None, g.padding, None, False)


def direct_kernels(g, info, plan, tail, out):
    kernels, workspaces = [], {}
    x = info['a']
    if g.padded:
        hp, wp = g.padded_spatial
        n_pad = g.batch * g.ic * hp * wp
        workspace = f'ws:conv-pad:{n_pad}'
        workspaces[workspace] = n_pad
        kernels.append(pad_kernel(g, info, workspace, plan['block']))
        x = (workspace, 0)
    t = Conv(g.batch * g.oc, g.oc, g.ic, g.padded_spatial, g.kernel)
    kernels.append(kernel('conv_direct', standard.source(t, rounded=False), standard.contract(t), standard.witness(t),
                          [('contraction.ordered_fp32_conv', [], list(plan['tile']), [])],
                          [('buffer', *x), ('buffer', *info['b']), ('buffer', *out), ('integer', t.rows)],
                          {**g.notes(), 'tile': list(plan['tile'])}))
    if g.bias or tail:
        kernels.append(epilogue_kernel(g, info, out, tail, plan['block']))
    return kernels, workspaces


def grouped_tiles(g):
    return [list(t) for t in CONV_TILES if g.ocg % t[0] == 0 and t[1] <= g.out_plane]


def grouped_ok(g):
    hp, wp = g.padded_spatial
    return (1 < g.groups < g.ic and all(s == 1 for s in g.stride) and all(d == 1 for d in g.dilation)
            and g.batch * g.groups <= GROUPED_LAUNCHES and bool(grouped_tiles(g))
            and g.batch * g.ic * hp * wp < INDEX_LIMIT and g.outputs < INDEX_LIMIT * 4)


def grouped_kernels(g, info, plan, tail, out):
    """conv_grouped: one ungrouped batch-1 ordered_fp32_conv per (batch, group) on contiguous channel slices."""
    if not grouped_ok(g):
        raise lower.Unsupported('conv_grouped', 'not a grouped stride-1 convolution with an admissible OCg tile')
    kernels, workspaces = [], {}
    x0, plane = info['a'], g.plane
    if g.padded:
        hp, wp = g.padded_spatial
        n_pad = g.batch * g.ic * hp * wp
        workspace = f'ws:conv-pad:{n_pad}'
        workspaces[workspace] = n_pad
        kernels.append(pad_kernel(g, info, workspace, plan['block']))
        x0, plane = (workspace, 0), hp * wp
    t = Conv(g.ocg, g.ocg, g.icg, g.padded_spatial, g.kernel)
    source, contract, witness = standard.source(t, rounded=False), standard.contract(t), standard.witness(t)
    notes = {**g.notes(), 'tile': list(plan['tile'])}
    for b in range(g.batch):
        for q in range(g.groups):
            x = (x0[0], x0[1] + (b * g.ic + q * g.icg) * plane)
            w = (info['b'][0], info['b'][1] + q * g.ocg * g.icg * g.taps)
            o = (out[0], out[1] + image_out(info, g, b) + q * g.ocg * g.out_plane)
            kernels.append(kernel('conv_grouped', source, contract, witness,
                                  [('contraction.ordered_fp32_conv', [], list(plan['tile']), [])],
                                  [('buffer', *x), ('buffer', *w), ('buffer', *o), ('integer', t.rows)], notes))
    if g.bias or tail:
        kernels.append(epilogue_kernel(g, info, out, tail, plan['block']))
    return kernels, workspaces


# conv_grouped_gemm tiles (ordered_fp32_tiles over LayoutShape NN, M = OCg rows, N = P): the #25/#26 prototype's
# best first (64x64x16 on OCg 80, 32x64x8 on OCg 160/320, 16x64x8 on OCg 40), then the rest of GEMM_TILES with
# BN >= 32; BM at most OCg.
GROUPED_GEMM_TILES = [(64, 64, 16, 32, 32, 4, 1), (32, 64, 8, 16, 32, 4, 1), (16, 64, 8, 16, 64, 2, 1),
                      (8, 64, 8, 8, 64, 2, 1)] + [t for t in GEMM_TILES if t[1] >= 32 and t not in (
                          (64, 64, 16, 32, 32, 4, 1), (32, 64, 8, 16, 32, 4, 1), (16, 64, 8, 16, 64, 2, 1),
                          (8, 64, 8, 8, 64, 2, 1))]


def pointwise_grouped(g):
    """A grouped (not depthwise) 1x1 unit-stride convolution without padding, within GROUPED_LAUNCHES."""
    return (1 < g.groups < g.ic and g.kernel == (1, 1) and not g.padded and all(s == 1 for s in g.stride)
            and all(d == 1 for d in g.dilation) and g.batch * g.groups <= GROUPED_LAUNCHES
            and g.inputs < INDEX_LIMIT and g.outputs < INDEX_LIMIT)


def pointwise_unit(g):
    """A 1x1 unit-stride convolution without padding, one group or grouped (not depthwise): the batched modes of
    conv_grouped_gemm (GROUPED_BATCH) need no per-(batch, group) launch limit."""
    return (g.groups < g.ic or g.groups == 1) and g.kernel == (1, 1) and not g.padded and \
        all(s == 1 for s in g.stride) and all(d == 1 for d in g.dilation) and \
        g.inputs < INDEX_LIMIT and g.outputs < INDEX_LIMIT and g.batch * g.oc * g.icg < INDEX_LIMIT


# Batched modes of conv_grouped_gemm ('batch'; absent means 'none', one launch per (batch, group)):
#   'groups': one launch per image, batched over its groups: A = the weight itself ([G*OCg, ICg] rows), B = x[b]
#             as [G][ICg][P] (batch stride ICg*P), C = out[b] as [OC][P] (unbatched when G = 1);
#   'all':    one launch over all (batch, group) pairs: A = the weight replicated B times into a workspace
#             ([B*G*OCg, ICg]), B = x as [B*G][ICg][P], C = out as [B*OC][P].
# Batched launches need BM to divide OCg (a tile's rows lie in one batch; family_bmm.tile_fits).
GROUPED_BATCH = ('none', 'groups', 'all')


def grouped_gemm_tiles(g, batch='none'):
    if batch == 'none':
        return [list(t) for t in GROUPED_GEMM_TILES if t[0] <= g.ocg] if pointwise_grouped(g) else []
    if not pointwise_unit(g):
        return []
    rows = g.batch * g.oc if batch == 'all' else g.oc
    batched = batch == 'all' or g.groups > 1
    return [list(t) for t in GROUPED_GEMM_TILES if t[1] <= g.out_plane and t[0] <= rows and
            (not batched or g.ocg % t[0] == 0)]


def grouped_gemm_plan(g, batch='none'):
    tiles = grouped_gemm_tiles(g, batch)
    if not tiles:
        return None
    plan = {'kind': 'conv_grouped_gemm', 'tile': tiles[0], 'block': 256}
    return plan if batch == 'none' else dict(plan, batch=batch)


def replicate_source(n, copies):
    """out[i] = w[i mod n] for i < copies*n: the weight repeated per image (conv_grouped_gemm 'all')."""
    body = Body()
    n_out = n * copies
    lines = [f'%src = arith.remui %i, {body.index(n)} : index',
             f'%v = memref.load %input[%src] : memref<{n}xf32>',
             f'memref.store %v, %output[%i] : memref<{n_out}xf32>']
    root = body.root()
    text = (HEADER + f'    gpu.func @conv_weight_replicate(%input: memref<{n}xf32>, %output: memref<{n_out}xf32>, %count: index) kernel {{\n'
            + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    return text.encode(), len(root), n_out


def grouped_gemm_kernels(g, info, plan, tail, out):
    """conv_grouped_gemm: ordered FP32 GEMMs W_g . X[b, g] into out[b, g], one launch per (batch, group), per image
    (batched over groups) or for the whole batch (GROUPED_BATCH)."""
    batch = plan.get('batch', 'none')
    P, icg, ocg = g.out_plane, g.icg, g.ocg
    notes = {**g.notes(), 'tile': list(plan['tile'])}
    kernels, workspaces = [], {}
    if batch == 'none':
        if not pointwise_grouped(g):
            raise lower.Unsupported('conv_grouped_gemm', 'not a grouped 1x1 unit convolution within the launch limit')
        launches = [(ocg, 0, [(info['b'][0], info['b'][1] + q * ocg * icg),
                              (info['a'][0], info['a'][1] + (b * g.ic + q * icg) * P),
                              (out[0], out[1] + image_out(info, g, b) + q * ocg * P)])
                    for b in range(g.batch) for q in range(g.groups)]
    elif batch in GROUPED_BATCH:
        if not pointwise_unit(g) or list(plan['tile']) not in grouped_gemm_tiles(g, batch):
            raise lower.Unsupported('conv_grouped_gemm', f'batch {batch}: not a 1x1 unit convolution with this tile')
        rows_of_batch = ocg if (batch == 'all' or g.groups > 1) else 0
        if batch == 'groups':
            launches = [(g.oc, rows_of_batch, [info['b'], (info['a'][0], info['a'][1] + b * g.ic * P),
                                               (out[0], out[1] + image_out(info, g, b))]) for b in range(g.batch)]
        else:
            n_w = g.oc * icg
            r_source, r_site, n_r = replicate_source(n_w, g.batch)
            r_ws = f'ws:conv-wrep:{n_r}'
            workspaces[r_ws] = n_r
            sizes = [(n_w, 'in'), (n_r, 'out')]
            kernels.append(kernel('conv_weight_replicate', r_source, flat_contract(sizes, n_r), flat_witness(sizes),
                                  [('loop.parallelize', [r_site], [min(65535, math.ceil(n_r / plan['block'])),
                                                                   plan['block']], [])],
                                  [('buffer', *info['b']), ('buffer', r_ws, 0), ('integer', n_r)], notes))
            launches = [(g.batch * g.oc, rows_of_batch, [(r_ws, 0), info['a'], out])]
    else:
        raise ValueError(batch)
    for m, batch_rows, (w, x, o) in launches:
        shape = LayoutShape(m, P, icg, 'conv_grouped_gemm', batch_rows=batch_rows)
        sizes = shape.sizes
        source, contract = shape.source(arith='fma'), shape.contract()
        witness = lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True)], [m, P, icg])
        kernels.append(kernel('conv_grouped_gemm', source, contract, witness,
                              [('contraction.ordered_fp32_tiles', [], list(plan['tile']), [])],
                              [('buffer', *w), ('buffer', *x), ('buffer', *o),
                               ('integer', m), ('integer', P), ('integer', icg)], notes))
    if g.bias or tail:
        kernels.append(epilogue_kernel(g, info, out, tail, plan['block']))
    return kernels, workspaces


def grouped_tf32_ok(g):
    return pointwise_grouped(g) and g.ocg >= SINGLE_MIN and g.out_plane >= SINGLE_MIN and g.icg <= SINGLE_K_LIMIT


def grouped_tf32_grids(g):
    tiles = math.ceil(g.ocg / SINGLE_BM) * math.ceil(g.out_plane / SINGLE_BM)
    return sorted({min(tiles, 65535)} | {t for t in SINGLE_GRIDS if t < tiles})


def grouped_tf32_plan(g):
    if not grouped_tf32_ok(g):
        return None
    return {'kind': 'conv_grouped_tf32', 'grid': [t for t in grouped_tf32_grids(g) if t <= 432][-1], 'block': 256}


def grouped_tf32_kernels(g, info, plan, tail, out):
    """conv_grouped_tf32: one single-pass TF32 GEMM per (batch, group), W_g . X[b, g] into out[b, g]."""
    if not grouped_tf32_ok(g):
        raise lower.Unsupported('conv_grouped_tf32', 'not a grouped 1x1 convolution tf32_mma_gemm admits')
    P, icg, ocg = g.out_plane, g.icg, g.ocg
    shape = Tf32Shape(ocg, P, icg, 'conv_grouped_tf32', b_transposed=False)
    sizes = shape.sizes
    source, contract = shape.source(), shape.contract()
    witness = lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True)], [ocg, P, icg])
    notes = {**g.notes(), 'grid': plan['grid'], 'tail': list(tail)}
    kernels = []
    for b in range(g.batch):
        for q in range(g.groups):
            kernels.append(kernel('conv_grouped_tf32', source, contract, witness,
                                  [('contraction.tf32_mma_gemm', [], [plan['grid']], [])],
                                  [('buffer', info['b'][0], info['b'][1] + q * ocg * icg),
                                   ('buffer', info['a'][0], info['a'][1] + (b * g.ic + q * icg) * P),
                                   ('buffer', out[0], out[1] + image_out(info, g, b) + q * ocg * P),
                                   ('integer', ocg), ('integer', P), ('integer', icg)], notes, policy=TF32_POLICY))
    if g.bias or tail:
        kernels.append(epilogue_kernel(g, info, out, tail, plan['block']))
    return kernels, {}


def grouped_plan(g):
    return {'kind': 'conv_grouped', 'tile': grouped_tiles(g)[0], 'block': 256} if grouped_ok(g) else None


def tf32_admitted(width):
    """An OC width the tf32_mma printer admits in one launch: one channel block of all channels (OC <= 64, or
    OC <= 128 a multiple of 32), or (#820, tg_multib) more than 128 channels, a multiple of 64, as an OC-block
    grid dimension of blocks of 128 (OC a multiple of 128) or 64 channels: one launch over every block, written
    straight to NCHW (no workspace or permute)."""
    return width <= 64 or (width <= TF32_OC and width % 32 == 0) or (width > TF32_OC and width % 64 == 0)


def tf32_base_chunks(g):
    """The per-launch chunk widths of one channel block: all channels when one block holds them, else 64 and 128
    (with a remainder chunk when the width does not divide OC: tf32_widths). tf32_plan's default is among these."""
    if tf32_admitted(g.oc) and g.oc <= TF32_OC:
        return [g.oc]
    return [c for c in TF32_CHUNKS if c < g.oc]


def tf32_chunks(g):
    """tf32_base_chunks, then the OC-block launches as moves (issue #1361): all channels in one launch when OC > 128
    is a multiple of 64, else the widest multiple of 64 in one launch and the remainder as a further chunk (208 =
    192 + 16). Each output keeps its chain (the same words, one TF32 product per term, from +0): the blocked
    outputs are bitwise equal to the per-chunk ones on every measured shape. Measured on A100 (2026-11-28,
    prerounded): VGG16 512 -> 512 at 28 x 28 0.84 -> 0.60 ms, 256 -> 512 at 28 x 28 0.48 (conv_gemm) -> 0.29 ms,
    256 -> 256 at 56 x 56 0.61 -> 0.54 ms; 512 -> 512 at 14 x 14 0.30 against conv_gemm's 0.27 (kept); GoogLeNet
    96 -> 208 at 224 x 224 3.32 -> 3.16 ms as 192 + 16."""
    base = tf32_base_chunks(g)
    if g.oc <= TF32_OC or not TF32_OC_BLOCKS:
        return base
    widest = g.oc // 64 * 64
    return base + ([widest] if widest > TF32_OC and tf32_admitted(widest) else [])


def tf32_widths(g, chunk):
    """The chunk widths of a plan: OC // chunk launches of `chunk` channels, then the remainder r in admitted pieces
    (r itself, or 64 and r - 64)."""
    widths, r = [chunk] * (g.oc // chunk), g.oc % chunk
    if r:
        widths += [r] if tf32_admitted(r) else [64, r - 64]
    return widths


def tf32_copy_kernel(g, info, width, tail, block):
    """out[i] = tail(ws[i] (+ bias[i / P])) over one (batch, chunk) region of width channels: launched once per
    batch and chunk, with the workspace, output and bias offsets in the buffer arguments (a non-uniform chunking,
    whose channel-to-chunk map a flat permute could not address without loading every chunk)."""
    body = Body()
    P = g.out_plane
    n = width * P
    lines = [f'%v = memref.load %w[%i] : memref<{n}xf32>']
    value = '%v'
    if g.bias:
        lines += [f'%channel = arith.divui %i, {body.index(P)} : index',
                  f'%bv = memref.load %bias[%channel] : memref<{width}xf32>', '%biased = arith.addf %v, %bv : f32']
        value = '%biased'
    more, value = tail_lines(body, value, tail)
    lines += more + [f'memref.store {value}, %out[%i] : memref<{n}xf32>']
    root = body.root()
    bias_parameter = f', %bias: memref<{width}xf32>' if g.bias else ''
    source = (HEADER + f'    gpu.func @conv_tf32_copy(%w: memref<{n}xf32>, %out: memref<{n}xf32>{bias_parameter}, %count: index) kernel {{\n'
              + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    sizes = [(n, 'in'), (n, 'out')] + ([(width, 'in')] if g.bias else [])
    return dict(source=source.encode(), contract=flat_contract(sizes, n), witness=flat_witness(sizes),
                steps=[('loop.parallelize', [len(root)], [min(65535, math.ceil(n / block)), block], [])]), n


def tf32_permute_kernel(g, info, workspace, chunk, tail, out, block, dense_out=None):
    """Map (OC tile, batch, channel within tile, pixel) to NCHW and apply the optional epilogue.
    For strided output, select the unit-stride plane at (oh * stride_h, ow * stride_w)."""
    body = Body()
    n, P, oc, B = g.outputs, g.out_plane, g.oc, g.batch
    lines = [f'%p = arith.remui %i, {body.index(P)} : index', f'%r = arith.divui %i, {body.index(P)} : index',
             f'%channel = arith.remui %r, {body.index(oc)} : index', f'%b = arith.divui %r, {body.index(oc)} : index',
             f'%c = arith.divui %channel, {body.index(chunk)} : index',
             f'%o = arith.remui %channel, {body.index(chunk)} : index',
             f'%cb0 = arith.muli %c, {body.index(B)} : index', '%cb = arith.addi %cb0, %b : index',
             f'%row0 = arith.muli %cb, {body.index(chunk)} : index', '%row = arith.addi %row0, %o : index']
    read_plane, pos = P, '%p'
    if dense_out is not None:
        read_plane, pos = math.prod(dense_out), '%dense_pos'
        lines += [f'%oh = arith.divui %p, {body.index(g.out[1])} : index',
                  f'%ow = arith.remui %p, {body.index(g.out[1])} : index',
                  f'%dense_h = arith.muli %oh, {body.index(g.stride[0] * dense_out[1])} : index',
                  f'%dense_w = arith.muli %ow, {body.index(g.stride[1])} : index',
                  '%dense_pos = arith.addi %dense_h, %dense_w : index']
    read_size = B * oc * read_plane
    lines += [f'%src0 = arith.muli %row, {body.index(read_plane)} : index', f'%src = arith.addi %src0, {pos} : index',
              f'%v = memref.load %w[%src] : memref<{read_size}xf32>']
    value = '%v'
    if g.bias:
        lines += [f'%bv = memref.load %bias[%channel] : memref<{oc}xf32>', '%biased = arith.addf %v, %bv : f32']
        value = '%biased'
    more, value = tail_lines(body, value, tail)
    lines += more + [f'memref.store {value}, %out[%i] : memref<{n}xf32>']
    root = body.root()
    bias_parameter = f', %bias: memref<{oc}xf32>' if g.bias else ''
    source = (HEADER + f'    gpu.func @conv_tf32_permute(%w: memref<{read_size}xf32>, %out: memref<{n}xf32>{bias_parameter}, %count: index) kernel {{\n'
              + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    sizes = [(read_size, 'in'), (n, 'out')] + ([(oc, 'in')] if g.bias else [])
    arguments = ([('buffer', workspace, 0), ('buffer', *out)] + ([('buffer', *info['bias'])] if g.bias else [])
                 + [('integer', n)])
    return kernel('conv_tf32_permute', source.encode(), flat_contract(sizes, n), flat_witness(sizes),
                  [('loop.parallelize', [len(root)], [min(65535, math.ceil(n / block)), block], [])],
                  arguments, {'n': n, 'oc': oc, 'chunk': chunk, 'bias': g.bias, 'tail': list(tail)})


def tf32_direct_kernel(g, t, info, plan, out):
    return kernel('conv_tf32', standard.source(t, rounded=True), standard.contract(t), standard.witness(t),
                  [(plan['pass'], [], [plan['grid']], [])],
                  [('buffer', *info['a']), ('buffer', *info['b']), ('buffer', *out), ('integer', t.rows)],
                  {**g.notes(), 'pass': plan['pass'], 'grid': plan['grid']}, policy=TF32_POLICY)


def alexnet_direct_stem_kernels(info, out):
    """Build the measured AlexNet stem with explicit strides and a bias/ReLU epilogue."""
    g = Geometry.of(info)
    if g != Geometry(1024, 3, 96, (224, 224), (11, 11), (4, 4), (2, 2), (1, 1), 1, True):
        raise ValueError('Model 5 direct stem has unexpected convolution geometry')
    t = Conv(g.batch * g.oc, g.oc, g.ic, g.spatial, g.kernel, stride=g.stride, padding=g.padding,
             dilation=g.dilation)
    plan = {'pass': 'contraction.tf32_mma', 'grid': 864}
    return [tf32_direct_kernel(g, t, info, plan, out), epilogue_kernel(g, info, out, ['relu'], 256)], {}


def tf32_kernels(g, info, plan, tail, out):
    if plan['pass'] in (prerounded.PASS, PERIODIC_PASS):
        return prerounded_kernels(g, info, plan, tail, out)
    chunk = plan.get('chunk', g.oc)
    if chunk not in tf32_chunks(g):
        raise lower.Unsupported('conv_tf32', f'OC chunk {chunk} of {g.oc} channels is not admitted')
    if chunk == g.oc:
        kernels = [tf32_direct_kernel(g, template_conv(g), info, plan, out)]
        if g.bias or tail:
            kernels.append(epilogue_kernel(g, info, out, tail, plan['block']))
        return kernels, {}
    # one launch per OC chunk, each into its own contiguous [B][chunk][P] region of a workspace, then permute
    notes = {**g.notes(), 'pass': plan['pass'], 'grid': plan['grid']}
    workspace = f'ws:conv-tf32c:{g.outputs}'
    t = Conv(g.batch * chunk, chunk, g.ic, g.spatial, g.kernel, None, g.padding, None, False)
    region = g.batch * chunk * g.out_plane
    widths = tf32_widths(g, chunk)
    if len(set(widths)) > 1:
        return tf32_mixed_kernels(g, info, plan, tail, out, widths, notes, workspace)
    source, contract, witness = standard.source(t, rounded=True), standard.contract(t), standard.witness(t)
    kernels = [kernel('conv_tf32', source, contract, witness, [(plan['pass'], [], [plan['grid']], [])],
                      [('buffer', *info['a']), ('buffer', info['b'][0], info['b'][1] + c * chunk * g.terms),
                       ('buffer', workspace, c * region), ('integer', t.rows)],
                      {**notes, 'chunk': chunk, 'part': c}, policy=TF32_POLICY)
               for c in range(g.oc // chunk)]
    kernels.append(tf32_permute_kernel(g, info, workspace, chunk, tail, out, plan['block']))
    return kernels, {workspace: g.outputs}


def tf32_mixed_kernels(g, info, plan, tail, out, widths, notes, workspace):
    """Chunks of different widths: chunk j (channels lo_j..lo_j + C_j) into its [B][C_j][P] workspace region at
    B*P*lo_j, then one bias/tail copy per (batch, chunk) into the NCHW output."""
    kernels, lo, P = [], 0, g.out_plane
    copies = []
    for j, width in enumerate(widths):
        t = Conv(g.batch * width, width, g.ic, g.spatial, g.kernel, None, g.padding, None, False)
        kernels.append(kernel('conv_tf32', standard.source(t, rounded=True), standard.contract(t), standard.witness(t),
                              [(plan['pass'], [], [plan['grid']], [])],
                              [('buffer', *info['a']), ('buffer', info['b'][0], info['b'][1] + lo * g.terms),
                               ('buffer', workspace, g.batch * P * lo), ('integer', t.rows)],
                              {**notes, 'chunk': width, 'part': j}, policy=TF32_POLICY))
        built, n = tf32_copy_kernel(g, info, width, tail, plan['block'])
        for b in range(g.batch):
            copies.append(kernel('conv_tf32_copy', arguments=[
                ('buffer', workspace, g.batch * P * lo + b * n), ('buffer', out[0], out[1] + image_out(info, g, b) + lo * P)] +
                ([('buffer', info['bias'][0], info['bias'][1] + lo)] if g.bias else []) + [('integer', n)],
                notes={'n': n, 'width': width, 'bias': g.bias, 'tail': list(tail)}, **built))
        lo += width
    return kernels + copies, {workspace: g.outputs}


def flag_round_kernels(source, n, name):
    """The exact stages of design G2 (bench/kernelbench/l1/conv/conv_standard/prerounded.py) over the n words at
    `source` (storage, offset): the flag levels F_1..F_k, then U' = rna(U) with U'[n] = F_k[0], written every call
    (set, or cleared to +0.0). Returns the kernels, their workspaces and U' as (storage, offset)."""
    kernels, workspaces = [], {}
    previous, words = source, n
    for level, count in enumerate(prerounded.levels(n)):
        flags = f'ws:{name}-f{level}:{count}'
        workspaces[flags] = count
        text = prerounded.flag_source(words, count, rounded=level == 0)
        kernels.append(kernel('tf32_flag', text, prerounded.exact_contract([(0, words)], [(1, count)]),
                              prerounded.exact_witness([(words, True), (count, False)]),
                              [('loop.parallelize', [prerounded.loop_site(text)],
                                [max(1, min(-(-count // prerounded.BLOCK), 65535)), prerounded.BLOCK], [])],
                              [('buffer', *previous), ('buffer', flags, 0)],
                              {'words': words, 'count': count, 'level': level}))
        previous, words = (flags, 0), count
    rounded = f'ws:{name}:{n + 1}'
    workspaces[rounded] = n + 1
    text = prerounded.round_source(n)
    kernels.append(kernel('tf32_round', text, prerounded.exact_contract([(0, n), (1, 1)], [(2, n + 1)]),
                          prerounded.exact_witness([(n, True), (1, True), (n + 1, False)]),
                          [('loop.parallelize', [prerounded.loop_site(text)],
                            [max(1, min(-(-(n + 1) // prerounded.BLOCK), 65535)), prerounded.BLOCK], [])],
                          [('buffer', *source), ('buffer', previous[0], 0), ('buffer', rounded, 0)], {'words': n}))
    return kernels, workspaces, (rounded, 0)


def prerounded_kernels(g, info, plan, tail, out):
    """Design G2 (`contraction.tf32_window_prerounded`): the conv_tf32 group of the same chunking, each convolution
    reading workspaces the exact stages write this call: X' = rna(input) and its flag (N + 1 words, shared by the
    chunks) and, per OC chunk, W'_c = rna(weight slice) and its flag (K_c + 1 words: the flag sits right after the
    view the chunk's convolution reads, where its flagged premise places it). With both flags set the convolution
    runs round- and guard-free; otherwise every tile runs the guarded kernel on the same words."""
    base, rest = tf32_kernels(g, info, dict(plan, **{'pass': 'contraction.tf32_mma'}), tail, out)
    stage1, workspaces = [], dict(rest)
    x_kernels, x_workspaces, x_rounded = None, None, None
    kernels = []
    for k in base:
        if k.family != 'conv_tf32':
            kernels.append(k)
            continue
        width = k.notes.get('chunk', g.oc)
        t = Conv(g.batch * width, width, g.ic, g.spatial, g.kernel, None, g.padding, None, False)
        if standard.source(t, rounded=True) != k.source:
            raise lower.Unsupported('conv_tf32', f'prerounded: chunk geometry of width {width} not recovered')
        if x_rounded is None:
            x_kernels, x_workspaces, x_rounded = flag_round_kernels(k.arguments[0][1:], t.inputs, f'g2-x:{t.inputs}')
            stage1 += x_kernels
            workspaces.update(x_workspaces)
        w_kernels, w_workspaces, w_rounded = flag_round_kernels(k.arguments[1][1:], t.weights,
                                                                f'g2-w{k.notes.get("part", 0)}:{t.weights}')
        stage1 += w_kernels
        workspaces.update(w_workspaces)
        kernels.append(kernel('conv_tf32', prerounded.conv_source(t), prerounded.conv_contract(t),
                              prerounded.conv_witness(t), [(plan['pass'], [], [plan['grid']], [])],
                              [('buffer', *x_rounded), ('buffer', *w_rounded)] + list(k.arguments[2:]),
                              {**k.notes, 'pass': plan['pass']}, policy=TF32_POLICY))
    return stage1 + kernels, workspaces


def tf32_plan(g):
    cs = tf32_base_chunks(g)          # the default is unchanged by the OC-block moves (tf32_chunks)
    if not (g.unit and cs):
        return None
    dividing = [c for c in cs if g.oc % c == 0]          # uniform chunks first (one permute launch)
    return {'kind': 'conv_tf32', 'pass': 'contraction.tf32_mma', 'grid': 216, 'block': 256,
            'chunk': (dividing or cs)[-1]}


def tf32_blocked_plans(g):
    """Entry moves for OC > 128 (issue #1361): the OC-block launch (tf32_chunks' widest chunk) under the plain, the
    pre-rounded and (#1446) the narrow pass, so a group on another lowering (VGG's 28 x 28 conv_gemm) reaches it in one
    move. Under the L3 premise the narrow pass prints the guard-free kernel with no G2 stages (#18's 48 -> 192 at
    63 x 63: -15%); the compiler refuses it outside its class (one-row tiles, and before #1446 B the dynamic-arena
    geometries)."""
    default = tf32_plan(g)
    if default is None or g.oc <= TF32_OC or tf32_chunks(g)[-1] in tf32_base_chunks(g):
        return []
    blocked = dict(default, chunk=tf32_chunks(g)[-1], grid=432)
    return [blocked, dict(blocked, **{'pass': prerounded.PASS}), dict(blocked, **{'pass': NARROW_PASS})]



def nhwc_row_run_ok(g):
    # The row-run geometries (NHWC_ROW_RUN_GEOMETRIES) have finite premised words and one launch per 128 OC.
    return (TF32_DIRECT and lower.TF32_PREMISE and g.unit and g.batch > 0 and g.oc % 128 == 0 and
            (g.ic, g.oc, tuple(g.spatial), tuple(g.kernel), tuple(g.padding)) in NHWC_ROW_RUN_GEOMETRIES and
            max(g.inputs, g.outputs) < INDEX_LIMIT)


def nhwc_row_run_kernels(g, info, plan, tail, out):
    """Exact NHWC and KRSC packing, packed row-run TF32, then bias and tail in the NCHW permute."""
    if not nhwc_row_run_ok(g) or plan['grid'] not in NHWC_ROW_RUN_GRIDS:
        raise lower.Unsupported('conv_nhwc_row_run', 'packed row-run TF32 geometry or grid')
    full = template_conv(g)
    chunk = 128
    part = nhwc.flattened(Conv(g.batch * chunk, chunk, g.ic, g.spatial, g.kernel,
                              g.stride, g.padding, g.dilation, False))
    x, w, y = (f'ws:conv-nhwc:{g.inputs}', f'ws:conv-krsc:{g.weights}', f'ws:conv-row-run:{g.outputs}')
    block = nhwc.BLOCK
    # A 169-pixel plane has no admitted 32-word tiled transpose. Map the same exact source.
    transpose = kernel('conv_nhwc', nhwc.transpose_source(full), nhwc.transpose_contract(full),
                       nhwc.transpose_witness(full),
                       [('loop.map_output_folds', [7], [min(65535, math.ceil(g.inputs / block)), block], [])],
                       [('buffer', *info['a']), ('buffer', x, 0), ('integer', nhwc.transpose_rows(full))], {})
    pack = kernel('conv_krsc', nhwc.weight_source(full), nhwc.copy_contract(full.weights),
                  nhwc.copy_witness(full.weights),
                  [('loop.parallelize', [nhwc.weight_site(False)], [math.ceil(full.weights / block), block], [])],
                  [('buffer', *info['b']), ('buffer', w, 0)], {})
    source, contract, witness = standard.source(part), standard.premised_contract(part, power=54), standard.witness(part)
    conv = [kernel('conv_row_run', source, contract, witness,
                   [('contraction.tf32_row_packed', [], [plan['grid']], [])],
                   [('buffer', x, 0), ('buffer', w, c * chunk * g.terms),
                    ('buffer', y, c * g.batch * chunk * g.out_plane), ('integer', part.rows)],
                   {**g.notes(), 'chunk': chunk, 'part': c}, policy=TF32_POLICY)
            for c in range(g.oc // chunk)]
    return [transpose, pack, *conv, tf32_permute_kernel(g, info, y, chunk, tail, out, 512)], {
        x: g.inputs, w: g.weights, y: g.outputs}


def pointwise_ok(g):
    """conv_1x1_tf32: a 1x1 unit convolution whose per-image GEMM contraction.tf32_mma_gemm admits (>= 128 rows
    = OC and columns = P, K = IC <= 16384), with 32-bit per-image offsets."""
    return (g.unit and g.kernel == (1, 1) and not g.padded and g.oc >= SINGLE_MIN and g.out_plane >= SINGLE_MIN
            and g.ic <= SINGLE_K_LIMIT and g.inputs < INDEX_LIMIT and g.outputs < INDEX_LIMIT)


def pointwise_pad_ok(g):
    """conv_1x1_tf32 with 'pad': a 1x1 unit convolution of fewer than 128 output channels (#6's 480 -> 96 and
    480 -> 16 reductions), which contraction.tf32_mma_gemm refuses as a GEMM of OC rows. Its weight is copied into a
    zeroed [128, IC] workspace, one folded launch computes all 128 rows per image into a [B, 128, P] workspace, and a
    copy per image takes the OC active rows (with the bias and tail) into the output: each output is still one TF32
    product per input channel from +0, the same chain."""
    return (g.unit and g.kernel == (1, 1) and not g.padded and 16 <= g.oc < SINGLE_MIN and g.out_plane >= SINGLE_MIN
            and g.ic <= SINGLE_K_LIMIT and g.inputs < INDEX_LIMIT and g.batch * SINGLE_MIN * g.out_plane < INDEX_LIMIT)


def flat_fill_kernel(n, block, target, family='conv_pad_zero'):
    """out[i] = +0.0 for i < n."""
    body = Body()
    lines = ['%z = arith.constant 0.0 : f32', f'memref.store %z, %out[%i] : memref<{n}xf32>']
    root = body.root()
    source = (HEADER + f'    gpu.func @{family}(%out: memref<{n}xf32>, %count: index) kernel {{\n'
              + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    sizes = [(n, 'out')]
    return kernel(family, source.encode(), flat_contract(sizes, n), flat_witness(sizes),
                  [('loop.parallelize', [len(root)], [min(65535, math.ceil(n / block)), block], [])],
                  [('buffer', *target), ('integer', n)], {'n': n})


def flat_copy_kernel(n, block, source_view, target, family='conv_pad_copy'):
    """out[i] = in[i] for i < n."""
    body = Body()
    lines = [f'%v = memref.load %w[%i] : memref<{n}xf32>', f'memref.store %v, %out[%i] : memref<{n}xf32>']
    root = body.root()
    source = (HEADER + f'    gpu.func @{family}(%w: memref<{n}xf32>, %out: memref<{n}xf32>, %count: index) kernel {{\n'
              + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    sizes = [(n, 'in'), (n, 'out')]
    return kernel(family, source.encode(), flat_contract(sizes, n), flat_witness(sizes),
                  [('loop.parallelize', [len(root)], [min(65535, math.ceil(n / block)), block], [])],
                  [('buffer', *source_view), ('buffer', *target), ('integer', n)], {'n': n})


def pointwise_pad_kernels(g, info, plan, tail, out):
    if not pointwise_pad_ok(g):
        raise lower.Unsupported('conv_1x1_tf32', 'pad: not a 1x1 unit convolution of 16 to 127 channels')
    P, R = g.out_plane, SINGLE_MIN
    weights, rows = f'ws:conv1x1-padw:{R * g.ic}', f'ws:conv1x1-padc:{g.batch * R * P}'
    notes = {**g.notes(), 'grid': plan['grid'], 'fold': True, 'pad': True, 'tail': list(tail)}
    kernels = [flat_fill_kernel((R - g.oc) * g.ic, plan['block'], (weights, g.oc * g.ic)),
               flat_copy_kernel(g.oc * g.ic, plan['block'], info['b'], (weights, 0))]
    shape = Tf32SharedA(R, P, g.ic, g.batch)
    sizes = shape.sizes
    kernels.append(kernel('conv_1x1_tf32', shape.source(), shape.contract(),
                          lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True)], [shape.m, P, g.ic]),
                          [('contraction.tf32_mma_gemm', [], [plan['grid']], [])],
                          [('buffer', weights, 0), ('buffer', *info['a']), ('buffer', rows, 0),
                           ('integer', shape.m), ('integer', P), ('integer', g.ic)],
                          notes, policy=TF32_POLICY))
    built, n = tf32_copy_kernel(g, info, g.oc, tail, plan['block'])
    for b in range(g.batch):
        kernels.append(kernel('conv_tf32_copy', arguments=[
            ('buffer', rows, b * R * P), ('buffer', out[0], out[1] + image_out(info, g, b))] +
            ([('buffer', *info['bias'])] if g.bias else []) + [('integer', n)],
            notes={'n': n, 'width': g.oc, 'bias': g.bias, 'tail': list(tail)}, **built))
    return kernels, {weights: R * g.ic, rows: g.batch * R * P}


def pointwise_foldable(g, per_batch_rows=False):
    """The batch fold: OC a multiple of the printed BM (a tile never crosses an image) and P >= BN; with per-batch
    tile rows (compilers with gt_batch_shift; others refuse the build), any OC >= 128."""
    return batch_fits(g.oc, g.out_plane, per_batch_rows) and g.batch > 1


def pointwise_grids(g, fold=False):
    """Persistent grids: every 128 x 128 tile (of one image, or of the whole batch when folded), or the SINGLE_GRIDS
    below that."""
    tiles = (g.batch if fold else 1) * math.ceil(g.oc / SINGLE_BM) * math.ceil(g.out_plane / SINGLE_BM)
    return sorted({min(tiles, 65535)} | {t for t in SINGLE_GRIDS if t < tiles})


def pointwise_plan(g):
    # #21/#25 prototypes (224 x 224, 2352-2940 tiles per image): 432-864 best; small planes, one image: every tile;
    # folded (batched prototype: #19/#15/#26 best at every tile up to 432)
    fold = pointwise_foldable(g)
    return {'kind': 'conv_1x1_tf32', 'grid': [t for t in pointwise_grids(g, fold) if t <= 432][-1], 'block': 256,
            'fold': fold}


def pointwise_kernels(g, info, plan, tail, out):
    if plan.get('pad'):
        return pointwise_pad_kernels(g, info, plan, tail, out)
    if not pointwise_ok(g):
        raise lower.Unsupported('conv_1x1_tf32', 'not a 1x1 unit convolution the single-pass TF32 GEMM admits')
    P = g.out_plane
    notes = {**g.notes(), 'grid': plan['grid'], 'fold': bool(plan.get('fold')), 'tail': list(tail)}
    kernels = []
    if plan.get('fold'):
        if not pointwise_foldable(g, per_batch_rows=True):
            raise lower.Unsupported('conv_1x1_tf32', f'batch fold needs OC a multiple of 128 (OC {g.oc}, P {P})')
        shape = Tf32SharedA(g.oc, P, g.ic, g.batch)
        sizes = shape.sizes
        kernels.append(kernel('conv_1x1_tf32', shape.source(), shape.contract(),
                              lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True)], [shape.m, P, g.ic]),
                              [('contraction.tf32_mma_gemm', [], [plan['grid']], [])],
                              [('buffer', *info['b']), ('buffer', *info['a']), ('buffer', *out),
                               ('integer', shape.m), ('integer', P), ('integer', g.ic)],
                              notes, policy=TF32_POLICY))
        if g.bias or tail:
            kernels.append(epilogue_kernel(g, info, out, tail, plan['block']))
        return kernels, {}
    shape = Tf32Shape(g.oc, P, g.ic, 'conv1x1_tf32', b_transposed=False)
    sizes = shape.sizes
    source, contract = shape.source(), shape.contract()
    witness = lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True)], [g.oc, P, g.ic])
    for b in range(g.batch):
        kernels.append(kernel('conv_1x1_tf32', source, contract, witness,
                              [('contraction.tf32_mma_gemm', [], [plan['grid']], [])],
                              [('buffer', *info['b']), ('buffer', info['a'][0], info['a'][1] + b * g.ic * P),
                               ('buffer', out[0], out[1] + image_out(info, g, b)),
                               ('integer', g.oc), ('integer', P), ('integer', g.ic)],
                              notes, policy=TF32_POLICY))
    if g.bias or tail:
        kernels.append(epilogue_kernel(g, info, out, tail, plan['block']))
    return kernels, {}


def rne_1x1_ok(g):
    """conv_1x1_rne (#1426): a 1x1 unit convolution, unpadded, with 32-bit per-image offsets."""
    return g.unit and g.kernel == (1, 1) and not g.padded and g.inputs < INDEX_LIMIT and g.outputs < INDEX_LIMIT


def stream_1x1_ok(g, info):
    """The streaming 1x1 (#1517): a conv_1x1_rne geometry whose images' outputs are contiguous [B, OC, P] (no pitched
    cat slot) and whose plane fills whole 256-row P pairs."""
    return (rne_1x1_ok(g) and g.out_plane % 256 == 0
            and info.get('out_pitch', g.oc * g.out_plane) == g.oc * g.out_plane)


def rne_1x1_offered(g, info):
    """The conv_1x1_rne selector sets: the per-image register-A plans, then (KCERT_L3_STREAM_1X1=1) the stream."""
    import wgmma_rne
    offered = wgmma_rne.plans_for(g.oc, g.out_plane, g.ic, 'nn')
    return offered + (wgmma_rne.stream_plans() if offered and stream_1x1_ok(g, info) else [])


def rne_1x1_kernels(g, info, plan, tail, out):
    import wgmma_rne
    if not rne_1x1_ok(g) or not wgmma_rne.plans_for(g.oc, g.out_plane, g.ic, 'nn'):
        raise lower.Unsupported('conv_1x1_rne', 'not a 1x1 unit convolution on h100@v0')
    P = g.out_plane
    rne = {key: plan[key] for key in ('grid', 'k_unroll', 'raster', 'stream') if key in plan}
    scratches = {}
    if rne.get('stream'):
        # #1517: one launch over the images (W [OC, IC] shared, X [B, IC, P], C [B, OC, P]) after the W' pad
        if not stream_1x1_ok(g, info):
            raise lower.Unsupported('conv_1x1_rne', 'the streaming 1x1 needs a contiguous [B, OC, P] output')
        words = wgmma_rne.stream_words(g.oc, g.ic)
        scratch = f'ws:conv-1x1-rne-stream:{words}'
        scratches[scratch] = words
        kernels = [wgmma_rne.gemm_kernel(g.batch * g.oc, P, g.ic, 'nn', info['b'], (info['a'][0], info['a'][1]),
                                         (out[0], out[1] + image_out(info, g, 0)), rne, batch_rows=g.oc,
                                         family='conv_1x1_rne', notes={**g.notes(), 'tail': list(tail)},
                                         scratch=scratch)]
    else:
        kernels = [wgmma_rne.gemm_kernel(g.oc, P, g.ic, 'nn', info['b'], (info['a'][0], info['a'][1] + b * g.ic * P),
                                         (out[0], out[1] + image_out(info, g, b)), rne, family='conv_1x1_rne',
                                         notes={**g.notes(), 'tail': list(tail)})
                   for b in range(g.batch)]
    if g.bias or tail:
        kernels.append(epilogue_kernel(g, info, out, tail, plan['block']))
    return kernels, scratches


WGMMA_VARIANTS = ('conv-premised', 'conv-pingpong')
WGMMA_GRIDS = (264, 132)            # two blocks per GH200 SM (132 SMs), and one (IC = 16 in the H100 study)
# The conv stage's emission guard (#1489), as experiment_wgmma_conv.py asserts it at L2: the direct kernel's wgmma
# chain, its TMA boxes and its dynamic shared-memory request. Without them the core printed the generic
# kcert.wgmma_split schedule (the request is admitted, with the direct kernel's 320-thread block, at every geometry),
# which ran 100-240x slower in the #1426 sweep; the group is refused instead.
WGMMA_CONV_EMISSION = (b'nvvm.wgmma.mma_async', b'nvvm.cp.async.bulk.tensor', b'kcert.dynamic_smem_bytes')


def wgmma_conv_ok(g, target_profile=None):
    """The guard-free, 32-channel im2col plan, with an exact OC partition and a bounded dense output view."""
    import wgmma_rne
    if g.oc <= 128 and g.unit:
        return (wgmma_rne.enabled(target_profile) and lower.TF32_PREMISE and g.kernel != (1, 1)
                and max(g.inputs, g.outputs) < INDEX_LIMIT)
    dense = tuple(s + 2 * p - d * (k - 1) for s, p, d, k in zip(g.spatial, g.padding, g.dilation, g.kernel))
    return (wgmma_rne.enabled(target_profile) and lower.TF32_PREMISE and g.groups == 1 and g.batch > 0
            and g.ic > 0 and g.ic % 32 == 0 and g.oc > 0 and g.oc % 64 == 0 and g.terms <= 4608
            and g.dilation[1] == 1 and min(g.stride) > 0 and min(dense) > 0
            and all(0 <= p < s for p, s in zip(g.padding, g.spatial))
            and max(*g.padding, g.kernel[1] - 1, (g.kernel[0] - 1) * g.dilation[0]) <= 15
            and max(g.inputs, g.weights, g.batch * g.oc * math.prod(dense)) < INDEX_LIMIT)


def wgmma_conv_variants(g):
    # Rectangular loads group SW adjacent NHWC pixels in the map's first
    # dimension. This requires complete columns in each physical input row.
    if tuple(g.stride) != (1, 1) and g.spatial[1] % g.stride[1] == 0:
        return ('conv', *WGMMA_VARIANTS)
    if tuple(g.stride) == (1, 1) and g.oc >= 256 and g.oc % 256 == 0:
        return (*WGMMA_VARIANTS, 'conv')
    return WGMMA_VARIANTS


def wgmma_tile_fixture(part, bias, tail):
    flat = nhwc.flattened(part)
    if not bias and not tail:
        return standard.fixture(flat)
    body = Body()
    views, lines, value = [], [], '%sum'
    if bias:
        views = [('conv_bias', part.oc)]
        lines = [f'%bv = memref.load %conv_bias[%channel] : memref<{part.oc}xf32>',
                 '%biased = arith.addf %sum, %bv : f32']
        value = '%biased'
    activation, value = tail_lines(body, value, tail, prefix='ep')
    source = nhwc.fused_source_text(part, views, indent(body.constants, 6), indent(lines + activation, 10), value[1:])
    # A bias view in the epilogue occupies the same ABI position as a bias of the source template.
    signature = Conv(flat.rows, flat.oc, flat.ic, flat.spatial, flat.kernel, flat.stride,
                     flat.padding, flat.dilation, bias)
    return source, standard.contract(signature), standard.witness(signature)


def wgmma_conv_kernels(g, info, plan, tail, out):
    from bench.kernelbench.l1.conv.conv_standard import wgmma_conv
    if not wgmma_conv_ok(g, info.get('target_profile')) or plan['variant'] not in wgmma_conv_variants(g):
        raise lower.Unsupported('conv_wgmma', 'outside the planar im2col tile geometry')
    if info.get('out_pitch', g.oc * g.out_plane) != g.oc * g.out_plane:
        raise lower.Unsupported('conv_wgmma', 'requires a contiguous NCHW output')
    chunk = g.oc if g.oc <= 128 else 128 if g.oc % 128 == 0 else 64
    chunk = plan.get('oc_tile', chunk)
    if (chunk not in (32, 64, 128, 256) or g.oc % chunk or (chunk == 32 and g.oc != 32)
            or (chunk == 256 and (plan['variant'] != 'conv' or g.ic % 32))):
        raise lower.Unsupported('conv_wgmma', 'unsupported channel tile for this plan')
    full = Conv(g.batch * g.oc, g.oc, g.ic, g.spatial, g.kernel, padding=g.padding, dilation=g.dilation)
    native_stride = plan['variant'] == 'conv'
    part = Conv(g.batch * chunk, chunk, g.ic, g.spatial, g.kernel, stride=g.stride if native_stride else None,
                padding=g.padding, dilation=g.dilation)
    x, w = f'ws:conv-wgmma-nhwc:{g.inputs}', f'ws:conv-wgmma-krsc:{g.weights}'
    tile = wgmma_conv.transpose_tile(full)
    source = nhwc.transpose_source(full, rounded=True)
    if full.plane % tile == 0 and tile * g.ic % 1024 == 0 and 4 * g.ic * (tile + 1) <= wgmma_conv.TRANSPOSE_STATIC_BYTES:
        transpose_steps = [(nhwc.TRANSPOSE_PASS, [], [tile, wgmma_conv.transpose_grid(full, tile)], [])]
    else:
        # Odd spatial planes and large channel counts can exceed the tiled transpose's static arena.
        site = source.split(b'scf.for %r =', 1)[0].count(b' = arith.constant ')
        transpose_steps = [('loop.map_output_folds', [site], [wgmma_conv.parallel_grid(g.inputs), 256], [])]
    transpose = kernel('conv_wgmma_nhwc', source, nhwc.transpose_contract(full), nhwc.transpose_witness(full),
                       transpose_steps, [('buffer', *info['a']), ('buffer', x, 0), ('integer', nhwc.transpose_rows(full))], {})
    pack = kernel('conv_wgmma_krsc', wgmma_conv.krsc_source(full), nhwc.copy_contract(full.weights),
                  nhwc.copy_witness(full.weights),
                  [('loop.parallelize', [wgmma_conv.krsc_site()], [wgmma_conv.parallel_grid(full.weights),
                                                                   wgmma_conv.BLOCK], [])],
                  [('buffer', *info['b']), ('buffer', w, 0)], {})
    strided = g.stride != (1, 1)
    tiled = chunk != g.oc
    stage_epilogue = tiled or strided or chunk == 256 or plan.get('fuse_store', False)
    fused_bias, fused_tail = g.bias and stage_epilogue, tail if stage_epilogue else []
    text, contract, witness = wgmma_tile_fixture(part, fused_bias, fused_tail)
    sample_dense = strided and not native_stride
    workspace = sample_dense or (tiled and g.batch > 1)
    tile_words = g.oc * g.batch * part.out_plane
    dest = (f'ws:conv-wgmma-tiles:{tile_words}', 0) if workspace else out
    scratches = {x: g.inputs, w: g.weights}
    if workspace:
        scratches[dest[0]] = tile_words
    kernels = [transpose, pack]
    for oc0 in range(0, g.oc, chunk):
        offset = oc0 * g.batch * part.out_plane
        args = [('buffer', x, 0), ('buffer', w, oc0 * g.terms)]
        if fused_bias:
            args += [('buffer', info['bias'][0], info['bias'][1] + oc0)]
        args += [('buffer', dest[0], dest[1] + offset), ('integer', part.rows)]
        kernels.append(kernel('conv_wgmma', text, contract, witness,
                              [(wgmma_conv.PASS, [], [plan['grid']], [plan['variant']])], args,
                              {**g.notes(), 'variant': plan['variant'], 'grid': plan['grid'], 'tile_oc': chunk,
                               'tail': list(tail), 'fused_store': bool(fused_bias or fused_tail)},
                              policy=TF32_POLICY, premise_in_contract=False, emission_requires=WGMMA_CONV_EMISSION))
    if workspace:
        kernels.append(tf32_permute_kernel(replace(g, bias=False), info, dest[0], chunk, [], out, plan['block'],
                                           dense_out=full.out if sample_dense else None))
    elif not stage_epilogue and (g.bias or tail):
        kernels.append(epilogue_kernel(g, info, out, tail, plan['block']))
    return kernels, scratches


def gemv_ok(g):
    """conv_gemv_warp: a 1x1 convolution of one group over a 1x1 input (so a 1x1 output), at most
    gemv_warp.ROWS_MAX images, and IC a multiple of 32: rows b, columns oc, K = ic (x = [B, IC], W = [OC, IC])."""
    return (g.groups == 1 and g.kernel == (1, 1) and g.spatial == (1, 1) and g.out == (1, 1) and not g.padded
            and gemv_warp.admissible(g.batch, g.ic))


def gemv_kernels(g, info, plan, tail, out):
    if not gemv_ok(g):
        raise lower.Unsupported('conv_gemv_warp', 'not a 1x1 convolution at 1x1 spatial size the warp GEMV admits')
    if info.get('out_pitch', g.oc) != g.oc:
        raise lower.Unsupported('conv_gemv_warp', 'pitched output')
    if not gemv_warp.admissible(g.batch, g.ic, plan['lanes']):
        raise lower.Unsupported('conv_gemv_warp', f'IC = {g.ic} is not a multiple of {32 * plan["lanes"]}')
    k = gemv_warp.kernel('conv_gemv_warp', g.batch, g.oc, g.ic, g.ic, info['a'], info['b'],
                         info['bias'] if g.bias else None, out, plan, tail, g.notes())
    return [k], {}


def ordered_gemv_kernels(g, info, plan, tail, out):
    if (g.groups != 1 or g.kernel != (1, 1) or g.spatial != (1, 1) or g.out != (1, 1)
            or g.padded or g.bias or tail or info.get('out_pitch', g.oc) != g.oc):
        raise lower.Unsupported('conv_gemv_ordered_lanes', 'requires a contiguous bias-free 1x1 projection')
    shape = LayoutShape(g.batch, g.oc, g.ic, 'conv_gemv_ordered', b_transposed=True)
    source = shape.source()
    row = lower.root_loop_site(source)
    # The TN row body has two base indices before the column loop, whose first operation is the fold.
    steps = [
        ('loop.unroll_hint', [row, 2, 0], [plan['unroll']], []),
        ('loop.map_output_folds_lanes', [row], plan['mapping'], []),
    ]
    arguments = [('buffer', *info['a']), ('buffer', *info['b']), ('buffer', *out),
                 ('integer', g.batch), ('integer', g.oc), ('integer', g.ic)]
    k = kernel('conv_gemv_ordered_lanes', source, shape.contract(), shape.caller(g.batch),
               steps, arguments, g.notes())
    return [k], {}


def folds_kernels(g, info, plan, tail, out):
    source, site = folds_source(g, tail)
    sizes = [(g.inputs, 'in'), (g.weights, 'in')] + ([(g.oc, 'in')] if g.bias else []) + [(g.outputs, 'out')]
    rows = g.batch * g.oc
    arguments = [('buffer', *info['a']), ('buffer', *info['b'])] + ([('buffer', *info['bias'])] if g.bias else []) + \
        [('buffer', *out), ('integer', rows)]
    return [kernel('conv_folds', source, flat_contract(sizes, rows), flat_witness(sizes), folds_steps(plan, site),
                   arguments, {**g.notes(), 'tail': list(tail)})], {}


# The tap fold of folds_source: op 8 of the row body (after the eight row lines) is the position loop, op 2 of
# its body (after %oh, %ow) the ordered fold.
FOLD_PATH = (8, 2)


def folds_steps(plan, site):
    """The conv_folds schedule. Without 'map' (every plan before #1365): loop.map_output_folds [grid, block].
    With 'map': 'tiled' (opt-in, depthwise moves only): the Level 1 depthwise schedule of
    bench/kernelbench/l1/conv/depthwise_conv2d (#269): [index.narrow_readonly i32 when 'narrow'] ->
    [loop.unroll_hint 'unroll' when set] at the tap fold -> loop.map_output_folds_tiled [groups, block, tiles]
    static_launch at the row loop. Registered passes only; the words are the default plan's (bitwise)."""
    if plan.get('map') != 'tiled':
        return [('loop.map_output_folds', [site], [plan['grid'], plan['block']], [])]
    fold = [site, *FOLD_PATH]
    steps = [('index.narrow_readonly', fold, [32], [])] if plan.get('narrow') else []
    if plan.get('unroll'):
        steps.append(('loop.unroll_hint', fold, [plan['unroll']], []))
    return steps + [('loop.map_output_folds_tiled', [site], [plan['groups'], plan['block'], plan['tiles']],
                     ['static_launch'])]


def chunks(g):
    """Batch counts per im2col chunk that divide the batch and keep the workspace within CHUNK_WORDS."""
    per = g.out_plane * g.terms
    return [c for c in range(1, g.batch + 1) if g.batch % c == 0 and c * per <= CHUNK_WORDS
            and c * max(per, g.out_plane * g.oc) < INDEX_LIMIT]


def gemm_kernels(g, info, plan, tail, out):
    if g.groups != 1:
        raise lower.Unsupported('conv_gemm', 'grouped convolution')
    chunk, slices, body = plan['chunk'], plan['slices'], plan['body']
    k, P = g.terms, g.out_plane
    rows = plan_rows(g, plan)
    split = splitk.LinearSplit(rows, g.oc, k, slices, body=body, tail=())
    col_source, col_site, n_in, n_col = im2col_source(g, chunk, rows)
    red_source, red_site, n_w, n_out = reduce_source(g, chunk, slices, tail, rows)
    col_ws, part_ws = f'ws:conv-col:{n_col}', f'ws:conv-part:{n_w}'
    w = split.words
    policy = TF32_POLICY if body in ('split', 'single') else 'exact'
    step = (('contraction.split_tf32_mma', [], list(plan['partials']), []) if body == 'split' else
            ('contraction.tf32_mma_gemm', [], list(plan['partials']), []) if body == 'single' else
            ('contraction.ordered_fp32_tiles', [], list(plan['partials']), []))
    if body == 'single':
        if not single_ok(g, rows, slices):
            raise lower.Unsupported('conv_gemm', 'single-pass TF32 shape')
        shape = (Tf32Shape(rows, g.oc, k, 'split_partials', b_transposed=True) if slices == 1 else
                 Tf32SplitK(rows, g.oc, k, slices))
        part_source, part_contract = shape.source(), shape.contract()
    else:
        part_source, part_contract = split.partials_source(), split.partials_contract()
    col_sizes = [(n_in, 'in'), (n_col, 'out')]
    red_sizes = [(n_w, 'in'), (n_out, 'out')] + ([(g.oc, 'in')] if g.bias else [])
    block = plan['block']
    if slices == 1:
        red_steps = [('loop.parallelize', [red_site], [min(65535, math.ceil(n_out / block)), block], [])]
        red_count = n_out
    else:
        red_steps = [('loop.map_output_folds', [red_site], [math.ceil(chunk * g.oc * P / block), block], [])]
        red_count = chunk * g.oc
    col_kernel = dict(source=col_source, contract=flat_contract(col_sizes, n_col), witness=flat_witness(col_sizes),
                      steps=[('loop.parallelize', [col_site], [min(65535, math.ceil(n_col / block)), block], [])])
    part_kernel = dict(source=part_source, contract=part_contract, policy=policy,
                       witness=lower.witness([(4 * w['a'], False), (4 * w['b'], False), (4 * w['w'], True)], [0, split.n, 0]),
                       steps=[step])
    red_kernel = dict(source=red_source, contract=flat_contract(red_sizes, red_count), witness=flat_witness(red_sizes),
                      steps=red_steps)
    notes = {**g.notes(), 'chunk': chunk, 'slices': slices, 'body': body, 'tail': list(tail)}
    kernels = []
    xs, os_ = info['a'], out
    for c in range(g.batch // chunk):
        x = (xs[0], xs[1] + c * n_in)
        o = (os_[0], os_[1] + c * n_out)
        kernels.append(kernel('conv_im2col', arguments=[('buffer', *x), ('buffer', col_ws, 0), ('integer', n_col)],
                              notes=notes, **col_kernel))
        kernels.append(kernel('conv_partials', arguments=[('buffer', col_ws, 0), ('buffer', *info['b']),
                                                          ('buffer', part_ws, 0), ('integer', split.rows),
                                                          ('integer', split.n), ('integer', split.ks)],
                              notes=notes, **part_kernel))
        kernels.append(kernel('conv_reduce', arguments=[('buffer', part_ws, 0), ('buffer', *o)] +
                              ([('buffer', *info['bias'])] if g.bias else []) + [('integer', red_count)],
                              notes=notes, **red_kernel))
    return kernels, {col_ws: n_col, part_ws: n_w}


# ---------------------------------------------------------------- Winograd F(2x2, 3x3)

def winograd_spatial(g):
    """The input extent the Winograd stage reads: H rounded up to even, W rounded up to a multiple of 4."""
    h, w = g.spatial
    return (h + h % 2, -(-w // 4) * 4)


def winograd_geometry(g):
    """The #466 geometry of one 32-channel slice: a stride-1 transposed convolution whose equivalent direct
    convolution has low padding P = 2 - (2 - p) = p, over the (padded) input extent."""
    from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
    return ConvTranspose(g.batch * WINOGRAD_OC, WINOGRAD_OC, g.ic, winograd_spatial(g), (3, 3), None,
                         tuple(2 - p for p in g.padding))


def winograd_ok(g):
    if not (g.unit and g.kernel == (3, 3) and g.ic % WINOGRAD_KC == 0
            and all(p <= 2 for p in g.padding)):
        return False
    hp, wp = winograd_spatial(g)
    out = (hp + 2 * g.padding[0] - 2) * (wp + 2 * g.padding[1] - 2)
    # the printed kernel computes offsets in I32 (WinogradConvPrinter.wq_bound_siteb)
    return g.batch * g.ic * hp * wp < INDEX_LIMIT and g.batch * winograd_oc(g) * out < INDEX_LIMIT


def winograd_oc(g):
    """OC rounded up to whole 32-channel slices: the slices past OC compute with zero weights and are not gathered."""
    return -(-g.oc // WINOGRAD_OC) * WINOGRAD_OC


def winograd_weight_source(g):
    """w'[((s*IC + ic)*32 + o)*9 + t] = w[((32s + o)*IC + ic)*9 + 8 - t]: the transposed, flipped slice layout;
    +0 for a padded channel 32s + o >= OC (whose address is taken mod OC, so every load is in bounds)."""
    body = Body()
    n, n_out = g.weights, winograd_oc(g) * g.ic * 9
    padded = n_out != n
    c32 = body.index(WINOGRAD_OC)
    lines = [f'%t = arith.remui %i, {body.index(9)} : index', f'%r1 = arith.divui %i, {body.index(9)} : index',
             f'%o = arith.remui %r1, {c32} : index', f'%r2 = arith.divui %r1, {c32} : index',
             f'%icl = arith.remui %r2, {body.index(g.ic)} : index', f'%s = arith.divui %r2, {body.index(g.ic)} : index',
             f'%oc0 = arith.muli %s, {c32} : index', '%oc = arith.addi %oc0, %o : index']
    if padded:
        lines += [f'%real = arith.cmpi ult, %oc, {body.index(g.oc)} : index',
                  f'%ocw = arith.remui %oc, {body.index(g.oc)} : index']
    lines += [f'%a0 = arith.muli {"%ocw" if padded else "%oc"}, {body.index(g.ic)} : index', '%a1 = arith.addi %a0, %icl : index',
             f'%a2 = arith.muli %a1, {body.index(9)} : index',
             # 8 - t as 8 (t + 1) mod 9 (t < 9): no subtraction in an address
             '%t1 = arith.addi %t, %one : index', f'%t8 = arith.muli %t1, {body.index(8)} : index',
             f'%ft = arith.remui %t8, {body.index(9)} : index',
             '%src = arith.addi %a2, %ft : index',
             f'%v = memref.load %input[%src] : memref<{n}xf32>']
    if padded:
        lines.append(f'%vp = arith.select %real, %v, {body.f32(0)} : f32')
    lines.append(f'memref.store {"%vp" if padded else "%v"}, %output[%i] : memref<{n_out}xf32>')
    root = body.root()
    text = (HEADER + f'    gpu.func @conv_winograd_weight(%input: memref<{n}xf32>, %output: memref<{n_out}xf32>, %count: index) kernel {{\n'
            + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    return text.encode(), len(root), n_out


def winograd_pad_source(g):
    """xp[(bc*H' + h)*W' + w] = x[(bc*H + h)*W + w] for h < H and w < W, else +0 (high side only)."""
    body = Body()
    (h, w), (hp, wp) = g.spatial, winograd_spatial(g)
    n_in, n_pad = g.inputs, g.batch * g.ic * hp * wp
    lines = [f'%w = arith.remui %i, {body.index(wp)} : index', f'%r = arith.divui %i, {body.index(wp)} : index',
             f'%h = arith.remui %r, {body.index(hp)} : index', f'%bc = arith.divui %r, {body.index(hp)} : index']
    flags, coords = [], {}
    for a, extent, padded in (('h', h, hp), ('w', w, wp)):
        if padded > extent:
            lines += [f'%in_{a} = arith.cmpi ult, %{a}, {body.index(extent)} : index',
                      f'%c_{a} = arith.remui %{a}, {body.index(extent)} : index']
            flags.append(f'%in_{a}')
            coords[a] = f'%c_{a}'
        else:
            coords[a] = f'%{a}'
    if len(flags) == 2:
        lines.append('%inside = arith.andi %in_h, %in_w : i1')
    flag = '%inside' if len(flags) == 2 else flags[0]
    lines += [f'%chan = arith.muli %bc, {body.index(h * w)} : index',
              f'%rowo = arith.muli {coords["h"]}, {body.index(w)} : index',
              '%a1 = arith.addi %chan, %rowo : index', f'%address = arith.addi %a1, {coords["w"]} : index',
              f'%xl = memref.load %input[%address] : memref<{n_in}xf32>',
              f'%x = arith.select {flag}, %xl, {body.f32(0)} : f32',
              f'memref.store %x, %output[%i] : memref<{n_pad}xf32>']
    root = body.root()
    text = (HEADER + f'    gpu.func @conv_winograd_pad(%input: memref<{n_in}xf32>, %output: memref<{n_pad}xf32>, %count: index) kernel {{\n'
            + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    return text.encode(), len(root), n_pad


def winograd_gather_source(g, tail):
    """out[((b*OC + oc)*OH + oh)*OW + ow] = tail(y[((oc/32)*B*32 + b*32 + oc mod 32)*P' + oh*OW' + ow] (+ bias[oc]))."""
    body = Body()
    wg = winograd_geometry(g)
    (oh_, ow_), (ohp, owp) = g.out, wg.out
    n_y, n_out = g.batch * winograd_oc(g) * ohp * owp, g.outputs
    lines = [f'%ow = arith.remui %i, {body.index(ow_)} : index', f'%r1 = arith.divui %i, {body.index(ow_)} : index',
             f'%oh = arith.remui %r1, {body.index(oh_)} : index', f'%r2 = arith.divui %r1, {body.index(oh_)} : index',
             f'%channel = arith.remui %r2, {body.index(g.oc)} : index', f'%b = arith.divui %r2, {body.index(g.oc)} : index',
             f'%s = arith.divui %channel, {body.index(WINOGRAD_OC)} : index',
             f'%o = arith.remui %channel, {body.index(WINOGRAD_OC)} : index',
             f'%q0 = arith.muli %s, {body.index(g.batch * WINOGRAD_OC)} : index',
             f'%q1 = arith.muli %b, {body.index(WINOGRAD_OC)} : index', '%q2 = arith.addi %q0, %q1 : index',
             '%row = arith.addi %q2, %o : index', f'%p0 = arith.muli %row, {body.index(ohp * owp)} : index',
             f'%p1 = arith.muli %oh, {body.index(owp)} : index', '%p2 = arith.addi %p0, %p1 : index',
             '%src = arith.addi %p2, %ow : index', f'%v = memref.load %y[%src] : memref<{n_y}xf32>']
    value = '%v'
    if g.bias:
        lines += [f'%bv = memref.load %bias[%channel] : memref<{g.oc}xf32>', '%biased = arith.addf %v, %bv : f32']
        value = '%biased'
    more, value = tail_lines(body, value, tail)
    lines += more + [f'memref.store {value}, %out[%i] : memref<{n_out}xf32>']
    root = body.root()
    bias_parameter = f', %bias: memref<{g.oc}xf32>' if g.bias else ''
    text = (HEADER + f'    gpu.func @conv_winograd_gather(%y: memref<{n_y}xf32>, %out: memref<{n_out}xf32>{bias_parameter}, %count: index) kernel {{\n'
            + indent(root, 6) + '      scf.for %i = %zero to %count step %one {\n' + indent(lines, 8) + '      }\n' + FOOTER)
    return text.encode(), len(root), n_y


def winograd_kernels(g, info, plan, tail, out):
    from bench.kernelbench.l1.conv.conv_transpose_common import winograd
    if not winograd_ok(g):
        raise lower.Unsupported('conv_winograd', 'not a 3x3 stride-1 one-group convolution with '
                                'IC % 8 = 0 and padding <= 2')
    block, kernels, workspaces = plan['block'], [], {}
    notes = {**g.notes(), 'launch': list(plan['launch']), 'tail': list(tail)}
    # transposed, flipped weight slices
    w_source, w_site, n_wp = winograd_weight_source(g)
    w_ws = f'ws:conv-wgw:{n_wp}'
    workspaces[w_ws] = n_wp
    sizes = [(g.weights, 'in'), (n_wp, 'out')]
    kernels.append(kernel('conv_winograd_weight', w_source, flat_contract(sizes, n_wp), flat_witness(sizes),
                          [('loop.parallelize', [w_site], [min(65535, math.ceil(n_wp / block)), block], [])],
                          [('buffer', *info['b']), ('buffer', w_ws, 0), ('integer', n_wp)], notes))
    x = info['a']
    if winograd_spatial(g) != tuple(g.spatial):
        p_source, p_site, n_pad = winograd_pad_source(g)
        p_ws = f'ws:conv-wgx:{n_pad}'
        workspaces[p_ws] = n_pad
        sizes = [(g.inputs, 'in'), (n_pad, 'out')]
        kernels.append(kernel('conv_winograd_pad', p_source, flat_contract(sizes, n_pad), flat_witness(sizes),
                              [('loop.parallelize', [p_site], [min(65535, math.ceil(n_pad / block)), block], [])],
                              [('buffer', *x), ('buffer', p_ws, 0), ('integer', n_pad)], notes))
        x = (p_ws, 0)
    wg = winograd_geometry(g)
    source, contract, witness = winograd.fixture(wg)
    g_source, g_site, n_y = winograd_gather_source(g, tail)
    y_ws = f'ws:conv-wgy:{n_y}'
    workspaces[y_ws] = n_y
    step = (winograd.PASS, [], list(plan['launch']), [])
    for s in range(winograd_oc(g) // WINOGRAD_OC):
        kernels.append(kernel('conv_winograd', source, contract, witness, [step],
                              [('buffer', *x), ('buffer', w_ws, s * wg.weights), ('buffer', y_ws, s * wg.outputs),
                               ('integer', wg.rows)], notes))
    sizes = [(n_y, 'in'), (g.outputs, 'out')] + ([(g.oc, 'in')] if g.bias else [])
    kernels.append(kernel('conv_winograd_gather', g_source, flat_contract(sizes, g.outputs), flat_witness(sizes),
                          [('loop.parallelize', [g_site], [min(65535, math.ceil(g.outputs / block)), block], [])],
                          [('buffer', y_ws, 0), ('buffer', *out)] + ([('buffer', *info['bias'])] if g.bias else []) +
                          [('integer', g.outputs)], notes))
    return kernels, workspaces


def winograd_plans(g):
    """One entry plan per printed tile-row count: TR 2 and TR 4 differ by up to 2x either way (AlexNet's 13x13
    planes want 4), so the beam does not have to cross a worse configuration to reach the other."""
    return [{'kind': 'conv_winograd', 'launch': [tr, 1, 216], 'block': 256} for tr in WINOGRAD_TR] if winograd_ok(g) else []


# ---------------------------------------------------------------- FFT convolution (conv_fft.py)

FFT_SIZES = (16, 32, 64)        # transform planes N x N
FFT_MIN_KERNEL = 5              # offered for kernels of at least 5 x 5
FFT_WEIGHT_LAUNCHES = ((16384, 128), (65535, 128), (16384, 256), (65535, 64))


def fft_of(g):
    """The conv_fft.Fft of a geometry: the smallest N whose planes hold the padded input, or None."""
    import conv_fft
    if not (g.unit and min(g.kernel) >= FFT_MIN_KERNEL):
        return None
    hp, wp = g.padded_spatial
    n = next((n for n in FFT_SIZES if hp <= n and wp <= n), None)
    if n is None:
        return None
    fft = conv_fft.Fft.of(g, n)
    _, spaces = conv_fft.regions(fft)
    if max(spaces.values()) >= INDEX_LIMIT or not all(conv_fft.stage_tiles(fft, s) for s in conv_fft.STAGES):
        return None
    return fft


def winograd_gemm_kernels(g, info, plan, tail, out):
    return winograd_gemm.kernels(g, info, plan, tail, out,
                                 separate_planes=bool(info.get('separate_winograd_planes')))


def fft_plans(g):
    import conv_fft
    fft = fft_of(g)
    if fft is None:
        return []
    return [{'kind': 'conv_fft', 'n': fft.n, 'tiles': {s: conv_fft.stage_tiles(fft, s)[0] for s in conv_fft.STAGES},
             'block': 256, 'weight': list(conv_fft.WEIGHT_LAUNCH)}]


def fft_kernels(g, info, plan, tail, out):
    import conv_fft
    fft = fft_of(g)
    if fft is None or fft.n != plan['n']:
        raise lower.Unsupported('conv_fft', 'not a stride-1 one-group convolution of a kernel >= 5 x 5 on N x N planes')
    kernels, workspaces = conv_fft.pipeline(fft, info['a'], info['b'], info['bias'] if g.bias else None, out, tail,
                                            tiles=plan['tiles'], block=plan['block'], weight=plan['weight'],
                                            separate_buffers=bool(info.get('separate_fft_buffers')))
    for k in kernels:
        k.notes = {**g.notes(), **k.notes, 'tail': list(tail)}
    return kernels, workspaces


def fft_moves(g, plan):
    import conv_fft
    fft = fft_of(g)
    result = []
    for s in conv_fft.STAGES:
        result += [dict(plan, tiles={**plan['tiles'], s: t}) for t in conv_fft.stage_tiles(fft, s) if t != plan['tiles'][s]]
    result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    result += [dict(plan, weight=list(w)) for w in FFT_WEIGHT_LAUNCHES if list(w) != plan['weight']]
    return result


# ---------------------------------------------------------------- the family interface

def convolution(node, values):
    """The single-kernel strict lowering of one node (conv_folds with its default launch); transposed
    convolutions are family_tconv's."""
    args = node['args']
    if len(args) > 6 and args[6]:
        import family_tconv
        return family_tconv.convolution(node, values)
    g, x, w, b, out = geometry(node, values)
    info = info_of(g, x, w, b, out)
    [k], _ = folds_kernels(g, info, folds_plan(g), [], info['out'])
    k.family = FAMILY
    return k


def info_of(g, x, w, b, out):
    return {'family': FAMILY, **g.notes(), 'a': (x['storage'], x['storage_offset']), 'b': (w['storage'], w['storage_offset']),
            'bias': (b['storage'], b['storage_offset']) if b else None, 'out': (out['storage'], out['storage_offset']),
            'out_elements': g.outputs}


def info(k):
    """Stage facts of the LOWERINGS kernel: notes plus the (storage, offset) of its operands."""
    buffers = [a[1:] for a in k.arguments if a[0] == 'buffer']
    notes = {key: v for key, v in k.notes.items() if key != 'tail'}
    g = Geometry.of(notes)
    return {'family': FAMILY, **g.notes(), 'a': buffers[0], 'b': buffers[1], 'bias': buffers[2] if g.bias else None,
            'out': buffers[-1], 'out_elements': g.outputs}


LOWERINGS = {OP: convolution}


def depthwise(g):
    return g.groups == g.ic == g.oc and g.groups > 1


# #1365: opt-in tiled schedules of conv_folds for depthwise convolutions (one row = one (image, channel) plane):
# one plane group per plane (at most 65535 / TILES), BLOCK threads per plane, TILES column tiles (None: one output
# per thread, ceil(OH*OW / BLOCK) tiles, at most 64), the tap fold unrolled.
DEPTHWISE_TILED = ((128, 1), (64, 1), (256, 1), (512, 1), (256, 2), (512, 2), (128, None), (256, None), (1024, None))


def depthwise_tiled_plans(g):
    """The tiled conv_folds plans of a depthwise geometry (none otherwise); every one is bitwise the default."""
    if not depthwise(g):
        return []
    rows, result = g.batch * g.oc, []
    for block, tiles in DEPTHWISE_TILED:
        tiles = tiles or math.ceil(g.out_plane / block)
        if tiles > 64 or (tiles - 1) * block >= g.out_plane or \
                any(p['block'] == block and p['tiles'] == tiles for p in result):
            continue
        for narrow in (False, True):
            result.append({'kind': 'conv_folds', 'map': 'tiled', 'groups': min(rows, 65535 // tiles), 'block': block,
                           'tiles': tiles, 'narrow': narrow, 'unroll': g.taps})
    return result


def folds_plan(g):
    return {'kind': 'conv_folds', 'grid': min(65535, math.ceil(g.batch * g.oc * g.out_plane / 128)), 'block': 128}


def direct_tiles(g):
    return [list(t) for t in CONV_TILES if g.oc % t[0] == 0 and t[1] <= g.out_plane]


def gemm_plan(g, body='fma'):
    """The default GEMM lowering: the largest chunk that has an admissible partials tile."""
    if g.groups != 1:
        return None
    if body == 'split' and (g.terms > SPLIT_K_LIMIT or g.oc < SPLIT_BN_MIN):
        return None
    if body == 'single' and (g.oc < SINGLE_MIN or g.terms > SINGLE_K_LIMIT):
        return None
    for chunk in reversed(chunks(g)):
        tiles = gemm_tiles(g, chunk, body)
        if tiles:
            return {'kind': 'conv_gemm', 'body': body, 'chunk': chunk, 'slices': 1, 'partials': tiles[0], 'block': 256}
    return None


def gemm_tiles(g, chunk, body='fma'):
    """Partials tiles the GEMM selection admits: BN <= N = OC, and BM dividing the chunk's rows chunk*P (the
    partials source is a batched A of chunk*P rows per slice; a tile's rows lie in one batch). Probed: m = 1568
    refuses BM = 64 and admits BM = 32. Those whose BN divides OC first. The split body's tile is chosen by the
    compiler (first valid of its printed tiles); rows are padded to its BM (split_bm) and it takes [grid]."""
    m = chunk * g.out_plane
    if body == 'split':
        return [[216]] if split_bm(m) else []
    if body == 'single':
        rows = padded_rows(m, SINGLE_BM)
        return [[single_grids(rows, g.oc)[-1]]] if m >= SINGLE_MIN and rows * 3 <= m * 4 else []
    # rows padded up to a multiple of BM when it does not divide them (at most a third more rows): the im2col
    # workspace's extra rows repeat input words and the reduce never reads their partials (7 x 7 planes: m = 98)
    tiles = [list(t) for t in GEMM_TILES if t[1] <= g.oc and padded_rows(m, t[0]) * 3 <= m * 4]
    return sorted(tiles, key=lambda t: (m % t[0] != 0, g.oc % t[1] != 0))


def padded_rows(m, bm):
    return -(-m // bm) * bm


def split_bm(m):
    """The split body's rows multiple: the largest printed BM whose padding adds at most a third more rows."""
    return next((bm for bm in SPLIT_BM if bm <= padded_rows(m, bm) and padded_rows(m, bm) * 3 <= m * 4), None)


def single_ok(g, rows, slices):
    """contraction.tf32_mma_gemm admits the partials: >= 128 rows (a multiple of 128 when split) and OC >= 128,
    whole slices of at most 16384 terms."""
    return (rows >= SINGLE_MIN and rows % SINGLE_BM == 0 and g.oc >= SINGLE_MIN and g.terms % slices == 0 and
            g.terms // slices <= SINGLE_K_LIMIT)


def single_grids(rows, oc):
    tiles = math.ceil(rows / 128) * math.ceil(oc / 128)
    return sorted({min(65535, tiles)} | {t for t in SINGLE_GRIDS if t < tiles})


def plan_rows(g, plan):
    """The partials rows per slice of a conv_gemm plan: chunk*P rounded up to the tile's BM."""
    bm = (split_bm(plan['chunk'] * g.out_plane) if plan['body'] == 'split' else
          SINGLE_BM if plan['body'] == 'single' else plan['partials'][0])
    return padded_rows(plan['chunk'] * g.out_plane, bm)


def direct_ok(g):
    hp, wp = g.padded_spatial
    return g.unit and bool(direct_tiles(g)) and g.batch * g.ic * hp * wp < INDEX_LIMIT and g.outputs < INDEX_LIMIT * 4


def baseline(info):
    g = Geometry.of(info)
    if direct_ok(g):
        return {'kind': 'conv_direct', 'tile': direct_tiles(g)[0], 'block': 256}
    plan = gemm_plan(g)
    return plan if plan is not None else folds_plan(g)


def kernels(info, plan, tail, out):
    g = Geometry.of(info)
    if plan['kind'] == 'conv_depthwise_nhwc':
        return depthwise_nhwc.kernels(g, info, plan, tail, out, sys.modules[__name__])
    builder = {'conv_direct': direct_kernels, 'conv_gemm': gemm_kernels, 'conv_folds': folds_kernels,
               'conv_tf32': tf32_kernels, 'conv_1x1_tf32': pointwise_kernels, 'conv_1x1_rne': rne_1x1_kernels,
               'conv_wgmma': wgmma_conv_kernels,
               'conv_nhwc_row_run': nhwc_row_run_kernels,
               'conv_winograd': winograd_kernels, 'conv_fft': fft_kernels,
               'conv_grouped': grouped_kernels, 'conv_grouped_gemm': grouped_gemm_kernels,
               'conv_grouped_tf32': grouped_tf32_kernels, 'conv_winograd_gemm': winograd_gemm_kernels,
               'conv_s2d': space_to_depth.kernels, 'conv_gemv_warp': gemv_kernels,
               'conv_gemv_ordered_lanes': ordered_gemv_kernels}[plan['kind']]
    return builder(g, info, plan, list(tail), out)


def numerics(plan):
    if plan['kind'] in ('conv_tf32', 'conv_1x1_tf32', 'conv_1x1_rne', 'conv_wgmma', 'conv_grouped_tf32',
                        'conv_nhwc_row_run') or \
            (plan['kind'] == 'conv_gemm' and plan['body'] in ('split', 'single')):
        return 'tf32'
    if plan['kind'] in ('conv_winograd', 'conv_fft', 'conv_winograd_gemm', 'conv_s2d', 'conv_gemv_warp') or \
            (plan['kind'] == 'conv_gemm' and plan['slices'] > 1):
        return 'reordered'
    return 'ordered'


def moves(info, plan, tf32):
    g = Geometry.of(info)
    kind, result = plan['kind'], []
    # parameters of the current lowering
    if kind == 'conv_direct':
        result += [dict(plan, tile=t) for t in direct_tiles(g) if t != plan['tile']]
        result += [dict(plan, block=b) for b in BLOCKS if b != plan['block'] and (g.padded or g.bias)]
    elif kind == 'conv_grouped':
        result += [dict(plan, tile=t) for t in grouped_tiles(g) if t != plan['tile']]
        result += [dict(plan, block=b) for b in BLOCKS if b != plan['block'] and (g.padded or g.bias)]
    elif kind == 'conv_grouped_tf32':
        result += [dict(plan, grid=t) for t in grouped_tf32_grids(g) if t != plan['grid']]
        result += [dict(plan, block=b) for b in BLOCKS if b != plan['block'] and g.bias]
    elif kind == 'conv_grouped_gemm':
        batch = plan.get('batch', 'none')
        result += [dict(plan, tile=t) for t in grouped_gemm_tiles(g, batch) if t != plan['tile']]
        result += [dict(plan, block=b) for b in BLOCKS if b != plan['block'] and (g.bias or batch == 'all')]
    elif kind == 'conv_folds' and plan.get('map') == 'tiled':
        result += [p for p in depthwise_tiled_plans(g) if p != plan]
    elif kind == 'conv_folds':
        rows = g.batch * g.oc * g.out_plane
        for b in FOLD_BLOCKS:
            for grid in sorted({math.ceil(rows / b), 432, 864, 1728, 3456}):
                if (b, grid) != (plan['block'], plan['grid']) and grid <= 65535:
                    result.append(dict(plan, block=b, grid=grid))
    elif kind == 'conv_gemm':
        cs = [c for c in chunks(g) if gemm_tiles(g, c, plan['body'])]
        i = cs.index(plan['chunk']) if plan['chunk'] in cs else len(cs) - 1
        for j in (i - 1, i + 1):
            if 0 <= j < len(cs):
                tiles = gemm_tiles(g, cs[j], plan['body'])
                result.append(dict(plan, chunk=cs[j], partials=plan['partials'] if plan['body'] == 'split' or plan['partials'] in tiles
                                   else tiles[0]))
        for s in SLICES:
            if s != plan['slices'] and g.terms % s == 0 and \
                    (plan['body'] != 'single' or single_ok(g, plan_rows(g, plan), s)):
                result.append(dict(plan, slices=s))
        if plan['body'] == 'single':
            rows = plan_rows(g, plan) * plan['slices']
            result += [dict(plan, partials=[t]) for t in single_grids(rows, g.oc) if [t] != plan['partials']]
        elif plan['body'] == 'split':
            result += [dict(plan, partials=[grid]) for grid in SPLIT_GRIDS if [grid] != plan['partials']]
        else:
            result += [dict(plan, partials=t) for t in gemm_tiles(g, plan['chunk']) if t != plan['partials']]
        result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    elif kind == 'conv_tf32':
        result += [dict(plan, grid=grid) for grid in TF32_GRIDS if grid != plan['grid']]
        result += [dict(plan, **{'pass': p}) for p in TF32_PASSES if p != plan['pass']]
        result += [dict(plan, chunk=c) for c in tf32_chunks(g) if c != plan.get('chunk', g.oc)]
        # #1446: the blocked narrow launch in one move (the pass and chunk moves above reach it in two)
        widest = tf32_chunks(g)[-1] if tf32_chunks(g) else g.oc
        if g.oc > TF32_OC and widest not in tf32_base_chunks(g) and plan['pass'] != NARROW_PASS and \
                plan.get('chunk', g.oc) != widest:
            result.append(dict(plan, chunk=widest, **{'pass': NARROW_PASS}))
        if g.bias or plan.get('chunk', g.oc) != g.oc:
            result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    elif kind == 'conv_nhwc_row_run':
        result += [dict(plan, grid=grid) for grid in NHWC_ROW_RUN_GRIDS if grid != plan['grid']]
    elif kind == 'conv_1x1_tf32':
        fold = bool(plan.get('fold'))
        result += [dict(plan, grid=t) for t in pointwise_grids(g, fold) if t != plan['grid']]
        if pointwise_foldable(g, per_batch_rows=True) and not plan.get('pad'):   # the other launch shape
            other = not fold
            result.append(dict(plan, fold=other, grid=[t for t in pointwise_grids(g, other) if t <= 432][-1]))
        if g.bias or plan.get('pad'):
            result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    elif kind == 'conv_wgmma':
        result += [dict(plan, variant=v) for v in wgmma_conv_variants(g) if v != plan['variant'] and plan.get('oc_tile') != 256]
        if g.oc > 128:
            result += [dict(plan, oc_tile=n) for n in (64, 128) if g.oc % n == 0 and n != plan.get('oc_tile', 128)]
            if g.oc % 256 == 0 and 'conv' in wgmma_conv_variants(g) and plan.get('oc_tile') != 256:
                result.append(dict(plan, variant='conv', oc_tile=256))
        result += [dict(plan, grid=grid) for grid in WGMMA_GRIDS if grid != plan['grid']]
        if g.bias:
            result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    elif kind == 'conv_1x1_rne':
        import wgmma_rne
        result += wgmma_rne.plan_moves(plan, rne_1x1_offered(g, info), 'conv_1x1_rne')
        if g.bias:
            result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    elif kind == 'conv_winograd':
        tr, groups, grid = plan['launch']
        result += [dict(plan, launch=[t, groups, grid]) for t in WINOGRAD_TR if t != tr]
        result += [dict(plan, launch=[tr, groups, gr]) for gr in WINOGRAD_GRIDS if gr != grid]
        result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    elif kind == 'conv_fft':
        result += fft_moves(g, plan)
    elif kind == 'conv_winograd_gemm':
        result += winograd_gemm.moves(g, plan)
    elif kind == 'conv_s2d':
        result += space_to_depth.moves(g, plan, sys.modules[__name__])
    elif kind == 'conv_gemv_warp':
        result += gemv_warp.moves(plan, g.ic)
    # other lowerings, with default parameters
    if kind != 'conv_depthwise_nhwc' and depthwise_nhwc.admissible(g):
        result.append({'kind': 'conv_depthwise_nhwc', 'block': 128})
    if kind != 'conv_gemv_warp' and gemv_ok(g):
        result.append({'kind': 'conv_gemv_warp', **gemv_warp.START})
    if kind != 'conv_direct' and direct_ok(g):
        result.append({'kind': 'conv_direct', 'tile': direct_tiles(g)[0], 'block': 256})
    if kind != 'conv_folds' or plan.get('map') == 'tiled':
        result.append(folds_plan(g))
    if kind != 'conv_folds' or plan.get('map') != 'tiled':
        result += depthwise_tiled_plans(g)
    if kind != 'conv_grouped' and grouped_plan(g) is not None:
        result.append(grouped_plan(g))
    for batch in GROUPED_BATCH:          # each batched mode is its own entry (their tiles differ)
        entry = grouped_gemm_plan(g, batch)
        if entry is not None and not (kind == 'conv_grouped_gemm' and plan.get('batch', 'none') == batch):
            result.append(entry)
    if kind != 'conv_winograd':
        result += winograd_plans(g)
    if kind != 'conv_fft':
        result += fft_plans(g)
    if kind != 'conv_winograd_gemm':
        result += winograd_gemm.plans(g)
    if kind != 'conv_s2d':
        result += space_to_depth.plans(g, sys.modules[__name__])
    fma = gemm_plan(g)
    if fma is not None and not (kind == 'conv_gemm' and plan['body'] == 'fma'):
        result.append(fma)
        # split-K entries too: one slice is often slower than the current lowering where several are faster
        # (#9's 14 x 14 layers: 0.16 ms direct, 0.07 ms at 4 slices), and the beam would not cross it
        result += [dict(fma, slices=s) for s in SLICES if s > 1 and g.terms % s == 0]
    if tf32:
        split = gemm_plan(g, 'split')
        if split is not None and not (kind == 'conv_gemm' and plan['body'] == 'split'):
            result.append(split)
        single = gemm_plan(g, 'single')
        if single is not None and not (kind == 'conv_gemm' and plan['body'] == 'single'):
            result.append(single)
            # split-K entries over the input channels too (small planes: too few tiles at one slice)
            rows = plan_rows(g, single)
            result += [dict(single, slices=q, partials=[single_grids(rows * q, g.oc)[-1]]) for q in SLICES
                       if q > 1 and single_ok(g, rows, q)]
        if kind != 'conv_tf32' and TF32_DIRECT and tf32_plan(g) is not None:
            result.append(tf32_plan(g))
            result += tf32_blocked_plans(g)
            # #1446 C (maintainer, 2026-11-30: take every C-eligible stage): the chunked launch on the narrow request
            # in one move too, so a group on another lowering reaches the guard-free premised kernel even where the
            # guarded plain launch in between is slower; the compiler refuses it outside C's class
            if lower.TF32_PREMISE:
                result.append(dict(tf32_plan(g), **{'pass': NARROW_PASS}))
        if kind != 'conv_nhwc_row_run' and nhwc_row_run_ok(g):
            result.append({'kind': 'conv_nhwc_row_run', 'grid': 864})
        if kind != 'conv_1x1_tf32' and pointwise_ok(g):
            result.append(pointwise_plan(g))
            if not pointwise_foldable(g) and pointwise_foldable(g, per_batch_rows=True):
                # the fold over per-batch tile rows: a move, never the default (refused by older compilers)
                result.append(dict(pointwise_plan(g), fold=True,
                                   grid=[t for t in pointwise_grids(g, True) if t <= 432][-1]))
        if kind != 'conv_1x1_tf32' and pointwise_pad_ok(g):
            result.append({'kind': 'conv_1x1_tf32', 'grid': [t for t in pointwise_grids(g, True) if t <= 432][-1],
                           'block': 256, 'fold': True, 'pad': True})
        if kind != 'conv_wgmma' and wgmma_conv_ok(g, info.get('target_profile')):
            result.append({'kind': 'conv_wgmma', 'variant': wgmma_conv_variants(g)[0], 'grid': WGMMA_GRIDS[0], 'block': 256})
        if kind != 'conv_1x1_rne' and rne_1x1_ok(g):
            import wgmma_rne                     # h100@v0 only (#1426); empty on every other profile
            result += [{'kind': 'conv_1x1_rne', **p, 'block': 256}
                       for p in wgmma_rne.starts(rne_1x1_offered(g, info))]
        if kind != 'conv_grouped_tf32' and grouped_tf32_plan(g) is not None:
            result.append(grouped_tf32_plan(g))
    else:
        result = [p for p in result if numerics(p) != 'tf32']
    return result
