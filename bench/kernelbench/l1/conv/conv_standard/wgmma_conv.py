#!/usr/bin/env python3
"""The direct TF32 wgmma convolution pipeline on h100@v0 (study/compiler_requests/h100-wgmma-conv).

Four stages over one caller (arguments: 0 input NCHW, 1 weight OIHW, 2 rounded input R (NCHW), 3 the NHWC workspace,
4 the KRSC workspace, 5 output NCHW, 6 rows = batches*OC, 7 the transpose's pixel rows):
  0  round(x)    exact (loop.parallelize): R[i] = tf32-rna/v1(input[i]), the rounding of presplit.py's hi plane;
  1  transpose   exact (contraction.ordered_fp32_conv transpose launch, nhwc.py): NHWC[(b*P + p)*IC + c] = R[(b*IC + c)*P + p];
  2  krsc(w)     exact (loop.parallelize): KRSC[oc*K + tap*IC + ic] = tf32-rna/v1(weight[(oc*IC + ic)*TAPS + tap]);
  3  wgmma conv  a100-tf32-mma/v1 with contraction.tf32_wgmma [grid] ["conv"]: the NHWC form of the generalized TF32
                 template over NHWC and KRSC (producers {'stage': 1} and {'stage': 2}), printed by emit/WgmmaConvPrinter.v.
Stages 0 and 1 together write rna(x) in NHWC order; tf32-rna/v1 is idempotent, so stage 3's declared chain over the
words it reads (which rounds them again) is the convolution's chain over the caller's words. Stage 3's relation is
tf32-wgmma-conv-output-budget/v1 (Tf32PipelineStage.wc_mixed_stage_sound): every published word within
tg_output_budget_at wgmma_tf32_documented_parameters of tg_source_chain over the NHWC and KRSC words.

This is the v2/v4 form (a separate exact round stage; the conv kernel checks that every staged word is a TF32 fixed
point), with the blocks per SM of each plan (v8): 2 for #55 (grid 228), 1 for #63 (grid 114). Window 3 measured the
in-kernel rounding of v5/v6 2.2-3.8 ms slower in the conv stage than this form's 1.29 ms round stage (#55).

The fused form (FORM 'fused', the default): one exact stage writes rna(x) in NHWC (nhwc.transpose_source(g,
rounded=True), the rounded transpose of analyses/transpose/TransposeSource.v, read and write once), so three stages
over one caller (arguments: 0 input NCHW, 1 weight OIHW, 2 the rounded NHWC workspace, 3 KRSC, 4 output, 5 rows,
6 the transpose's pixel rows):
  0  rounded transpose  exact: NHWC[(b*P + p)*IC + c] = tf32-rna/v1(input[(b*IC + c)*P + p]);
  1  krsc(w)            exact, as above;
  2  wgmma conv         as above, producers {'stage': 0} and {'stage': 1}.
FORM 'round' is the four-stage form above.

Problems (PROBLEMS): the standard convolutions #55, #56 and #63, and the stride-1, one-group transposed convolutions
#65, #69 and #78 (TRANSPOSED; #65 has OC = 64, #78 OC = 32: the m64n64k8 and m64n32k8 plans). A transposed
convolution runs as its equivalent direct convolution
(kernelbench_conv_transpose_common/workload.py ConvTranspose.equivalent_conv: padding d*(K-1) - p over the original
input, which the conv stage's TMA boxes zero-fill), with the flipped weight: its krsc stage reads the caller's
[IC, OC, KH, KW] weight at the reversed tap (the #443 gather, as nhwc.weight_source(flipped=True)) and rounds it,
KRSC[oc*K + tap*IC + ic] = tf32-rna/v1(weight[(ic*OC + oc)*TAPS + (TAPS-1-tap)]). The conv stage is unchanged: a
standard convolution over the KRSC words, with the same relation.

The 1-D transposed convolution #64 (LIFTED, issue #1053) runs as the same 2-D form with a unit height: input
[N, IC, 1, L], weight [IC, OC, 1, K], output [N, OC, 1, L'] (lift_1d). The caller's words are the same bytes in the
same order (a unit dimension adds no stride), so the stages, their sources and the conv pass are the 2-D ones: the
equivalent direct convolution pads the width by K - 1 - p and the height by nothing, and the flipped krsc stage reads
weight[(ic*OC + oc)*K + (K-1-tap)], which is the [IC, OC, K] weight's reversed tap. No new source, pass or proof.
"""
from __future__ import annotations

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[5]
sys.path.insert(0, str(ROOT))
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload  # noqa: E402
from bench.kernelbench.l1.conv.conv_transpose_common.prelayout import RNA_CONSTANTS, RNA_BODY  # noqa: E402

PROFILE = 'h100@v0'
PASS = 'contraction.tf32_wgmma'
PROBLEMS = (55, 56, 57, 62, 63, 64, 65, 69, 71, 78, 80)
TRANSPOSED = (57, 64, 65, 69, 71, 78)   # stride-1, one-group transposed convolutions: the equivalent direct convolution, flipped weight
LIFTED = (64,)   # 1-D transposed convolutions run as the 2-D form with a unit height (lift_1d)
GRID = 228  # two blocks per SM of the H100 PCIe (32-word chunks); #63 (IC = 16) runs one block per SM
GRIDS = {55: 228, 56: 228, 57: 228, 62: 228, 63: 114, 64: 228, 65: 228, 69: 228, 71: 228, 78: 228, 80: 228}
BLOCK = 256
# The conv stage's request strings (forms/tf32_wgmma/Extension.v wg_conv_requestb). 'conv' is every problem's
# default. The guard-free ones (PREMISED_VARIANTS) need the caller premises on the model input and weight (a value
# premise of power 55 and no subnormals), which the runner checks on the host (experiment_wgmma_conv.py). TWO_TILE
# (#1096, study/compiler_requests/gh200-l1-65-oc64): the planar im2col form at OC = 64 only, two 128 x 64 machine tiles
# per consumer warpgroup (emit/WgmmaConvPrinter.v wc_t2_*, analyses/wgmma/WgmmaConvTwoTile.v); off by default.
TWO_TILE = 'conv-premised-2t'
VARIANTS = ('conv', 'conv-gw', 'conv-premised', 'conv-pingpong', TWO_TILE)
PREMISED_VARIANTS = ('conv-premised', 'conv-pingpong', TWO_TILE)
# The conv stage's block size per request (the request's mark: forms/tf32_wgmma/Extension.v wg_map_checked).
VARIANT_BLOCKS = {'conv': 288, 'conv-gw': 384, 'conv-premised': 320, 'conv-pingpong': 320, TWO_TILE: 352}


def im2col_tma_bytes(g: workload.Conv, variant='conv') -> int:
    """The bytes the im2col form's TMA loads place (32-word chunks): per super tile (256 positions, 512 for TWO_TILE)
    and chunk, one 256 x 32-word im2col box per 256 positions and one OC x 32-word weight box."""
    positions = g.batches * g.out_plane
    tiles = -(-positions // 128)
    per = 4 if variant == TWO_TILE else 2
    supers = -(-tiles // per)
    chunks = g.taps * g.ic // 32
    return supers * chunks * ((per // 2) * 256 + g.oc) * 32 * 4
STAGES = ('round', 'transpose', 'krsc', 'conv')
INPUT, WEIGHT, ROUNDED, NHWC, KRSC, OUTPUT, ROWS, PIXELS = range(8)
ROUND_BINDINGS = [{'argument': INPUT}, {'argument': ROUNDED}]
TRANSPOSE_BINDINGS = [{'argument': ROUNDED}, {'argument': NHWC}, {'argument': PIXELS}]
KRSC_BINDINGS = [{'argument': WEIGHT}, {'argument': KRSC}]
CONV_BINDINGS = [{'argument': NHWC}, {'argument': KRSC}, {'argument': OUTPUT}, {'argument': ROWS}]
CONV_PRODUCERS = [{'stage': 1}, {'stage': 2}, None, None]
ROUND_SITE = 3 + 5     # the loop of round_source after its constants
FORMS = ('fused', 'round')
FORM = 'fused'
FUSED_STAGES = ('transpose', 'krsc', 'conv')
F_INPUT, F_WEIGHT, F_NHWC, F_KRSC, F_OUTPUT, F_ROWS, F_PIXELS = range(7)
F_TRANSPOSE_BINDINGS = [{'argument': F_INPUT}, {'argument': F_NHWC}, {'argument': F_PIXELS}]
F_KRSC_BINDINGS = [{'argument': F_WEIGHT}, {'argument': F_KRSC}]
F_CONV_BINDINGS = [{'argument': F_NHWC}, {'argument': F_KRSC}, {'argument': F_OUTPUT}, {'argument': F_ROWS}]
F_CONV_PRODUCERS = [{'stage': 0}, {'stage': 1}, None, None]


def stage_names(form=FORM):
    return FUSED_STAGES if form == 'fused' else STAGES


def conv_stage(form=FORM) -> int:
    return len(stage_names(form)) - 1


def workspaces(form=FORM):
    """The argument indices of the written workspaces (poisoned before a launch)."""
    return (F_NHWC, F_KRSC) if form == 'fused' else (ROUNDED, NHWC, KRSC)
KRSC_SITE = 5 + 5      # the loop of krsc_source after its constants
FLIPPED_KRSC_SITE = 7 + 5   # with the flipped gather's two extra constants


def krsc_site(flipped: bool = False) -> int:
    return FLIPPED_KRSC_SITE if flipped else KRSC_SITE


def flipped(problem: int) -> bool:
    """A transposed convolution: its krsc stage reads the [IC, OC, KH, KW] weight at the reversed tap."""
    return problem in TRANSPOSED


def lifted(problem: int) -> bool:
    """A 1-D transposed convolution: run as the 2-D form with a unit height (lift_1d)."""
    return problem in LIFTED


def lift_1d(t):
    """The 2-D transposed convolution of a 1-D one t with a unit height: spatial (1, L), kernel (1, K), stride,
    padding, output padding and dilation (1, s), (0, p), (0, q), (1, d). Its input, weight and output are t's words in
    t's order ([N, IC, 1, L], [IC, OC, 1, K], [N, OC, 1, L'])."""
    from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
    if t.dims != 1:
        raise ValueError('only a 1-D geometry is lifted')
    return ConvTranspose(t.rows, t.oc, t.ic, (1,) + t.spatial, (1,) + t.kernel, (1,) + t.stride, (0,) + t.padding,
                         (0,) + t.output_padding, (1,) + t.dilation, t.groups)


def original_batches(problem: int) -> int:
    if flipped(problem):
        from bench.kernelbench.l1.conv.conv_transpose_common.workload import VARIANTS
        return VARIANTS[problem]['batch']
    return workload.VARIANTS[problem]['batch']


def geometry(problem: int, batches: int = 0) -> workload.Conv:
    """The direct convolution the conv stage computes (for a transposed problem, its equivalent convolution)."""
    if flipped(problem):
        from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
        t = ConvTranspose.original(problem)
        if batches:
            t = ConvTranspose(batches * t.oc, t.oc, t.ic, t.spatial, t.kernel, t.stride, t.padding, t.output_padding,
                              t.dilation, t.groups)
        if lifted(problem):
            t = lift_1d(t)
        return t.equivalent_conv()
    v = workload.VARIANTS[problem]
    b = batches or v['batch']
    return workload.Conv(b * v['oc'], v['oc'], v['ic'], v['spatial'], v['kernel'], v['stride'], v['padding'],
                         v['dilation'], v['bias'])


def round_source(elements: int) -> bytes:
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @round_x(%input: memref<{elements}xf32>, %rounded: memref<{elements}xf32>) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %count = arith.constant {elements} : index
{RNA_CONSTANTS}      scf.for %i = %zero to %count step %one {{
        %w = memref.load %input[%i] : memref<{elements}xf32>
{RNA_BODY}        memref.store %wr, %rounded[%i] : memref<{elements}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def krsc_source(g: workload.Conv, flipped: bool = False) -> bytes:
    """The rounded KRSC gather. `flipped` (a stride-1 transposed convolution): the caller's weight is [IC, OC, taps]
    and is read at the reversed tap, spelled ((tap+1)*(TAPS-1)) mod TAPS as in nhwc.weight_source (index subtraction
    has no bounded admission rule)."""
    n, ic, taps, oc = g.weights, g.ic, g.taps, g.oc
    if flipped:
        extra = f'''      %last_tap = arith.constant {taps - 1} : index
      %out_channels = arith.constant {oc} : index
'''
        index = '''        %tap_next = arith.addi %tap, %one : index
        %flip_product = arith.muli %tap_next, %last_tap : index
        %flipped = arith.remui %flip_product, %taps : index
        %row0 = arith.muli %channel, %out_channels : index
        %row = arith.addi %row0, %oc : index
        %base = arith.muli %row, %taps : index
        %index = arith.addi %base, %flipped : index
'''
    else:
        extra = ''
        index = '''        %row0 = arith.muli %oc, %channels : index
        %row = arith.addi %row0, %channel : index
        %base = arith.muli %row, %taps : index
        %index = arith.addi %base, %tap : index
'''
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @to_krsc(%weight: memref<{n}xf32>, %krsc: memref<{n}xf32>) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %count = arith.constant {n} : index
      %channels = arith.constant {ic} : index
      %taps = arith.constant {taps} : index
{extra}{RNA_CONSTANTS}      scf.for %i = %zero to %count step %one {{
        %channel = arith.remui %i, %channels : index
        %rest = arith.divui %i, %channels : index
        %tap = arith.remui %rest, %taps : index
        %oc = arith.divui %rest, %taps : index
{index}        %w = memref.load %weight[%index] : memref<{n}xf32>
{RNA_BODY}        memref.store %wr, %krsc[%i] : memref<{n}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


TRANSPOSE_STATIC_BYTES = 48 * 1024   # the transpose printer's static workgroup limit


def transpose_tile(g: workload.Conv) -> int:
    """The transpose stage's tile TP: nhwc.TRANSPOSE_TILE (128) when it prints, else the largest of 64 and 32 that
    does. emit/TransposeTilesPrinter.v tt_shape_printb: TP divides the plane, TP*IC is a multiple of 1024 and the
    IC x (TP+1) words fit the static 48 KiB. Every 2-D problem here (IC <= 64) keeps 128; #64 (IC = 128, 132 KiB
    at 128) takes 64."""
    for tile in (nhwc.TRANSPOSE_TILE, 64, 32):
        if g.plane % tile == 0 and tile * g.ic % 1024 == 0 and 4 * g.ic * (tile + 1) <= TRANSPOSE_STATIC_BYTES:
            return tile
    return nhwc.TRANSPOSE_TILE   # no printable tile: the request is refused as before


def transpose_grid(g: workload.Conv, tile: int, limit=65535) -> int:
    """One block per tile of `tile` pixel rows (the persistent loop runs once), up to the launch limit."""
    return min(limit, -(-nhwc.transpose_rows(g) // tile))


def parallel_grid(elements: int) -> int:
    return min(65535, -(-elements // BLOCK))


def sessions(*args, **kwargs):
    raise RuntimeError('sessions is retired; use kcert.Session')


def counts(g: workload.Conv, form=FORM):
    """The element counts of the caller's allocations."""
    if form == 'fused':
        return [g.inputs, g.weights, g.inputs, g.weights, g.outputs]
    return [g.inputs, g.weights, g.inputs, g.inputs, g.weights, g.outputs]


def shared_witness(g: workload.Conv, rows=0, pixels=None, form=FORM) -> dict:
    """Compact pipeline caller: zero input and weight, poisoned workspaces and output, 4096-byte guards."""
    counts_ = counts(g, form)
    written = workspaces(form) + ((F_OUTPUT,) if form == 'fused' else (OUTPUT,))
    allocations = [nhwc.pattern(i, n, workload.POISON if i in written else 0, True, i in written)
                   for i, n in enumerate(counts_)]
    return {'arguments': [{'allocation': i, 'extent': n} for i, n in enumerate(counts_)] +
            [{'integer': rows}, {'integer': nhwc.transpose_rows(g) if pixels is None else pixels}],
            'allocations': allocations}


def stages(made):
    if len(made) == 3:
        t, w, c = made
        return [(t, F_TRANSPOSE_BINDINGS), (w, F_KRSC_BINDINGS), (c, F_CONV_BINDINGS, {'producers': F_CONV_PRODUCERS})]
    r, t, w, c = made
    return [(r, ROUND_BINDINGS), (t, TRANSPOSE_BINDINGS), (w, KRSC_BINDINGS),
            (c, CONV_BINDINGS, {'producers': CONV_PRODUCERS})]


def build(*args, **kwargs):
    raise RuntimeError('build is retired; use kcert.Session')


def krsc_reference(torch, weight, flipped=False):
    """The words the krsc stage writes: tf32-rna/v1 of the caller's [OC, IC, KH, KW] weight in KRSC order (flipped:
    the [IC, OC, KH, KW] weight with the channels exchanged and every tap reversed)."""
    from bench.kernelbench.l1.conv.conv_standard.prerounded import rna_tensor
    if weight.dim() == 3:   # a 1-D weight [*, *, K]: the lifted [*, *, 1, K] (lift_1d)
        weight = weight.unsqueeze(2)
    if flipped:
        weight = weight.transpose(0, 1).flip(dims=(2, 3))
    return rna_tensor(torch, weight.permute(0, 2, 3, 1).contiguous())


def nhwc_reference(torch, data):
    """The rounded NHWC workspace (either form): tf32-rna/v1 of the caller's [N, IC, H, W] input in NHWC order."""
    from bench.kernelbench.l1.conv.conv_standard.prerounded import rna_tensor
    if data.dim() == 3:   # a 1-D input [N, IC, L]: the lifted [N, IC, 1, L] (lift_1d)
        data = data.unsqueeze(2)
    return rna_tensor(torch, data.permute(0, 2, 3, 1).contiguous())
