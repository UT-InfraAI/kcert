"""L2 #91's channel softmax statistic folded into the guard-free im2col wgmma conv epilogue (#1093), as stages of the
wgmma phase route (wgmma.py, `softmax_fold=True`).

#91's softmax over the 128 channels uses the constant shift 1 (direct_phase.statistics: `%maximum = 1.0`, the bound
of its policy), so its statistic per phase position is the ordered FP32 sum, from +0 over k = 0..127, of
exp_hw((y[b, k, p] + conv_bias[k]) - 1) ([fp32-exp-hw/v1]), followed by its hardware reciprocal. There is no running
maximum to fold, so the fold is the sum of exponentials (design (b) of #1093 without its maximum half).

- `fold_source(d)`: the fused source of one phase conv d (C.Conv, OC = 128, the im2col class): the bias-free NHWC
  convolution of nhwc.flattened(d) with its row loop over images and its term fold inside a channel fold

      for b < images, p < OP:   S[b*OP + p] = the +0-seeded sum over k < 128, in increasing k, of
                                              exp_hw((conv(b, k, p) + conv_bias[k]) - 1)

  the recipe form WgmmaConvFoldRecipe.wcm_sum_template (kind WcmExpSumOne), requested as contraction.tf32_wgmma [grid]
  [guard-free]. The core prints the guard-free im2col kernel with the quad-chain epilogue (emit/WgmmaConvPrinter.v
  wc_folds_body: the exponentials of a thread's 32 channels per pixel row and the ordered sum carried across the
  quad by shfl.sync.idx, WgmmaFoldQuad.wfold_quad_chain_source); the relation is
  tf32-wgmma-conv-fold-output-budget/v1 (Tf32PipelineStage.wcm_mixed_stage_sound at WcmOpExpSum).
- `reciprocal_stage(g, d, j)`: exact; sums[r*4*plane + j*plane + q] = 1 / S_j[r*plane + (q + shift_j) mod plane]
  ([fp32-div-hw/v1]): direct_phase.statistics' reciprocal and its wrapped phase position (wgmma.wrap_fringe), so
  `sums` is the statistics stage's, word for word, whenever S_j is the statistics' ordered sum over the same y_j.

The fold kernel publishes only S_j: the stage cannot also store y_j, which the finish reads. The route is therefore a
measurement route (`wgmma.spec(softmax_fold=True)`, `experiment_wgmma.py --softmax-fold`): each phase stream runs the
plain conv (y_j), the fold (S_j, the same guard-free machine on the same operands) and the reciprocal, in place of
the statistics stage. It measures the exponentials and the ordered sum inside the conv epilogue against the flat
statistics pass (#1093: "measure the exp in the epilogue against keeping it in the flat pass") and is slower than
today's route by about one conv per phase. The store-and-fold kernel that removes the statistics' read of y_j
(both y_j and S_j from one conv) is the next step; study/compiler_requests/gh200-l2-softmax-fold/README.md.
"""
from __future__ import annotations

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.common import wgmma_conv as W
from bench.kernelbench.l2.common.pipeline import Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import tiles
from bench.kernelbench.l2.gemm import stages as G

RELATION = 'tf32-wgmma-conv-fold-output-budget/v1'
EXP_HW = '{kcert.arithmetic = "fp32-exp-hw/v1"}'
DIV_HW = '{kcert.arithmetic = "fp32-div-hw/v1"}'
SHIFT = '1.0'


def fold_source(d, bias='conv_bias') -> bytes:
    """The fused sum source of the phase conv d (the plain fold form of WgmmaConvFoldRecipe with the sum lane)."""
    flat = nhwc.flattened(d)
    text = C.source(flat).decode()
    outputs = d.batches * d.out_plane
    head, rest = text.split('      scf.for %r = %zero to %rows step %one {\n', 1)
    old_signature = f'%output: memref<{flat.outputs}xf32>, %rows: index'
    if old_signature not in head:
        raise ValueError('unexpected convolution source signature')
    head = head.replace(old_signature, f'%{bias}: memref<{d.oc}xf32>, %output: memref<{outputs}xf32>, %rows: index')
    head += (f'      %shift = arith.constant {SHIFT} : f32\n'
             '      %initial = arith.constant 0.0 : f32\n'
             '      scf.for %batch = %zero to %rows step %one {\n')
    lines = rest.split('\n')
    expected = ['        %batch = arith.divui %r, %out_channels : index',
                '        %channel = arith.remui %r, %out_channels : index']
    if lines[:2] != expected:
        raise ValueError('unexpected convolution row loop')
    lines = lines[2:]
    body, out = [], []
    i = 0
    while not lines[i].startswith('          %sum = scf.for'):
        line = lines[i]
        if line == '        %weight_base = arith.muli %channel, %terms : index':
            pass
        elif line == '        %out_base = arith.muli %r, %out_length : index':
            out.append('        %out_base = arith.muli %batch, %out_length : index')
        else:
            out.append(line)
        i += 1
    out.append('          %folded = scf.for %channel = %zero to %out_channels step %one iter_args(%total = %initial) -> (f32) {')
    out.append('            %weight_base = arith.muli %channel, %terms : index')
    while not lines[i].startswith('          }'):
        body.append('  ' + lines[i])
        i += 1
    out += body
    out += ['            }',
            f'            %bias = memref.load %{bias}[%channel] : memref<{d.oc}xf32>',
            '            %biased = arith.addf %sum, %bias : f32',
            '            %shifted = arith.subf %biased, %shift : f32',
            f'            %e = math.exp %shifted {EXP_HW} : f32',
            '            %next_sum = arith.addf %total, %e : f32',
            '            scf.yield %next_sum : f32',
            '          }']
    i += 1
    tail = '\n'.join(lines[i:])
    old_store = f'          memref.store %sum, %output[%out_index] : memref<{flat.outputs}xf32>'
    if old_store not in tail:
        raise ValueError('unexpected convolution store')
    tail = tail.replace(old_store, f'          memref.store %folded, %output[%out_index] : memref<{outputs}xf32>')
    return (head + '\n'.join(out) + '\n' + tail).encode()


def fold_contract(d):
    """The v1 conv contract with the bias view: NHWC 0, KRSC 1, conv_bias 2 (OC words), S 3 (images * OP), images 4."""
    flat = nhwc.flattened(d)
    return buffer_contract([(flat.inputs, False), (flat.weights, False), (d.oc, False),
                            (d.batches * d.out_plane, True)], d.batches)


def fold_stage(d, j, grid, input_stage=0, weight_stage=1):
    """Phase j's fold stage into s_j, contraction.tf32_wgmma [grid] [guard-free] (the fold prints only the guard-free
    kernel: KCERT_WGMMA_CONV_PREMISED=1 or KCERT_WGMMA_CONV_PINGPONG=1)."""
    if not W.premised_requested():
        raise ValueError('the softmax fold needs the guard-free kernel: KCERT_WGMMA_CONV_PREMISED=1 or '
                         'KCERT_WGMMA_CONV_PINGPONG=1')
    if not W.im2col_shape(d) or d.oc != 128 or len(d.spatial) != 2:
        raise ValueError('the softmax fold serves the planar OC = 128 im2col conv class')
    return Stage(f'fold{j}', fold_source(d), fold_contract(d), ['nhwc', f'w{j}', 'conv_bias', f's{j}', ('scalar', 'batches')],
                 [(W.PASS, [], [grid], [W.premised_variant()])], marker=W.MARKER, policy=C.POLICY,
                 producers=[{'stage': input_stage}, {'stage': weight_stage}, 'caller', None, None])


def reciprocal_stage(g, d, j, shift, block=128):
    """sums[r*4*plane + j*plane + q] = fp32-div-hw(1, S_j[r*plane + (q + shift) mod plane]) for r < batches and
    q < plane: the reciprocal and the wrapped phase position of direct_phase.statistics (wgmma.wrap_fringe), over the
    fold's sums; owners (r, q) as the statistics stage's."""
    plane = d.out_plane
    views = G.Views([(f's{j}', g.batches * plane), ('sums', 4 * g.batches * plane)], ['batches'])
    e = G.Emitter()
    k = e.index
    one = e.f32(1.)
    body = [
        f'%shifted = arith.addi %column, {k(shift)} : index',
        f'%position = arith.remui %shifted, {k(plane)} : index',
        f'%source_base = arith.muli %row, {k(plane)} : index',
        '%source = arith.addi %source_base, %position : index',
        views.load(f's{j}', '%source', '%sum'),
        f'%reciprocal = arith.divf {one}, %sum {DIV_HW} : f32',
        f'%stats_batch = arith.muli %row, {k(4 * plane)} : index',
        f'%stats_base = arith.addi %stats_batch, {k(j * plane)} : index',
        '%stats_index = arith.addi %stats_base, %column : index',
        views.store('sums', '%stats_index', '%reciprocal'),
    ]
    columns = k(plane)
    root = e.root()
    loop = f"""      scf.for %row = %zero to %batches step %one {{
        scf.for %column = %zero to {columns} step %one {{
{G.indent(body, 10)}        }}
      }}
"""
    contract = buffer_contract([(g.batches * plane, False), (4 * g.batches * plane, True)], g.batches)
    return Stage(f'reciprocal{j}', G.function(f'reciprocal{j}', views, root, loop), contract,
                 [f's{j}', 'sums', ('scalar', 'batches')],
                 [('loop.map_output_folds_tiled', [len(root)], [g.batches, block, tiles(plane, block)],
                   ['static_launch'])])
