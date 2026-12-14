"""#17's restated moments order (#988, moments part): half-tile fragments instead of columns.

`workload.spec(17, moments_order='fragment')` (off by default) replaces the column moments stage with:
- `anchor` (exact, before the conv): the conv source restricted to position 0 of every row, so
  `anchor[b*OC + c]` is the sequential source chain `tg_source_chain s w x b c 0`: a word within the conv budget of
  `y[b, c, 0, 0]`, available before any conv tile runs (the fused store needs it);
- `moments` (exact): per row `g` and slot `j < slots`, the in-order fold of the positions of image `b = g / OC` in
  global half-tile `b*plane/64 + j` (kernelbench_l2_common/wgmma_moments_fold.py, analyses/numerics/
  WgmmaFoldFragments.v); positions outside the image are skipped by a select, so every slot folds 64 candidates;
- `stats` over the `slots` partials of each row with the anchor view as its shift (norms.stats(shift_view=True)).

The fused conv store (study/compiler_requests/gh200-l2-moments-fold) is to replace `conv` + `moments` and write the
same `s1`, `s2` words bit for bit.
"""
from __future__ import annotations

import re

from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as conv
from bench.kernelbench.l2.common import wgmma_moments_fold as F
from bench.kernelbench.l2.common.pipeline import Stage, buffer_contract

HALF = F.HALF


def anchor_source(flat, capacity=None) -> bytes:
    """The conv source over the NHWC and KRSC workspaces with one output position per row, stored at `anchor[r]`."""
    text = conv.source(flat).decode()
    length = f'%out_length = arith.constant {flat.out_plane} : index'
    output = f'memref<{flat.outputs}xf32>'
    if text.count(length) != 1 or text.count(output) != 2 or flat.outputs in (flat.inputs, flat.weights):
        raise ValueError('unexpected conv source form')
    capacity = flat.rows if capacity is None else capacity
    if not 0 < capacity <= flat.rows:
        raise ValueError('anchor capacity must fit the convolution rows')
    text = text.replace(length, '%out_length = arith.constant 1 : index').replace(output, f'memref<{capacity}xf32>')
    return re.sub(r'gpu\.func @\w+\(', 'gpu.func @anchor(', text, count=1).encode()


def anchor_stage(g, block, *, capacity=None):
    flat = nhwc.flattened(g)
    capacity = flat.rows if capacity is None else capacity
    views = [(flat.inputs, False), (flat.weights, False), (capacity, True)]
    site = conv.root_constants(flat)
    steps = [('loop.map_output_folds', [site], [capacity, block], [])]
    return Stage('anchor', anchor_source(flat, capacity), buffer_contract(views, capacity), ['nhwc', 'krsc', 'anchor',
                 ('scalar', 'rows')], steps)


def moments_source(name, *, rows, oc, plane, slots, inputs, compact_anchor=False) -> tuple[bytes, list, dict]:
    outputs = rows * slots
    anchors = oc if compact_anchor else rows
    anchor_index = '%channel' if compact_anchor else '%g'
    channel = '          %channel = arith.remui %g, %channels : index\n' if compact_anchor else ''
    root = [('zero', 'arith.constant 0 : index'), ('one', 'arith.constant 1 : index'),
            ('owners', f'arith.constant {slots} : index'), ('count', f'arith.constant {HALF} : index'),
            ('channels', f'arith.constant {oc} : index'), ('plane', f'arith.constant {plane} : index'),
            ('initial', 'arith.constant 0.0 : f32')]
    text = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}(%x: memref<{inputs}xf32>, %shift_k: memref<{anchors}xf32>, %s1: memref<{outputs}xf32>, %s2: memref<{outputs}xf32>, %groups: index) kernel {{
{"".join(f"      %{n} = {v}" + chr(10) for n, v in root)}      scf.for %g = %zero to %groups step %one {{
        %out_base = arith.muli %g, %owners : index
        %gbase = arith.muli %g, %plane : index
        %batch = arith.divui %g, %channels : index
        %image = arith.muli %batch, %plane : index
        %next = arith.addi %image, %plane : index
        %first = arith.divui %image, %count : index
        scf.for %j = %zero to %owners step %one {{
{channel}          %shift = memref.load %shift_k[{anchor_index}] : memref<{anchors}xf32>
          %tile = arith.addi %first, %j : index
          %start = arith.muli %tile, %count : index
          %u1, %u2 = scf.for %k = %zero to %count step %one iter_args(%a = %initial, %bb = %initial) -> (f32, f32) {{
            %q = arith.addi %start, %k : index
            %low = arith.cmpi uge, %q, %image : index
            %high = arith.cmpi ult, %q, %next : index
            %inside = arith.andi %low, %high : i1
            %p = arith.remui %q, %plane : index
            %index = arith.addi %gbase, %p : index
            %v = memref.load %x[%index] : memref<{inputs}xf32>
            %d = arith.subf %v, %shift : f32
            %sq = arith.mulf %d, %d : f32
            %a1 = arith.addf %a, %d : f32
            %b1 = arith.addf %bb, %sq : f32
            %a_next = arith.select %inside, %a1, %a : f32
            %b_next = arith.select %inside, %b1, %bb : f32
            scf.yield %a_next, %b_next : f32, f32
          }}
          %out_index = arith.addi %out_base, %j : index
          memref.store %u1, %s1[%out_index] : memref<{outputs}xf32>
          memref.store %u2, %s2[%out_index] : memref<{outputs}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    views = [(inputs, False), (anchors, False), (outputs, True), (outputs, True)]
    return text.encode(), views, {'map_site': [len(root)], 'owners': slots, 'outputs': outputs}


def moments_stage(g, slots, block, *, compact_anchor=False):
    source, views, info = moments_source('moments', rows=g.rows, oc=g.oc, plane=g.out_plane, slots=slots,
                                         inputs=g.outputs, compact_anchor=compact_anchor)
    steps = [('loop.map_output_folds_tiled', info['map_site'],
              [g.rows, block, (info['owners'] + block - 1) // block], ['static_launch'])]
    return Stage('moments', source, buffer_contract(views, g.rows), ['y', 'anchor', 's1', 's2', ('scalar', 'rows')],
                 steps), info



def anchor_addresses(flat, row):
    """The (weight, input) word addresses of the anchor chain of `row` (position 0), in term order; None terms
    (padded taps) are skipped, as the source's select keeps the carry."""
    b, oc = divmod(row, flat.oc)
    pairs = []
    for k in range(flat.terms):
        at = flat.input_coordinates(b, 0, 0, k)
        if at is not None:
            pairs.append((oc * flat.terms + k, at))
    return pairs


def anchor_reference(flat, rows, weight_word, input_word):
    """The anchor stage's words for `rows`, exactly: the source's FP32 FMA chain from +0 over TF32-rounded operands
    (`weight_word(i)`, `input_word(i)`: raw uint32 words at those addresses)."""
    from runtime.numerics import mma_tf32_contract as M
    out = []
    for row in rows:
        acc = 0
        for wi, xi in anchor_addresses(flat, row):
            acc = M.fp32_fma(M.tf32_rna_word(int(weight_word(wi))), M.tf32_rna_word(int(input_word(xi))), acc)
        out.append(acc)
    return out


# ---- The fused source (#988 moments, the kernel step): conv + fragment moments in one stage, one output view ----
#
# One output view `ym` of `ybase + 2*rows*slots` words: the conv words at [0, rows*plane) (`y`, NCHW as the plain conv
# writes them) and the partial pair of row r, slot j at ybase + 2*(r*slots + j) (+0: s1, +1: s2), ybase = rows*plane at
# capacity. Per row r and slot j the source folds the 64 candidates of half-tile b*plane/64 + j: each candidate
# computes the conv term fold at its position (q mod plane), stores it at y (a candidate outside the image stores
# the word of a position of the same row, which another candidate also stores: the final y words are the conv's),
# and the select keeps the carry for a candidate outside the image. This is the restated order of `moments_source`
# over the conv words, in one serial source.

def fused_layout(g, slots):
    ybase = g.rows * g.out_plane
    return ybase, ybase + 2 * g.rows * slots


def fused_source(g, slots, grid=132) -> bytes:
    """`grid`: the persistent grid of the wgmma request, named by the last root constant (`%grid_blocks`, unused by
    the source's semantics): the request's serial path maps no loop and runs the stage at the request's native
    dimensions (grid x 320 threads, the retained serial reference of the guarded phase store); the plan prints the
    kernel only when those dimensions are this grid and 320 threads (emit/WgmmaConvMomentsPlan.v, wcmm_launchb)."""
    flat = nhwc.flattened(g)
    ybase, total = fused_layout(g, slots)
    text = conv.source(flat).decode()
    signature = f'%output: memref<{flat.outputs}xf32>, %rows: index'
    if signature not in text or flat.outputs in (flat.inputs, flat.weights):
        raise ValueError('unexpected conv source signature')
    text = text.replace(signature, f'%anchor: memref<{flat.rows}xf32>, %output: memref<{total}xf32>, %rows: index')
    text = re.sub(r'gpu\.func @\w+\(', 'gpu.func @conv_moments(', text, count=1)
    head, rest = text.split('      scf.for %r = %zero to %rows step %one {\n', 1)
    head += (f'      %slots = arith.constant {slots} : index\n'
             f'      %fragment = arith.constant {HALF} : index\n'
             f'      %ybase = arith.constant {ybase} : index\n'
             '      %pair = arith.constant 2 : index\n'
             f'      %grid_blocks = arith.constant {grid} : index\n'
             '      scf.for %r = %zero to %rows step %one {\n')
    lines = rest.split('\n')
    setup = ['        %batch = arith.divui %r, %out_channels : index',
             '        %channel = arith.remui %r, %out_channels : index',
             '        %base = arith.muli %batch, %batch_stride : index',
             '        %weight_base = arith.muli %channel, %terms : index',
             '        %out_base = arith.muli %r, %out_length : index',
             '        scf.for %position = %zero to %out_length step %one {']
    if lines[:6] != setup:
        raise ValueError('unexpected conv row loop')
    i = 6
    term = []
    while not lines[i].startswith('          %out_index'):
        term.append('    ' + lines[i])
        i += 1
    store = f'          memref.store %sum, %output[%out_index] : memref<{flat.outputs}xf32>'
    if lines[i + 1] != store or lines[i + 2] != '        }' or lines[i + 3] != '      }':
        raise ValueError('unexpected conv store')
    rows_ty, out_ty = f'memref<{flat.rows}xf32>', f'memref<{total}xf32>'
    body = setup[:5] + [
        '        %image = arith.muli %batch, %out_length : index',
        '        %next_image = arith.addi %image, %out_length : index',
        '        %first = arith.divui %image, %fragment : index',
        '        %part_base = arith.muli %r, %slots : index',
        '        scf.for %j = %zero to %slots step %one {',
        '          %tile = arith.addi %first, %j : index',
        '          %start = arith.muli %tile, %fragment : index',
        '          %u1, %u2 = scf.for %k = %zero to %fragment step %one iter_args(%a = %zero_float, %bb = %zero_float) -> (f32, f32) {',
        '            %q = arith.addi %start, %k : index',
        '            %low = arith.cmpi uge, %q, %image : index',
        '            %high = arith.cmpi ult, %q, %next_image : index',
        '            %inside = arith.andi %low, %high : i1',
        '            %position = arith.remui %q, %out_length : index',
        *term,
        '            %out_index = arith.addi %out_base, %position : index',
        f'            memref.store %sum, %output[%out_index] : {out_ty}',
        f'            %shift = memref.load %anchor[%r] : {rows_ty}',
        '            %d = arith.subf %sum, %shift : f32',
        '            %sq = arith.mulf %d, %d : f32',
        '            %a1 = arith.addf %a, %d : f32',
        '            %b1 = arith.addf %bb, %sq : f32',
        '            %a_next = arith.select %inside, %a1, %a : f32',
        '            %b_next = arith.select %inside, %b1, %bb : f32',
        '            scf.yield %a_next, %b_next : f32, f32',
        '          }',
        '          %slot = arith.addi %part_base, %j : index',
        '          %slot2 = arith.muli %slot, %pair : index',
        '          %s1_index = arith.addi %ybase, %slot2 : index',
        '          %s2_index = arith.addi %s1_index, %one : index',
        f'          memref.store %u1, %output[%s1_index] : {out_ty}',
        f'          memref.store %u2, %output[%s2_index] : {out_ty}',
        '        }',
        '      }']
    return (head + '\n'.join(body + lines[i + 4:])).encode()


def fused_contract(g, slots):
    flat = nhwc.flattened(g)
    _, total = fused_layout(g, slots)
    return buffer_contract([(flat.inputs, False), (flat.weights, False), (flat.rows, False), (total, True)], flat.rows)


def combined_stats_source(name, *, groups, slots, elements, epsilon, ybase, total):
    """norms.stats (shift_view form, no running state) reading the pairs of the fused view: s1 of group g, slot j at
    ybase + 2*(g*slots + j), s2 at the next word."""
    from bench.kernelbench.l2.common import norms
    text, views, info = norms.stats(name, groups=groups, count=slots, elements=elements, epsilon=epsilon,
                                    inputs=total, partials=total, shift_view=True)
    text = text.decode()
    old_args = f'%t1: memref<{total}xf32>, %t2: memref<{total}xf32>'
    if old_args not in text:
        raise ValueError('unexpected stats signature')
    text = text.replace(old_args, f'%ym: memref<{total}xf32>')
    old = ('            %row_index = arith.addi %base, %column : index\n'
           '            %index = arith.addi %row_index, %slot : index\n'
           f'            %p1 = memref.load %t1[%index] : memref<{total}xf32>\n'
           '            %a_next = arith.addf %a, %p1 : f32\n'
           f'            %p2 = memref.load %t2[%index] : memref<{total}xf32>\n')
    new = ('            %row_index = arith.addi %base, %column : index\n'
           '            %index = arith.addi %row_index, %slot : index\n'
           '            %index2 = arith.muli %index, %pair : index\n'
           '            %first_word = arith.addi %ybase, %index2 : index\n'
           '            %second_word = arith.addi %first_word, %one : index\n'
           f'            %p1 = memref.load %ym[%first_word] : memref<{total}xf32>\n'
           '            %a_next = arith.addf %a, %p1 : f32\n'
           f'            %p2 = memref.load %ym[%second_word] : memref<{total}xf32>\n')
    if old not in text:
        raise ValueError('unexpected stats fold')
    text = text.replace(old, new)
    marker = '      %initial = arith.constant 0.0 : f32\n'
    text = text.replace(marker, f'      %pair = arith.constant 2 : index\n      %ybase = arith.constant {ybase} : index\n'
                        + marker, 1)
    views = [views[0], (total, False)] + views[3:]
    info = dict(info, map_site=[info['map_site'][0] + 2], fold_site=[info['fold_site'][0] + 2, *info['fold_site'][1:]])
    return text.encode(), views, info


def combined_output_stage(g, block, vector, total):
    """#17's out stage reading y from the fused view (`ym`, y at [0, rows*plane)), otherwise workload.output's."""
    from bench.kernelbench.l2.l2_conv_norm import workload as W
    stage = W.output(g, 17, block, vector)
    text = stage.source.decode()
    old = f'%y: memref<{g.outputs}xf32>'
    load = f'memref.load %y[%i] : memref<{g.outputs}xf32>'
    if text.count(old) != 1 or text.count(load) != 1:
        raise ValueError('unexpected out source')
    text = text.replace(old, f'%y: memref<{total}xf32>').replace(load, f'memref.load %y[%i] : memref<{total}xf32>')
    contract = buffer_contract([(total, False), (g.rows, False), (g.rows, False), (g.outputs, True)], g.outputs)
    return Stage('out', text.encode(), contract, ['ym'] + stage.bindings[1:], stage.steps)


def fused_stage(g, slots, *, word_fixture, grid=132):
    """The fused conv + fragment moments stage: exact on the word fixture (the modeled check of the source), else
    requested on the wgmma conv (contraction.tf32_wgmma [grid] [conv-premised|conv-pingpong])."""
    bindings = ['nhwc', 'krsc', 'anchor', 'ym', ('scalar', 'rows')]
    if word_fixture:
        return Stage('conv', fused_source(g, slots, grid), fused_contract(g, slots), bindings, [])
    from bench.kernelbench.l2.common import wgmma_conv as Wc
    # The declared producer of an input is the last exact stage that binds it (core/MixedSourcePipeline.v
    # pipeline_producer_checkb): the anchor stage (stage 2) binds the two workspaces it reads, so it is their declared
    # producer here, as it is the anchor's. The workspace words it hands on are the transposes'.
    return Stage('conv', fused_source(g, slots, grid), fused_contract(g, slots), bindings,
                 [(Wc.PASS, [], [grid], [Wc.premised_variant()])], marker=Wc.MARKER, policy=conv.POLICY,
                 producers=[{'stage': 2}, {'stage': 2}, {'stage': 2}, None, None])
