"""Batched / plain matrix-multiply family of the Level 3 sweep (extensions.py interface): `aten.bmm.default` and
`aten.mm.default` on FP32 views, with no bias (addmm stays in lower.py / plans.py).

FP32 semantics are the construction kernels': every output C[b, i, j] is a fold from +0 of `fma(A[b, i, k],
B[b, k, j], acc)` over k ascending. That is exactly the ordered GEMM template of kernelbench_gemm_layouts
(LayoutShape: row-major A with all batches' rows flattened, row-major or transposed B, batched B adding
(row / RB) * K*N), so the baseline is bitwise the construction ('ordered').

Accepted layouts (others raise lower.Unsupported, naming the view):
  A [B, M, K] (or [M, K]) contiguous;  B [B, K, N] contiguous (row-major) or with strides [K*N, 1, K] (each
  batch transposed: a materialized k^T read as B^T, or a Linear weight for mm);  C [B, M, N] contiguous.

Plans:
  {'kind': 'bmm_tiles', 'tile': [BM, BN, BK, WM, WN, LM, blocks]}  contraction.ordered_fp32_tiles  'ordered'
  {'kind': 'bmm_folds', 'block': B}                                  loop.map_output_folds over every output
                                                                     (rows of a batch smaller than any tile) 'ordered'
  {'kind': 'bmm_lanes', 'lanes': [R, C]} (+ 'unroll': U)             loop.map_output_folds_lanes [G, T, R, C]: blocks
                                       of R rows by C column lanes, one output fold per thread (G = ceil(M / R) row
                                       groups, T = ceil(N / C) column tiles); optionally loop.unroll_hint U on the
                                       fold first. The bmm_folds source and fold, unchanged: 'ordered' (#1376: the
                                       S = 2 attention QK^T of L3 #28/#32, N = 2, where a bmm_folds block of B
                                       threads keeps only N of them busy and walks its rows serially)
  {'kind': 'bmm_split', 'grid': G}     the split-TF32 (3xTF32) body, contraction.split_tf32_mma   'tf32'
  {'kind': 'bmm_single', 'grid': G}    the single-pass TF32 body, contraction.tf32_mma_gemm 'tf32'; batched when
                                       128 divides the rows of a batch and N >= 128 (batched_workload.Tf32BatchedB:
                                       the printed tile never crosses a batch)
  {'kind': 'bmm_rne', 'grid': G, 'k_unroll': 4, 'raster': 'column-first'}
                                       h100@v0 tf32 track only (#1426): the direct-RNE WGMMA placement of #1384
                                       (wgmma_rne): TN or NN (register-A) unbatched, or the batched NN form (B
                                       [B, K, N], per-batch rows), straight into the output; 'tf32'. The compiler
                                       decides admissibility (tile and alignment rules); refused builds are dropped
  {'kind': 'bmm_tn_rne', 'grid': G} (+ the RNE selectors, e.g. 'operand_stages': 6)
                                       h100@v0 tf32 track only (#1427, #31's attention P.V): a narrow-N NN product
                                       (N < 128, 128 % N = 0, A row-major) as the TN direct-RNE GEMM of its transpose,
                                       per batch C[b]^T = B[b]^T A[b]^T (tn_t_kernels); 'tf32'
  {'kind': 'bmm_tn_single', 'rows': R, 'slices': S, 'grid': G} (+ 'schedule', + 'reduce': [U, B] when S > 1)
                                       a100@v0 tf32 track only (#1523, #31's attention P.V): the same transposed
                                       product with the per-batch TN GEMM the single-pass TF32 contraction.tf32_mma_gemm,
                                       plain (S = 1) or as split-K partials and the bias-free ordered slice reduce; R
                                       stacked copies of B[b]^T (128, or 64 with 'small-64x64w2'); 'tf32'
"""
from __future__ import annotations

import math

import lower
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
from bench.kernelbench.l1.gemm.split_tf32.workload import SplitShape
from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape
from bench.kernelbench.l1.gemm.tf32_mma_gemm.batched_workload import Tf32BatchedB, batch_fits

FAMILY = 'bmm'
KINDS = {'bmm_tiles', 'bmm_folds', 'bmm_lanes', 'bmm_split', 'bmm_single', 'bmm_tf32_sub', 'bmm_rne', 'bmm_tn_rne', 'bmm_tn_single'}
TAIL_OPS: set = set()
OPS = ('aten.bmm.default', 'aten.mm.default')
TF32_POLICY = 'a100-tf32-mma/v1'
GRID_LIMIT = 65535
TILES = [(128, 128, 16, 32, 64, 4, 2), (64, 128, 8, 32, 64, 4, 2), (64, 64, 16, 32, 32, 4, 2),
         (128, 64, 16, 64, 32, 4, 2),
         # Narrow and short tiles (NetVLAD #46/#47: N = 48 columns, 32 rows per batch). The tile rules
         # (docs/ORDERED_TILE_GEMM.md) need TM = WM/LM and TN = WN*LM/32 to be multiples of 4: the 32-row tile
         # refused earlier, (32, 64, 16, 16, 32, 2, 1), has TN = 2, and is refused as unproved-premise for that
         # reason; these satisfy the rules and are admitted (probed on #46, compiler main-89913df0).
         (128, 48, 16, 32, 48, 8, 2), (64, 48, 8, 32, 48, 8, 1), (64, 48, 16, 32, 48, 8, 1),
         (32, 128, 16, 16, 64, 2, 1), (32, 128, 8, 32, 64, 4, 1), (32, 64, 16, 32, 32, 4, 1),
         (32, 32, 16, 32, 32, 4, 1)]
# Moves only, never a baseline (#1471): a BN = 16 tile for N = 16 (Mamba2 #48/#49 stage 20, bmm [32768, 64, 64] x
# [32768, 64, 16]: no tile of TILES fits N = 16, so the baseline is bmm_folds, 7.7 ms on the A100). TM = WM/LM = 4,
# TN = WN*LM/32 = 4 (docs/ORDERED_TILE_GEMM.md); the compiler decides admissibility. Kept out of TILES so the
# baseline of every stage (the first fitting tile of TILES) is unchanged.
MOVE_TILES = [(64, 16, 16, 32, 16, 8, 2)]
SINGLE_MIN = 128
# bmm_lanes (#1376): offered when N or M is below LANES_BELOW (a bmm_folds block then idles threads or blocks);
# threads per block, and fold unroll counts once a lane plan is chosen
LANES_BELOW = 128
LANE_THREADS = (32, 64, 128, 256)
LANE_UNROLL = (4, 8, 16)
SINGLE_K_LIMIT = 65536 if lower.TF32_PREMISE else 16384   # tm_free_kact_limit under the v2 premise


def matmul(node, values):
    op = node['op']
    a, b = (values[x['tensor']] for x in node['args'][:2])
    out = values[node['outputs']['tensor']]
    lower.require_f32(op, a, b, out)
    rank = 3 if op == 'aten.bmm.default' else 2
    if any(len(v['shape']) != rank for v in (a, b, out)):
        raise lower.Unsupported(op, 'rank')
    if rank == 2:
        a, b, out = ({**v, 'shape': [1] + list(v['shape']), 'stride': [0] + list(v['stride'])} for v in (a, b, out))
    batches, m, k = a['shape']
    n = b['shape'][2]
    if b['shape'][:2] != [batches, k] or out['shape'] != [batches, m, n]:
        raise lower.Unsupported(op, 'shapes')
    if min(batches, m, n, k) < 1:
        raise lower.Unsupported(op, 'empty dimension')

    def row_major(v, rows, cols):
        return v['stride'][1:] == [cols, 1] and (v['shape'][0] == 1 or v['stride'][0] == rows * cols)
    if not row_major(out, m, n):
        raise lower.Unsupported(op, f"output layout {out['shape']} {out['stride']}")
    # an operand in another layout (attention heads split off a projection: row pitch H*D, batch stride D) is first
    # packed into a row-major workspace by a copy (pack_kernel): the same words, so the product is unchanged
    pack = {}
    if not row_major(a, m, k):
        pack['a'] = {'shape': list(a['shape']), 'stride': list(a['stride'])}
    if row_major(b, k, n):
        b_transposed = False
    elif b['stride'][1:] == [1, k] and (batches == 1 or b['stride'][0] == k * n):
        b_transposed = True
    else:
        b_transposed = False
        pack['b'] = {'shape': list(b['shape']), 'stride': list(b['stride'])}
    for v in pack.values():
        if any(st < 0 for st in v['stride']):
            raise lower.Unsupported(op, f"operand strides {v['stride']}")
    if m * max(n, k) >= 2 ** 31:
        raise lower.Unsupported(op, 'more than 2^31 elements per batch')
    per_batch = batches * m * max(n, k) >= 2 ** 31       # #31: one launch per batch, each below 2^31 elements
    notes = {'op': op.split('.')[1], 'batches': batches, 'm': batches * m, 'n': n, 'k': k,
             'batch_rows': m if batches > 1 else 0, 'b_transposed': b_transposed}
    if pack:
        notes['pack'] = pack
    if per_batch:
        notes['per_batch'] = True
    buffers = {'a': (a['storage'], a['storage_offset']), 'b': (b['storage'], b['storage_offset']),
               'out': (out['storage'], out['storage_offset'])}
    info_ = make_info(notes, buffers)
    kernels_, _ = kernels(info_, baseline(info_), [], info_['out'])
    kernel = kernels_[-1]
    kernel.notes = dict(notes)
    kernel.bmm_buffers = buffers
    return kernel


LOWERINGS = {op: matmul for op in OPS}


def make_info(notes, buffers):
    return {'family': FAMILY, **notes, 'a': buffers['a'], 'b': buffers['b'], 'out': buffers['out'],
            'out_elements': notes['m'] * notes['n'], 'buffers': dict(buffers)}


def info(kernel):
    return make_info(dict(kernel.notes), kernel.bmm_buffers)


def shape_of(info, cls=LayoutShape):
    return cls(info['m'], info['n'], info['k'], 'l3_bmm', b_transposed=info['b_transposed'],
               batch_rows=info['batch_rows'])


def make_kernel(info, shape, source, steps, out, policy='exact'):
    sizes = shape.sizes
    m, n, k = info['m'], info['n'], info['k']
    return lower.Kernel(family=FAMILY, source=source, contract=shape.contract(), policy=policy,
                        witness=lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True)], [m, n, k]),
                        steps=steps, arguments=[('buffer', *info['a']), ('buffer', *info['b']), ('buffer', *out),
                                                ('integer', m), ('integer', n), ('integer', k)],
                        notes={x: info[x] for x in ('m', 'n', 'k', 'batch_rows', 'b_transposed')})


def pack_kernel(info, operand, workspace):
    """A row-major copy of `operand` ('a': [B, M, K], 'b': [B, K, N]) into `workspace` (lower.pointwise's clone:
    one flat loop over the packed words, each loaded at its strided address)."""
    view = info['pack'][operand]
    storage, offset = info[operand]
    shape = view['shape']
    values = {'__src': {'storage': storage, 'storage_offset': offset, 'shape': shape, 'stride': view['stride'],
                        'dtype': 'torch.float32'},
              '__dst': {'storage': workspace, 'storage_offset': 0, 'shape': shape,
                        'stride': [shape[1] * shape[2], shape[2], 1], 'dtype': 'torch.float32'}}
    node = {'op': 'aten.clone.default', 'args': [{'tensor': '__src'}], 'kwargs': {}, 'outputs': {'tensor': '__dst'}}
    kernel = lower.pointwise(node, values)
    kernel.family = 'bmm_pack'
    return kernel


def kernels(info, plan, tail, out):
    if tail:
        raise lower.Unsupported(OPS[0], 'fused tails')
    if plan['kind'] == 'bmm_tn_rne':
        if info.get('wgmma_rne_via_tf32'):
            return tn_single_kernels(info, {'kind': TN_SINGLE, 'rows': 128, 'slices': 1,
                                            'grid': int(plan.get('grid', 128))}, out)
        return tn_t_kernels(info, plan, out)
    if plan['kind'] == TN_SINGLE:
        return tn_single_kernels(info, plan, out)
    if info.get('pack'):
        packs, workspaces, packed = [], {}, dict(info)
        packed.pop('pack')
        for operand in sorted(info['pack']):
            shape = info['pack'][operand]['shape']
            name = f'ws:bmm-pack-{operand}:{math.prod(shape)}'
            packs.append(pack_kernel(info, operand, name))
            workspaces[name] = math.prod(shape)
            packed[operand] = (name, 0)
        result, more = kernels(packed, plan, tail, out)
        return packs + result, {**workspaces, **more}
    if info.get('per_batch'):
        batches, rows = info['batches'], info['m'] // info['batches']
        n, k = info['n'], info['k']
        result, workspaces = [], {}
        for q in range(batches):
            sub = dict(info, m=rows, batch_rows=0, batches=1, per_batch=False,
                       a=(info['a'][0], info['a'][1] + q * rows * k), b=(info['b'][0], info['b'][1] + q * k * n),
                       out=(out[0], out[1] + q * rows * n))
            part, ws = kernels(sub, plan, tail, sub['out'])
            result += part
            workspaces.update(ws)
        return result, workspaces
    kind = plan['kind']
    if kind == 'bmm_tiles':
        shape = shape_of(info)
        return [make_kernel(info, shape, shape.source(),
                            [('contraction.ordered_fp32_tiles', [], list(plan['tile']), [])], out)], {}
    if kind == 'bmm_folds':
        shape = shape_of(info)
        source = shape.source()
        site = lower.root_loop_site(source)
        grid = min(GRID_LIMIT, math.ceil(info['m'] * info['n'] / plan['block']))
        return [make_kernel(info, shape, source, [('loop.map_output_folds', [site], [grid, plan['block']], [])],
                            out)], {}
    if kind == 'bmm_lanes':
        shape = shape_of(info)
        source = shape.source()
        site = lower.root_loop_site(source)
        rows, columns = plan['lanes']
        tiles = math.ceil(info['n'] / columns)
        groups = max(1, min(GRID_LIMIT // tiles, math.ceil(info['m'] / rows)))
        steps = []
        if plan.get('unroll'):
            steps.append(('loop.unroll_hint', fold_site(source, site), [plan['unroll']], []))
        steps.append(('loop.map_output_folds_lanes', [site], [groups, tiles, rows, columns], []))
        return [make_kernel(info, shape, source, steps, out)], {}
    if kind == 'bmm_split':
        shape = shape_of(info, SplitShape)
        return [make_kernel(info, shape, shape.source(), [('contraction.split_tf32_mma', [], [plan['grid']], [])],
                            out, TF32_POLICY)], {}
    if kind == 'bmm_single':
        if info['batch_rows'] and not batch_fits(info['batch_rows'], info['n'], per_batch_rows=True):
            raise lower.Unsupported(OPS[0], 'single-pass TF32 batches need 128 | rows per batch and N >= 128')
        shape = shape_of(info, Tf32BatchedB if info['batch_rows'] else Tf32Shape)
        return [make_kernel(info, shape, shape.source(), [('contraction.tf32_mma_gemm', [], [plan['grid']], [])],
                            out, TF32_POLICY)], {}
    if kind == 'bmm_tf32_sub':
        if not tf32_mma_bmm_admits(info):
            raise lower.Unsupported(OPS[0], 'contraction.tf32_mma_bmm does not admit this BMM shape')
        return [tf32_mma_bmm_kernel(info, plan, out)], {}
    if kind == 'bmm_rne':
        import wgmma_rne
        layout = 'tn' if info['b_transposed'] else 'nn'
        if not wgmma_rne.plans_for(info['m'], info['n'], info['k'], layout, info['batch_rows']):
            raise lower.Unsupported(OPS[0], f'no direct-RNE WGMMA placement for {layout} batch rows {info["batch_rows"]}')
        rne = {key: plan[key] for key in ('grid', 'k_unroll', 'raster') if key in plan}
        return [wgmma_rne.gemm_kernel(info['m'], info['n'], info['k'], layout, info['a'], info['b'], out, rne,
                                      batch_rows=info['batch_rows'], family=FAMILY)], {}
    raise ValueError(kind)


def tf32_mma_bmm_admits(info, *, premised: bool = False):
    """Whether `contraction.tf32_mma_bmm` (single-pass TF32 MMA, guarded or premised) admits this BMM/GEMM."""
    fam = info.get('family')
    if fam not in (FAMILY, 'gemm') or info.get('per_batch') or info.get('a_transposed') or info.get('a_pitch'):
        return False
    if fam == 'gemm' and (info.get('bias') is not None or (int(info.get('m') or 0) >= 64 and int(info.get('n') or 0) >= 64)):
        return False
    batches = int(info.get('batches') or 1)
    m = int(info.get('batch_rows') or info.get('m') or 0)
    n = int(info.get('n') or 0)
    k = int(info.get('k') or 0)
    k_limit = 65536 if premised else 16384
    if batches < 1 or m < 16 or n < 16 or k < 16 or k > k_limit:
        return False
    if batches * m * max(n, k) >= 2 ** 31 or batches * k * n >= 2 ** 31:
        return False
    return True


def tf32_mma_bmm_kernel(info, plan, out):
    """Emit the 3-loop FP32 FMA batched product template recognized by `contraction.tf32_mma_bmm`."""
    batches = int(info.get('batches') or 1)
    m = int(info.get('batch_rows') or info.get('m'))
    n = int(info['n'])
    k = int(info['k'])
    bt = bool(info.get('b_transposed'))
    sa, sb, sc = m * k, k * n, m * n
    ea, eb, ec = batches * sa, batches * sb, batches * sc
    ta, tb, tc = f'memref<{ea}xf32>', f'memref<{eb}xf32>', f'memref<{ec}xf32>'
    consts = [
        ('%zero = arith.constant 0 : index'),
        ('%one = arith.constant 1 : index'),
        (f'%batches = arith.constant {batches} : index'),
        (f'%N = arith.constant {n} : index'),
        (f'%K = arith.constant {k} : index'),
        (f'%MN = arith.constant {m * n} : index'),
        (f'%P = arith.constant {k} : index'),
        (f'%Q = arith.constant {k} : index'),
        (f'%SA = arith.constant {sa} : index'),
        (f'%SB = arith.constant {sb} : index'),
        (f'%SC = arith.constant {sc} : index'),
        ('%init = arith.constant 0.0 : f32'),
    ]
    b_idx = (
        ['      %nq = arith.muli %n, %Q : index', '      %b_in = arith.addi %nq, %k : index']
        if bt else
        ['      %kn = arith.muli %k, %N : index', '      %b_in = arith.addi %kn, %n : index']
    )
    lines = [
        'module {',
        f'  func.func @l3_bmm_sub(%A: {ta}, %B: {tb}, %C: {tc}) {{',
        *(f'    {c}' for c in consts),
        '    scf.for %b = %zero to %batches step %one {',
        '      %a_batch = arith.muli %b, %SA : index',
        '      %c_batch = arith.muli %b, %SC : index',
        '      %b_batch = arith.muli %b, %SB : index',
        '      scf.for %mn = %zero to %MN step %one {',
        '        %m = arith.divui %mn, %N : index',
        '        %n = arith.remui %mn, %N : index',
        '        %dot = scf.for %k = %zero to %K step %one iter_args(%acc = %init) -> (f32) {',
        '          %mp = arith.muli %m, %P : index',
        '          %a_in = arith.addi %mp, %k : index',
        '          %a_at = arith.addi %a_batch, %a_in : index',
        *(f'    {l}' for l in b_idx),
        '          %b_at = arith.addi %b_batch, %b_in : index',
        f'          %x = memref.load %A[%a_at] : {ta}',
        f'          %y = memref.load %B[%b_at] : {tb}',
        '          %next = math.fma %x, %y, %acc : f32',
        '          scf.yield %next : f32',
        '        }',
        '        %c_at = arith.addi %c_batch, %mn : index',
        f'        memref.store %dot, %C[%c_at] : {tc}',
        '      }',
        '    }',
        '    return',
        '  }',
        '}',
    ]
    source = ('\n'.join(lines) + '\n').encode('ascii')
    contract = {
        'schema': 'kcert.source-contract/v1',
        'buffers': [
            {'argument': 0, 'readable': True, 'writable': False, 'alignment': 16},
            {'argument': 1, 'readable': True, 'writable': False, 'alignment': 16},
            {'argument': 2, 'readable': False, 'writable': True, 'alignment': 16},
        ],
        'scalars': [],
        'separations': [[0, 2], [1, 2]],
    }
    variant = str(plan.get('variant', 'guarded'))
    if variant == 'premised':
        contract['schema'] = 'kcert.source-contract/v2'
        contract['values'] = [
            {'argument': 0, 'kind': 'finite-magnitude', 'format': 'f32', 'magnitude_below_power': lower.TF32_PREMISE_POWER},
            {'argument': 1, 'kind': 'finite-magnitude', 'format': 'f32', 'magnitude_below_power': lower.TF32_PREMISE_POWER},
            {'argument': 0, 'kind': 'no-subnormal', 'format': 'f32'},
            {'argument': 1, 'kind': 'no-subnormal', 'format': 'f32'},
        ]
    sub_params = {
        'variant': variant,
        'schedule': str(plan.get('schedule', 'auto')),
    }
    if plan.get('grid') is not None:
        sub_params['grid'] = int(plan['grid'])
    return lower.Kernel(
        family=FAMILY,
        source=source,
        contract=contract,
        policy=TF32_POLICY,
        witness=lower.witness([(ea, False), (eb, False), (ec, True)], []),
        steps=[],
        arguments=[('buffer', *info['a']), ('buffer', *info['b']), ('buffer', *out)],
        notes={
            **{x: info.get(x) for x in ('m', 'n', 'k', 'batch_rows', 'b_transposed')},
            'tf32_mma_bmm': sub_params,
        },
    )


def fold_site(source, root):
    """[root, j, 0]: the ordered k fold of the layout GEMM source, the first operation of the column loop, which
    follows the row loop's j setup operations (2 unbatched, 4 batched)."""
    text = source.decode() if isinstance(source, bytes) else source
    j = 0
    for line in text.split('scf.for %row', 1)[1].splitlines()[1:]:
        op = line.strip()
        if op.startswith('scf.for %column'):
            return [root, j, 0]
        if op.startswith('%'):
            j += 1
    raise ValueError('no column loop')


# #1427 (#31's second attention bmm, P.V: P [8, 16384, 16384] . V [8, 16384, 32]): the register-A NN placement needs
# the output columns in whole 256-row clusters (N = 32 is refused), and bmm_split / bmm_single refuse N = 32 as well.
# The transposed product is a TN GEMM the placement serves at the narrow M = 128 tile: per batch
#   C[b]^T [N, M] = B[b]^T [N, K] . A[b]^T,   i.e. TN with x = B[b]^T (K-contiguous rows) and the weight = A[b] [M, K]
# (A's rows are K-contiguous: P itself, read once, as the TN weight stream). The x side is padded to the tile's
# 128 rows with 128 / N stacked copies of B[b]^T (so every word the GEMM reads is a defined, premised operand word);
# the copies' output rows are computed and discarded. Three launches kinds, in order:
#   pack       X' [B, 128, K]: X'[b, r, k] = B[b, k, r mod N] (one strided clone, the copy index of dimension
#              r div N has stride 0);
#   gemm       per batch, the direct-RNE TN placement wgmma_rne.gemm_kernel(128, M, K, 'tn') into C' [B, 128, M];
#   transpose  C[b, i, j] = C'[b, j, i] for j < N (one strided clone into the output).
# Every output word is C'[b, j, i], the placement's TF32 RNE product chain of row j of B[b]^T and row i of A[b]: the
# words of an NN product C[b] = A[b] B[b] with TF32 operands ('tf32').
TN_T_ROWS = 128


def tn_t_fits(info, stacked=TN_T_ROWS):
    rows = info['batch_rows'] or info['m']
    return (not info['b_transposed'] and 'a' not in info.get('pack', {}) and info['n'] < stacked
            and stacked % info['n'] == 0 and rows * info['k'] < 2 ** 31)


def clone_kernel(src, src_view, dst, shape):
    """lower.pointwise's clone: dst (contiguous `shape`) = the strided view src_view = {'shape', 'stride'} of the
    storage/offset src."""
    stride, pitch = [], 1
    for size in reversed(shape):
        stride.insert(0, pitch)
        pitch *= size
    values = {'__src': {'storage': src[0], 'storage_offset': src[1], 'shape': list(src_view['shape']),
                        'stride': list(src_view['stride']), 'dtype': 'torch.float32'},
              '__dst': {'storage': dst[0], 'storage_offset': dst[1], 'shape': list(shape), 'stride': stride,
                        'dtype': 'torch.float32'}}
    node = {'op': 'aten.clone.default', 'args': [{'tensor': '__src'}], 'kwargs': {}, 'outputs': {'tensor': '__dst'}}
    kernel = lower.pointwise(node, values)
    kernel.family = 'bmm_pack'
    return kernel


def tn_t_kernels(info, plan, out):
    import wgmma_rne
    if not tn_t_fits(info):
        raise lower.Unsupported(OPS[0], 'transposed TN: needs NN, A row-major, N < 128 dividing 128')
    batches = info['batches']
    rows, n, k = info['batch_rows'] or info['m'], info['n'], info['k']
    copies = TN_T_ROWS // n
    view = info.get('pack', {}).get('b') or {'shape': [batches, k, n], 'stride': [k * n, n, 1]}
    (s0, s1, s2) = view['stride'] if batches > 1 else (0, *view['stride'][1:])
    xs = f'ws:bmm-tn-x:{batches * TN_T_ROWS * k}'
    cs = f'ws:bmm-tn-c:{batches * TN_T_ROWS * rows}'
    pack = clone_kernel(info['b'], {'shape': [batches, copies, n, k], 'stride': [s0, 0, s2, s1]}, (xs, 0),
                        [batches, copies, n, k])
    rne = {key: plan[key] for key in ('grid',) + wgmma_rne.SELECTOR_KEYS if key in plan}
    gemms = [wgmma_rne.gemm_kernel(TN_T_ROWS, rows, k, 'tn', (xs, q * TN_T_ROWS * k),
                                   (info['a'][0], info['a'][1] + q * rows * k), (cs, q * TN_T_ROWS * rows), rne,
                                   family=FAMILY, notes={'tn_t': [batches, rows, n, k], 'batch': q})
             for q in range(batches)]
    back = clone_kernel((cs, 0), {'shape': [batches, rows, n], 'stride': [TN_T_ROWS * rows, 1, rows]}, out,
                        [batches, rows, n])
    return [pack, *gemms, back], {xs: batches * TN_T_ROWS * k, cs: batches * TN_T_ROWS * rows}


def tn_t_moves(info, plan):
    """h100@v0 only (#1427): the transposed TN placement at the TN selector sets of its (128, M, K) GEMM (the
    six-stage ring where wgmma_rne offers it), each set a start at the first grid, then its grid and selector moves."""
    import wgmma_rne
    if not tn_t_fits(info):
        return []
    offered = wgmma_rne.plans_for(TN_T_ROWS, info['batch_rows'] or info['m'], info['k'], 'tn')
    if not offered:
        return []
    if plan['kind'] != 'bmm_tn_rne':
        return [{'kind': 'bmm_tn_rne', **p} for p in wgmma_rne.starts(offered)]
    return wgmma_rne.plan_moves(plan, offered, 'bmm_tn_rne')


# #1523 (A100 #31's P.V; the a100@v0 analogue of bmm_tn_rne): the same transposed product, with the per-batch TN GEMM
# the single-pass TF32 GEMM contraction.tf32_mma_gemm (#834; at #31 it is #1's 128 x 16384 x 16384 TN layer shape):
#   pack       X' [B, R, K]: X'[b, r, k] = B[b, k, r mod N] (tn_t_kernels' strided clone, R stacked rows);
#   gemm       per batch, C'[b] [R, M] = X'[b] . A[b]^T: S = 1 the plain kernel (Tf32Shape, straight into C'), or
#              S > 1 the split-K partials (Tf32SplitK) into a workspace, then the bias-free S-slice reduce
#              (splitk.LinearSplit, tail ()) into C'[b];
#   transpose  C[b, i, j] = C'[b, j, i] for j < N.
# R is 128 (the default 128 x 128 tile; tile-setup at S > 1 and K >= 16384, as #1's records), or 64 with the small
# tile (small-64x64w2, #1472 S2: half the stacked copies). Every output word is C'[b, j, i]: the single-pass chain of
# rna(A[b, i, k]) * rna(B[b, k, j]) over k ascending (per slice, then the ordered slice sum from +0), the products of an
# NN bmm with TF32 operands ('tf32'); at S = 1 the chain of a bmm_single NN product.
TN_SINGLE = 'bmm_tn_single'
TN_SINGLE_SLICES = (1, 2, 4, 8)
SMALL64 = 'small-64x64w2'
TN_SINGLE_SCHEDULES = (None, 'tile-setup', SMALL64)


def tn_single_valid(info, stacked, slices, schedule):
    k = info['k']
    if not tn_t_fits(info, stacked) or k % slices or k // slices > SINGLE_K_LIMIT:
        return False
    if schedule == SMALL64:
        return stacked == 64
    if stacked != 128:
        return False
    return schedule is None or (schedule == 'tile-setup' and slices > 1 and k >= 16384)


def tn_single_grids(stacked, columns, slices, schedule):
    bm = bn = 64 if schedule == SMALL64 else 128
    tiles = slices * math.ceil(stacked / bm) * math.ceil(columns / bn)
    return sorted({min(GRID_LIMIT, tiles)} | {g for g in (108, 216, 432, 864) if g < tiles})


def tn_single_plan(stacked, slices, schedule, columns, reduce=None):
    plan = {'kind': TN_SINGLE, 'rows': stacked, 'slices': slices,
            'grid': tn_single_grids(stacked, columns, slices, schedule)[-1]}
    if schedule:
        plan['schedule'] = schedule
    if slices > 1:
        plan['reduce'] = list(reduce) if reduce else [min(4, slices), 256]
    return plan


def tn_single_moves(info, plan):
    """a100@v0 only (#1523): starts at R = 128 S = 1, R = 128 S = 4 tile-setup and R = 64 S = 1 small-64x64w2 (each at
    its largest grid); from a bmm_tn_single plan its grids, one slices or schedule change, and the reduce's moves."""
    from bench.common import target as bench_target
    if bench_target.PROFILE != 'a100@v0' or not tn_t_fits(info, 64):
        return []
    columns = info['batch_rows'] or info['m']
    if plan['kind'] != TN_SINGLE:
        return [tn_single_plan(r, s, sc, columns) for r, s, sc in ((128, 1, None), (128, 4, 'tile-setup'), (64, 1, SMALL64))
                if tn_single_valid(info, r, s, sc)]
    stacked, slices, schedule = plan['rows'], plan['slices'], plan.get('schedule')
    result = [dict(plan, grid=g) for g in tn_single_grids(stacked, columns, slices, schedule) if g != plan['grid']]
    unroll, block = plan.get('reduce', [4, 256])
    for sc in TN_SINGLE_SCHEDULES:
        for s in TN_SINGLE_SLICES:
            r = 64 if sc == SMALL64 else 128
            if ((s != slices) + (sc != schedule) == 1 and tn_single_valid(info, r, s, sc)):
                result.append(tn_single_plan(r, s, sc, columns, [min(unroll, s), block] if s > 1 else None))
    if slices > 1:
        result += [dict(plan, reduce=[u, block]) for u in (1, 2, 4, 8) if u != unroll and u <= slices]
        result += [dict(plan, reduce=[unroll, b]) for b in (128, 256, 512, 1024) if b != block]
    return result


def tn_single_kernels(info, plan, out):
    import splitk
    from bench.kernelbench.l1.gemm.tf32_mma_gemm.splitk_workload import Tf32SplitK
    stacked, slices, schedule = plan['rows'], plan['slices'], plan.get('schedule')
    if not tn_single_valid(info, stacked, slices, schedule):
        raise lower.Unsupported(OPS[0], f'transposed TN single-pass: rows {stacked}, S = {slices}, schedule {schedule!r}')
    batches = info['batches']
    columns, n, k = info['batch_rows'] or info['m'], info['n'], info['k']
    copies = stacked // n
    view = info.get('pack', {}).get('b') or {'shape': [batches, k, n], 'stride': [k * n, n, 1]}
    (s0, s1, s2) = view['stride'] if batches > 1 else (0, *view['stride'][1:])
    xs = f'ws:bmm-tns-x:{batches * stacked * k}'
    cs = f'ws:bmm-tns-c:{batches * stacked * columns}'
    pack = clone_kernel(info['b'], {'shape': [batches, copies, n, k], 'stride': [s0, 0, s2, s1]}, (xs, 0),
                        [batches, copies, n, k])
    s = splitk.LinearSplit(stacked, columns, k, slices, body='single', tail=())
    w = s.words
    ws = f'ws:bmm-tns-w:{s.rows * s.n}'
    shape = Tf32Shape(s.m, s.n, s.k, 'split_partials', b_transposed=True) if slices == 1 else Tf32SplitK(s.m, s.n, s.k, slices)
    source, contract = shape.source(), shape.contract()
    result, workspaces = [pack], {xs: batches * stacked * k, cs: batches * stacked * columns}
    for q in range(batches):
        c = (cs, q * stacked * columns)
        target = c if slices == 1 else (ws, 0)
        result.append(lower.Kernel(
            family=FAMILY, source=source, contract=contract, policy=TF32_POLICY,
            witness=lower.witness([(4 * w['a'], False), (4 * w['b'], False), (4 * w['w'], True)], [s.rows, s.n, s.ks]),
            steps=[('contraction.tf32_mma_gemm', [], [plan['grid']], [schedule] if schedule else [])],
            arguments=[('buffer', xs, q * stacked * k), ('buffer', info['a'][0], info['a'][1] + q * columns * k),
                       ('buffer', *target), ('integer', s.rows), ('integer', s.n), ('integer', s.ks)],
            notes={'tn_single': [batches, columns, n, k], 'batch': q, 'rows': stacked, 'slices': slices}))
        if slices > 1:
            unroll, block = plan['reduce']
            row = 7                               # the reduce source's row loop (as plans.py's gemm_splitk)
            steps = []
            if unroll > 1:
                steps += [('index.narrow_readonly', [row, 1, 0], [32], []), ('loop.unroll_hint', [row, 1, 0], [unroll], [])]
            steps.append(('loop.map_output_folds', [row], [math.ceil(s.m * s.n / block), block], []))
            result.append(lower.Kernel(
                family='bmm_reduce', source=s.reduce_source(), contract=s.reduce_contract(),
                witness=lower.witness([(4 * w['w'], False), (4 * w['c'], True)], [s.m]), steps=steps,
                arguments=[('buffer', ws, 0), ('buffer', *c), ('integer', s.m)],
                notes={'m': s.m, 'n': s.n, 'slices': slices, 'tail': []}))
            workspaces[ws] = s.rows * s.n
    back = clone_kernel((cs, 0), {'shape': [batches, columns, n], 'stride': [stacked * columns, 1, columns]}, out,
                        [batches, columns, n])
    return result + [back], workspaces


def lane_shapes(info):
    """[R, C] lane blocks for bmm_lanes: C column lanes (all N columns when N <= 32 or 64, else 32 or 64 with
    column tiles), R = threads / C rows, at most the M rows."""
    m, n = info['m'], info['n']
    result = []
    for columns in sorted({min(n, 32), min(n, 64)}):
        for threads in LANE_THREADS:
            rows = threads // columns
            if rows >= 1 and rows * columns <= 1024 and (rows <= m or rows == 1) and [rows, columns] not in result:
                result.append([rows, columns])
    return result


def tile_fits(info, tile):
    rows = info['batch_rows'] or info['m']
    return tile[0] <= info['m'] and tile[1] <= info['n'] and (not info['batch_rows'] or rows % tile[0] == 0)


def baseline(info):
    for tile in TILES:
        if tile_fits(info, tile):
            return {'kind': 'bmm_tiles', 'tile': list(tile)}
    return {'kind': 'bmm_folds', 'block': 128}


def numerics(plan):
    return 'tf32' if plan['kind'] in ('bmm_split', 'bmm_single', 'bmm_rne', 'bmm_tn_rne', TN_SINGLE) else 'ordered'


def grids(info):
    tiles = math.ceil(info['m'] / 128) * math.ceil(info['n'] / 128)
    return sorted({min(GRID_LIMIT, tiles)} | {g for g in (108, 216, 432, 864) if g < tiles})


def moves(info, plan, tf32):
    result = [{'kind': 'bmm_tiles', 'tile': list(t)} for t in TILES + MOVE_TILES
              if tile_fits(info, t) and plan != {'kind': 'bmm_tiles', 'tile': list(t)}]
    result += [{'kind': 'bmm_folds', 'block': b} for b in (64, 128, 256) if plan != {'kind': 'bmm_folds', 'block': b}]
    if min(info['m'], info['n']) < LANES_BELOW:
        if plan['kind'] == 'bmm_lanes':
            unroll = plan.get('unroll')
            result += [{'kind': 'bmm_lanes', 'lanes': lanes, **({'unroll': unroll} if unroll else {})}
                       for lanes in lane_shapes(info) if lanes != plan['lanes']]
            result += [dict(plan, unroll=u) for u in LANE_UNROLL if u != unroll and u <= info['k']]
            if unroll:
                result.append({'kind': 'bmm_lanes', 'lanes': plan['lanes']})
        else:
            result += [{'kind': 'bmm_lanes', 'lanes': lanes} for lanes in lane_shapes(info)]
    if tf32:
        rows = info['batch_rows'] or info['m']
        if not info['batch_rows'] or rows % 64 == 0:
            result += [{'kind': 'bmm_split', 'grid': g} for g in grids(info)]
        if (info['m'] >= SINGLE_MIN and info['n'] >= SINGLE_MIN and info['k'] <= SINGLE_K_LIMIT
                and (not info['batch_rows'] or batch_fits(info['batch_rows'], info['n'], per_batch_rows=True))):
            result += [{'kind': 'bmm_single', 'grid': g} for g in grids(info)]
        result += rne_moves(info, plan)
        result += tn_t_moves(info, plan)
        result += tn_single_moves(info, plan)
    return [p for p in result if p != plan]


def rne_moves(info, plan):
    """h100@v0 only (#1426): the direct-RNE WGMMA placement at its measured selectors, then its grid moves."""
    import wgmma_rne
    layout = 'tn' if info['b_transposed'] else 'nn'
    offered = wgmma_rne.plans_for(info['m'], info['n'], info['k'], layout, info['batch_rows'])
    if not offered:
        return []
    if plan['kind'] != 'bmm_rne':
        return [{'kind': 'bmm_rne', **p} for p in wgmma_rne.starts(offered)]
    return wgmma_rne.plan_moves(plan, offered, 'bmm_rne')
