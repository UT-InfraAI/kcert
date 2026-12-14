"""Search states of the Level 3 beam (DESIGN.md, "Beam search").

A *configuration* covers a model's stages in order with *groups*. A group is an anchor stage plus the
elementwise stages fused after it (its *tail*), with a *plan*: how the group is lowered and scheduled.
Plans are JSON-able dicts:

  {'kind': 'gemm_tiles', 'tile': [BM, BN, BK, WM, WN, LM, blocks]}            ordered FP32 GEMM, bias + tail epilogue
  {'kind': 'gemm_splitk', 'body': 'fma' | 'split' | 'single', 'slices': S,
   'partials': [BM, ...] (fma) | [grid] (split, single), 'reduce': [unroll, block],
   'schedule': 'tail-128x128' | 'steady-peel' | 'tile-setup' | 'wide-128x256' | 'small-64x64w2'
               (optional, single only)}
                                                                              partials + exact ordered reduce with tail;
                                                                              'single': the single-pass TF32 GEMM
                                                                              contraction.tf32_mma_gemm (#834); S > 1
                                                                              slices are its batched-A partials; S = 1
                                                                              is one kernel with the reduce tail fused
                                                                              (contraction.tf32_mma_gemm_epilogue),
                                                                              bitwise equal to partials + reduce;
                                                                              'small-64x64w2' (#1472 S2, S = 1 only):
                                                                              the plain 64 x 64 kernel into a [M, N]
                                                                              workspace, then the S = 1 reduce (the
                                                                              epilogue pass stays 128 x 128)
  {'kind': 'gemm_splitk_t', 'slices': S, 'partials': [BM, ...]}              split-K of C^T = W A^T (skinny M):
                                                                              FMA partials, transposed ordered reduce
  {'kind': 'gemm_stagger', 'tile': [128, 128, 8, 64, 64, 4, 2], 'block': B}  h100@v0 only (hopper_fp32, #1425): the
                                                                              unbatched TN stagger-K8 ordered GEMM
                                                                              into a workspace, then the S = 1 ordered
                                                                              reduce with the bias and tail
  {'kind': 'gemm_warp', 'lanes': L, 'warps': W}                              M <= 8 rows and a Linear weight: the
                                                                              GEMV in the merged loop.warp_fold_tree
                                                                              form (gemv_warp.py, #1472), one warp per
                                                                              output, bias and tail fused; K a
                                                                              multiple of 32 L; a move only. With
                                                                              'classifier': True (#1519, on unless
                                                                              KCERT_GEMV_CLASSIFIER=0) M <= 16 on the
                                                                              stages gemv_warp.classifier_stages marks
  {'kind': 'elementwise', 'block': B, 'grid': G}                           one parallel loop; a tail of further
                                                                              elementwise ops is one fused loop
                                                                              (lower.fused_pointwise)
  {'kind': 'inline', 'plans': [plan per stage], 'producers': [stages]}      a run of stages, each with its own plan,
                                                                              whose producers' flat kernels are
                                                                              inlined into their consumers, each link
                                                                              checked (fusion_inline, #1419; opt-in
                                                                              KCERT_L3_INLINE=1); lowered by the engine

`kernels(stage, plan, tail, out)` turns a group into `lower.Kernel`s whose arguments name record storages or
the group's workspace. `numerics(plan)` classifies a plan:

  'ordered'   the construction kernel's FP32 operations in its order: the output is bit-identical to the
              strict baseline (checked bitwise);
  'reordered' strict FP32 operations in another order (split-K FMA chains joined left to right; the warp GEMV's
              32 lane folds and tree);
  'tf32'      a declared a100-tf32-mma/v1 budget stage (3xTF32 or single-pass TF32 partials).
"""
from __future__ import annotations

import copy
import json
from dataclasses import dataclass
import math

import extensions
import gemv_warp
import hopper_fp32
import lower
import splitk
from bench.kernelbench.l1.gemm.gemm_epilogue.workload import EpilogueShape, PASS as GEMM_EPILOGUE_PASS
from bench.kernelbench.l1.gemm.tf32_wgmma.workload import Tf32Shape
from bench.kernelbench.l1.gemm.tf32_mma_gemm.splitk_workload import Tf32SplitK
from bench.kernelbench.l1.gemm.tf32_mma_gemm.epilogue_workload import Tf32EpilogueShape, PASS as SINGLE_EPILOGUE_PASS

TF32_POLICY = 'a100-tf32-mma/v1'
TILES = [(64, 64, 16, 32, 32, 4, 1), (64, 64, 16, 32, 32, 4, 2), (64, 64, 32, 32, 32, 4, 1), (64, 64, 8, 32, 32, 4, 1),
         (64, 32, 16, 32, 32, 4, 1), (32, 64, 8, 16, 32, 4, 1), (32, 32, 16, 32, 32, 4, 1), (64, 128, 16, 32, 64, 4, 1),
         (128, 64, 16, 32, 32, 4, 2), (32, 128, 16, 32, 64, 4, 1), (128, 128, 16, 32, 64, 4, 2),
         (128, 128, 16, 32, 64, 4, 1),
         # skinny M (a batch of 8-15 rows): unbatched tiles only need BM <= M
         (8, 64, 8, 8, 64, 2, 1), (8, 128, 8, 8, 128, 2, 1)]
# Partials tiles of the transposed split-K (C^T = W A^T): rows are the N output features, columns the M batch rows,
# so BN <= M. Admitted for M = 10 (VGG16's classifier).
T_TILES = [(128, 8, 8, 128, 8, 32, 1), (64, 8, 16, 64, 8, 16, 1), (128, 4, 16, 128, 4, 32, 1)]
SLICES = (2, 4, 8, 16, 32)
SPLIT_GRIDS = (108, 216, 432, 864)
REDUCE_UNROLL = (1, 2, 4, 8, 16)
BLOCKS = (128, 256, 512, 1024)
SPLIT_K_LIMIT = 10240                   # sg_kact_limit: the longest split-TF32 chain
# contraction.tf32_mma_gemm (#834): row-major A, at least 128 rows and columns, K <= 65536 per chain under the
# v2 input-range premise (16384 for the guarded kernel without it); persistent
# grids of 128-thread blocks, one 128 x 128 tile per block and step. S > 1 slices are a batched A (one batch per
# slice), whose 128-row tiles must not cross a slice: 128 divides M.
SINGLE_K_LIMIT = 65536 if lower.TF32_PREMISE else 16384   # tm_free_kact_limit under the v2 premise
SINGLE_MIN = 128


def single_ok(m, n, k, slices=1):
    return (m >= SINGLE_MIN and n >= SINGLE_MIN and k % slices == 0 and k // slices <= SINGLE_K_LIMIT and
            (slices == 1 or m % SINGLE_MIN == 0))


def single_slices(m, n, k):
    return [q for q in (1,) + SLICES if single_ok(m, n, k, q)]


def single_schedules(info, slices):
    """Offer measured schedule families only on the applicable TN geometries."""
    m, n, k = info['m'], info['n'], info['k']
    if not info['b_transposed'] or not single_ok(m, n, k, slices):
        return ()
    # 'small-64x64w2' (#1472 S2): 64 x 64 tiles where the 128 x 128 tile leaves most of the A100's 108
    # multiprocessors idle (L3 #28's 394-row projections: 16 tiles at N = 512); the plain kernel + the S = 1 reduce
    small = (SMALL,) if slices == 1 and small_ok(m, n) else ()
    if slices > 1 and k >= 16384:
        # 'tile-setup' (#1404): the default K-window-32 kernel with its thread setup per vx path (split-K partials
        # only: the schedule does not apply to the epilogue pass)
        # 'wide-128x256' (#1362): 128 x 256 tiles of eight 64 x 64 warps, three K-window-32 stages (partials only;
        # 128 divides the rows of every slice here, single_ok)
        return ((('tail-128x128',) if m == 128 and n >= 256 else ()) + ('tile-setup',) +
                (('wide-128x256',) if n >= 256 else ()))
    if m >= 1024 and 8192 <= k < 16384:
        return ('steady-peel',) + small
    return small


WIDE = 'wide-128x256'
SMALL = 'small-64x64w2'
SMALL_TILES128 = 108     # small-64x64w2 is offered where the 128 x 128 tile has fewer tiles than multiprocessors


def small_ok(m, n):
    """#1472 S2 (an sm_80 schedule: the a100@v0 profile only): at least 64 rows and columns, and fewer 128 x 128
    tiles than the A100's multiprocessors."""
    from bench.common import target as bench_target
    return (bench_target.PROFILE == 'a100@v0' and m >= 64 and n >= 64 and
            math.ceil(m / 128) * math.ceil(n / 128) < SMALL_TILES128)


def schedule_bn(schedule):
    """The printed tile's columns: 256 for the wide schedule (#1362), 64 for the small one (#1472), else 128."""
    return 256 if schedule == WIDE else 64 if schedule == SMALL else 128


def schedule_bm(schedule):
    """The printed tile's rows: 64 for the small schedule (#1472), else 128."""
    return 64 if schedule == SMALL else 128


def single_grids(m, n, bn=128, bm=128):
    tiles = math.ceil(m / bm) * math.ceil(n / bn)
    return sorted({min(65535, tiles)} | {g for g in (108, 216, 432, 864) if g < tiles})


def stage_info(kernel):
    """The anchor facts of a lowered stage: family, shape notes and the (storage, offset) of its operands."""
    buffers = [a[1:] for a in kernel.arguments if a[0] == 'buffer']
    if kernel.family == 'gemm':
        return {'family': 'gemm', **kernel.notes, 'a': buffers[0], 'b': buffers[1], 'out': buffers[2], 'bias': buffers[3],
                'out_elements': kernel.notes['m'] * kernel.notes['n']}
    if kernel.family == 'elementwise':
        x = buffers[0]
        return {'family': 'elementwise', **kernel.notes, 'x': x, 'out': x if kernel.notes['in_place'] else buffers[-1],
                'out_elements': kernel.notes['n'], 'kernel': kernel}
    module = extensions.for_family(kernel.family)
    if module is None:
        raise ValueError(kernel.family)
    return module.info(kernel)


_CELL_PLANS = {}


def cell_baseline(cell):
    """The first plan of a fused cell (family_cell), one shared object per (block, grid)."""
    plan = extensions.for_kind('cell').baseline(cell)
    return _CELL_PLANS.setdefault(json.dumps(plan, sort_keys=True), plan)


def baseline(info):
    module = extensions.for_family(info['family'])
    if module is not None:
        return module.baseline(info)
    if info['family'] == 'gemm':
        return {'kind': 'gemm_tiles', 'tile': list(lower.GEMM_TILE)}
    return {'kind': 'elementwise', 'block': lower.BLOCK, 'grid': max(1, min(65535, math.ceil(info['n'] / lower.BLOCK)))}


def numerics(plan):
    if plan['kind'] == 'inline':                       # an inline group (fusion_inline): its members' furthest class
        import fusion_inline
        return fusion_inline.numerics(plan)
    module = extensions.for_kind(plan['kind'])
    if module is not None:
        return module.numerics(plan)
    if plan['kind'] == 'gemm_splitk':
        return 'tf32' if plan['body'] in ('split', 'single') else 'reordered'
    if plan['kind'] in ('gemm_splitk_t', 'gemm_warp'):
        return 'reordered'
    if plan['kind'] in ('gemm_rne', 'small_tn_rne'):
        return 'tf32'
    return 'ordered'                                  # also gemm_stagger (hopper_fp32: the construction chain)


@dataclass(frozen=True)
class ActivationEpilogueShape(EpilogueShape):
    """The construction's elementwise activation on the GEMM accumulator plus bias."""
    activations: tuple = ()

    def epilogue_lines(self):
        constants, lines, biased = super().epilogue_lines()
        body, words, result = lower.tail_lines(self.activations, biased, kinds=('relu', 'tanh', 'gelu'), owner='addmm')
        return constants + [f'%{name} = arith.constant 0x{word:08X} : f32' for name, word in words], lines + body, result


def epilogue(tail):
    """GEMM epilogue steps: the addmm bias, then each fused op with the construction kernels' operations."""
    steps, value = [('load', 'b', 'bias', 'column'), ('add', 'v', 'dot', 'b')], 'v'
    for i, op in enumerate(tail):
        if op != 'relu':
            raise ValueError(f'no fused epilogue for {op}')
        steps += [('cmp', f'p{i}', 'ole', value, 0.0), ('select', f'r{i}', f'p{i}', 0.0, value)]
        value = f'r{i}'
    return tuple(steps)


def single_tail(tail):
    """The reduce tail of splitk.LinearSplit at one slice, as GEMM epilogue steps: total = +0 + dot (the reduce's
    fold from +0), total + bias[c], then each ReLU as cmpf ole + select. A kernel with this epilogue computes the
    partials kernel's word and then exactly the reduce kernel's operations on it."""
    steps, value = [('add', 'z', 0.0, 'dot'), ('load', 'b', 'bias', 'column'), ('add', 'v', 'z', 'b')], 'v'
    for i, op in enumerate(tail):
        if op != 'relu':
            raise lower.Unsupported('gemm_splitk', f'no fused epilogue for {op}')
        steps += [('cmp', f'p{i}', 'ole', value, 0.0), ('select', f'r{i}', f'p{i}', 0.0, value)]
        value = f'r{i}'
    return tuple(steps)


def kernels(info, plan, tail, out):
    """The kernels of one group, and the workspaces it needs {name: elements}."""
    if plan['kind'] == 'small_tn_rne':
        import small_tn
        return small_tn.kernels(info, tuple(plan['tile']), tail, out)
    module = extensions.for_kind(plan['kind'])
    if module is not None:
        return module.kernels(info, plan, tail, out)
    if info.get('a_pitch') and (plan.get('pack_a') or plan['kind'] not in ('gemm_tiles', 'gemm_folds', 'gemm_warp')):
        # A rows with a pitch (a ViT's class token x[:, 0]): pack into a row-major [M, K] workspace by a
        # flat copy of the same words. Tiles and folds use a pitched source unless the plan requests packing.
        m, k = info['m'], info['k']
        name = f'ws:gemm-pack-a:{m * k}'
        values = {'__src': {'storage': info['a'][0], 'storage_offset': info['a'][1], 'shape': [m, k],
                            'stride': [info['a_pitch'], 1], 'dtype': 'torch.float32'},
                  '__dst': {'storage': name, 'storage_offset': 0, 'shape': [m, k], 'stride': [k, 1],
                            'dtype': 'torch.float32'}}
        pack = lower.pointwise({'op': 'aten.clone.default', 'args': [{'tensor': '__src'}], 'kwargs': {},
                                'outputs': {'tensor': '__dst'}}, values)
        pack.family = 'gemm_pack'
        packed = {key: v for key, v in info.items() if key != 'a_pitch'}
        packed['a'] = (name, 0)
        result, workspaces = kernels(packed, plan, tail, out)
        return [pack] + result, {name: m * k, **workspaces}
    if plan['kind'] == 'gemm_tiles':
        m, n, k = info['m'], info['n'], info['k']
        if any(op in ('tanh', 'gelu') for op in tail):
            shape = ActivationEpilogueShape(m, n, k, 'l3_addmm', views=(('bias', 'column'),),
                                            steps=epilogue(()), b_transposed=info['b_transposed'], activations=tuple(tail))
        else:
            shape = EpilogueShape(m, n, k, 'l3_addmm', views=(('bias', 'column'),), steps=epilogue(tail),
                                  b_transposed=info['b_transposed'])
        source, contract, sizes = lower.pitched(shape, info.get('a_pitch', k))
        kernel = lower.Kernel(
            family='gemm', source=source, contract=contract,
            witness=lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True), (sizes[3], False)], [m, n, k]),
            steps=[(GEMM_EPILOGUE_PASS, [], list(plan['tile']), [])],
            arguments=[('buffer', *info['a']), ('buffer', *info['b']), ('buffer', *out), ('buffer', *info['bias']),
                       ('integer', m), ('integer', n), ('integer', k)],
            notes={'m': m, 'n': n, 'k': k, 'tail': list(tail)})
        return [kernel], {}
    if plan['kind'] == 'gemm_folds':
        m, n, k = info['m'], info['n'], info['k']
        shape = EpilogueShape(m, n, k, 'l3_addmm', views=(('bias', 'column'),), steps=epilogue(tail),
                              b_transposed=info['b_transposed'])
        source, contract, sizes = lower.pitched(shape, info.get('a_pitch', k))
        site = lower.root_loop_site(source)
        kernel = lower.Kernel(
            family='gemm', source=source, contract=contract,
            witness=lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True), (sizes[3], False)], [m, n, k]),
            steps=[('loop.map_output_folds', [site], [min(65535, math.ceil(m * n / plan['block'])), plan['block']], [])],
            arguments=[('buffer', *info['a']), ('buffer', *info['b']), ('buffer', *out), ('buffer', *info['bias']),
                       ('integer', m), ('integer', n), ('integer', k)],
            notes={'m': m, 'n': n, 'k': k, 'tail': list(tail)})
        return [kernel], {}
    if plan['kind'] == 'gemm_splitk':
        if not info['b_transposed']:
            raise lower.Unsupported('gemm_splitk', 'row-major B')
        schedule = plan.get('schedule')
        if schedule is not None and (
                plan['body'] != 'single' or schedule not in single_schedules(info, plan['slices'])):
            raise lower.Unsupported('gemm_splitk', f'inapplicable TF32 schedule {schedule!r}')
        parameters = [schedule] if schedule is not None else []
        if plan['body'] == 'single' and plan['slices'] == 1 and schedule != SMALL:
            # one kernel: the partials chain with the S = 1 reduce tail as its epilogue (no workspace)
            m, n, k = info['m'], info['n'], info['k']
            if info.get('wgmma_rne_via_tf32') and m >= 256 and n >= 256 and 0 < k <= 16384:
                return kernels(info, {'kind': 'gemm_rne', 'grid': int(plan['partials'][0]) if plan.get('partials') else 132,
                                      'block': int(plan.get('reduce', [1, 256])[1])}, tail, out)
            if not single_ok(m, n, k):
                raise lower.Unsupported('gemm_splitk', 'single-pass TF32 shape')
            shape = Tf32EpilogueShape(m, n, k, 'split_partials', views=(('bias', 'column'),), steps=single_tail(tail),
                                      b_transposed=True)
            sizes = shape.sizes
            kernel = lower.Kernel(
                family='gemm', source=shape.source(), contract=shape.contract(), policy=TF32_POLICY,
                witness=lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True), (sizes[3], False)], [m, n, k]),
                steps=[(SINGLE_EPILOGUE_PASS, [], list(plan['partials']), parameters)],
                arguments=[('buffer', *info['a']), ('buffer', *info['b']), ('buffer', *out), ('buffer', *info['bias']),
                           ('integer', m), ('integer', n), ('integer', k)],
                notes={'m': m, 'n': n, 'k': k, 'slices': 1, 'body': 'single', 'tail': list(tail)})
            return [kernel], {}
        s = splitk.LinearSplit(info['m'], info['n'], info['k'], plan['slices'], body=plan['body'],
                               tail=('bias',) + tuple(tail))
        w = s.words
        workspace = f"ws:{info['out'][0]}:{s.rows * s.n}"
        policy = TF32_POLICY if plan['body'] in ('split', 'single') else 'exact'
        step = (('contraction.split_tf32_mma', [], list(plan['partials']), []) if plan['body'] == 'split' else
                ('contraction.tf32_mma_gemm', [], list(plan['partials']), parameters) if plan['body'] == 'single' else
                ('contraction.ordered_fp32_tiles', [], list(plan['partials']), []))
        if plan['body'] == 'single':
            if not single_ok(s.m, s.n, s.k, s.slices):
                raise lower.Unsupported('gemm_splitk', 'single-pass TF32 shape')
            shape = (Tf32Shape(s.m, s.n, s.k, 'split_partials', b_transposed=True) if s.slices == 1 else
                     Tf32SplitK(s.m, s.n, s.k, s.slices))
            source, contract = shape.source(), shape.contract()
        else:
            source, contract = s.partials_source(), s.partials_contract()
        partials = lower.Kernel(
            family='gemm_partials', source=source, contract=contract, policy=policy,
            witness=lower.witness([(4 * w['a'], False), (4 * w['b'], False), (4 * w['w'], True)], [s.rows, s.n, s.ks]),
            steps=[step], arguments=[('buffer', *info['a']), ('buffer', *info['b']), ('buffer', workspace, 0),
                                     ('integer', s.rows), ('integer', s.n), ('integer', s.ks)],
            notes={'m': s.m, 'n': s.n, 'k': s.k, 'slices': s.slices, 'body': s.body})
        unroll, block = plan['reduce']
        reduce_steps = []
        # Fold site [row, 1, 0] and the row loop [row] of the reduce source (split_schedule.fold_sites): the row
        # loop follows the root constants.
        row = 7
        if unroll > 1:
            reduce_steps += [('index.narrow_readonly', [row, 1, 0], [32], []), ('loop.unroll_hint', [row, 1, 0], [unroll], [])]
        reduce_steps.append(('loop.map_output_folds', [row], [math.ceil(s.m * s.n / block), block], []))
        reducer = lower.Kernel(
            family='gemm_reduce', source=s.reduce_source(), contract=s.reduce_contract(),
            witness=lower.witness([(4 * w['w'], False), (4 * w['c'], True), (4 * w['bias'], False)], [s.m]),
            steps=reduce_steps, arguments=[('buffer', workspace, 0), ('buffer', *out), ('buffer', *info['bias']),
                                           ('integer', s.m)],
            notes={'m': s.m, 'n': s.n, 'slices': s.slices, 'tail': list(tail)})
        return [partials, reducer], {workspace: s.rows * s.n}
    if plan['kind'] == 'gemm_rne':
        if info.get('wgmma_rne_via_tf32') and info['b_transposed']:
            m, n, k = info['m'], info['n'], info['k']
            grid = int(plan.get('grid', 132))
            block = int(plan.get('block', 256))
            if 0 < k <= 16384:
                if m < 256 and single_ok(m, n, k):
                    # For M < 256 (e.g. #01 M=128, #03 M=64), single-launch fused bias+tail beats
                    # tf32_wgmma ['wide'] + separate S=1 reduce.
                    shape = Tf32EpilogueShape(m, n, k, 'split_partials', views=(('bias', 'column'),),
                                              steps=single_tail(tail), b_transposed=True)
                    sizes = shape.sizes
                    kernel = lower.Kernel(
                        family='gemm', source=shape.source(), contract=shape.contract(), policy=TF32_POLICY,
                        witness=lower.witness([(sizes[0], False), (sizes[1], False), (sizes[2], True), (sizes[3], False)], [m, n, k]),
                        steps=[(SINGLE_EPILOGUE_PASS, [], [grid], [])],
                        arguments=[('buffer', *info['a']), ('buffer', *info['b']), ('buffer', *out), ('buffer', *info['bias']),
                                   ('integer', m), ('integer', n), ('integer', k)],
                        notes={'m': m, 'n': n, 'k': k, 'slices': 1, 'body': 'single', 'tail': list(tail)})
                    return [kernel], {}
                s = splitk.LinearSplit(m, n, k, 1, body='single', tail=('bias',) + tuple(tail))
                w = s.words
                workspace = f"ws:{info['out'][0]}:rne:{m * n}"
                shape = Tf32Shape(m, n, k, 'split_partials', b_transposed=True)
                ct = copy.deepcopy(shape.contract())
                ct.pop('values', None)
                for _b in ct.get('buffers', ()):
                    _b['alignment'] = max(int(_b.get('alignment', 4)), 16)
                variant = ['wide'] if (m >= 128 and n >= 256) else []
                partials = lower.Kernel(
                    family='gemm_partials', source=shape.source(), contract=ct, policy=TF32_POLICY,
                    witness=lower.witness([(4 * w['a'], False), (4 * w['b'], False), (4 * w['w'], True)], [m, n, k]),
                    steps=[('contraction.tf32_wgmma', [], [grid], variant)],
                    arguments=[('buffer', *info['a']), ('buffer', *info['b']), ('buffer', workspace, 0),
                               ('integer', m), ('integer', n), ('integer', k)],
                    notes={'m': m, 'n': n, 'k': k, 'slices': 1, 'body': 'wgmma'})
                row = 7
                reducer = lower.Kernel(
                    family='gemm_reduce', source=s.reduce_source(), contract=s.reduce_contract(),
                    witness=lower.witness([(4 * w['w'], False), (4 * w['c'], True), (4 * w['bias'], False)], [s.m]),
                    steps=[('loop.map_output_folds', [row], [math.ceil(m * n / block), block], [])],
                    arguments=[('buffer', workspace, 0), ('buffer', *out), ('buffer', *info['bias']), ('integer', s.m)],
                    notes={'m': m, 'n': n, 'slices': 1, 'tail': list(tail)})
                return [partials, reducer], {workspace: m * n}
            if k > 16384 and k % 4 == 0 and k // 4 <= 16384:
                slices = 4
                s = splitk.LinearSplit(m, n, k, slices, body='single', tail=('bias',) + tuple(tail))
                w = s.words
                workspace = f"ws:{info['out'][0]}:rne:{s.rows * s.n}"
                shape = Tf32SplitK(m, n, k, slices)
                ct = copy.deepcopy(shape.contract())
                ct.pop('values', None)
                for _b in ct.get('buffers', ()):
                    _b['alignment'] = max(int(_b.get('alignment', 4)), 16)
                partials = lower.Kernel(
                    family='gemm_partials', source=shape.source(), contract=ct, policy=TF32_POLICY,
                    witness=lower.witness([(4 * w['a'], False), (4 * w['b'], False), (4 * w['w'], True)], [s.rows, s.n, s.ks]),
                    steps=[('contraction.tf32_mma_gemm', [], [grid], [])],
                    arguments=[('buffer', *info['a']), ('buffer', *info['b']), ('buffer', workspace, 0),
                               ('integer', s.rows), ('integer', s.n), ('integer', s.ks)],
                    notes={'m': m, 'n': n, 'k': k, 'slices': slices, 'body': 'single'})
                row = 7
                reduce_steps = [
                    ('index.narrow_readonly', [row, 1, 0], [32], []),
                    ('loop.unroll_hint', [row, 1, 0], [4], []),
                    ('loop.map_output_folds', [row], [math.ceil(m * n / block), block], []),
                ]
                reducer = lower.Kernel(
                    family='gemm_reduce', source=s.reduce_source(), contract=s.reduce_contract(),
                    witness=lower.witness([(4 * w['w'], False), (4 * w['c'], True), (4 * w['bias'], False)], [s.m]),
                    steps=reduce_steps,
                    arguments=[('buffer', workspace, 0), ('buffer', *out), ('buffer', *info['bias']), ('integer', s.m)],
                    notes={'m': m, 'n': n, 'slices': slices, 'tail': list(tail)})
                return [partials, reducer], {workspace: s.rows * s.n}
        # h100@v0 (#1426): the direct-RNE WGMMA placement (wgmma_rne) writes A W^T (TN; NN through register-A)
        # into a [M, N] workspace, then the S = 1 split-K reduce adds +0, the bias and the tail into the output
        import wgmma_rne
        m, n, k = info['m'], info['n'], info['k']
        layout = 'tn' if info['b_transposed'] else 'nn'
        s = splitk.LinearSplit(m, n, k, 1, tail=('bias',) + tuple(tail))
        w = s.words
        workspace = f"ws:{info['out'][0]}:rne:{m * n}"
        gemm = wgmma_rne.gemm_kernel(m, n, k, layout, info['a'], info['b'], (workspace, 0), plan,
                                     family='gemm_partials', notes={'slices': 1, 'body': 'rne'})
        row = 7                                   # the reduce source's row loop (as for gemm_splitk)
        reducer = lower.Kernel(
            family='gemm_reduce', source=s.reduce_source(), contract=s.reduce_contract(),
            witness=lower.witness([(4 * w['w'], False), (4 * w['c'], True), (4 * w['bias'], False)], [s.m]),
            steps=[('loop.map_output_folds', [row], [math.ceil(m * n / plan['block']), plan['block']], [])],
            arguments=[('buffer', workspace, 0), ('buffer', *out), ('buffer', *info['bias']), ('integer', s.m)],
            notes={'m': m, 'n': n, 'slices': 1, 'tail': list(tail)})
        return [gemm, reducer], {workspace: m * n}
    if plan['kind'] == 'gemm_stagger':
        # h100@v0 (#1425): the unbatched TN stagger-K8 ordered GEMM into a [M, N] workspace, then the S = 1 reduce
        return hopper_fp32.stagger_kernels(info, plan, tail, out)
    if plan['kind'] == 'gemm_splitk_t':
        if not info['b_transposed']:
            raise lower.Unsupported('gemm_splitk_t', 'row-major B')
        t = splitk.TransposedSplit(info['m'], info['n'], info['k'], plan['slices'], tail=('bias',) + tuple(tail))
        workspace = f"ws:{info['out'][0]}:t:{t.inner.rows * t.inner.n}"
        partials = t.partials_kernel(plan['partials'], info['a'], info['b'], workspace)
        site = lower.root_loop_site(t.reduce_source())
        reducer = t.reduce_kernel([('loop.map_output_folds_tiled', [site], [t.m, 256, math.ceil(t.n / 256)],
                                    ['static_launch'])], workspace, out, info['bias'])
        return [partials, reducer], {workspace: t.inner.rows * t.inner.n}
    if plan['kind'] == 'gemm_warp':
        # the warp GEMV (gemv_warp.py): x rows at the A pitch, the Linear weight [N, K], the bias, the tail
        m, n, k = info['m'], info['n'], info['k']
        if not info['b_transposed']:
            raise lower.Unsupported('gemm_warp', 'row-major B')
        if plan.get('classifier') and not info.get('gemv_classifier'):
            # #1519: M <= 16 only on the stages engine marks (gemv_warp.classifier_stages; on by default)
            raise lower.Unsupported('gemm_warp', 'not a marked non-recurrent classifier stage')
        rows_max = gemv_warp.CLASSIFIER_ROWS_MAX if plan.get('classifier') else gemv_warp.ROWS_MAX
        if not gemv_warp.admissible(m, k, plan['lanes'], rows_max):
            raise lower.Unsupported('gemm_warp', f'M = {m}, K = {k}, lanes {plan["lanes"]}')
        return [gemv_warp.kernel('gemm_warp', m, n, k, info.get('a_pitch', k), info['a'], info['b'], info['bias'],
                                 out, plan, tail, {'m': m, 'n': n, 'k': k})], {}
    if plan['kind'] == 'gemm_padded':
        # fewer rows than any tile (M = 2): A copied into a workspace of `rows` rows (row r reads A[r mod M]),
        # the tiled GEMM with its bias and tail epilogue into a [rows, N] workspace, the first M rows copied out.
        # Each real row is the gemm_tiles row's chain: 'ordered'.
        m, n, k, rows = info['m'], info['n'], info['k'], plan['rows']
        a_pitch = info.get('a_pitch')
        a_ws, c_ws = f"ws:gemm-pad-a:{rows * k}", f"ws:gemm-pad-c:{rows * n}"
        inner = dict(info, m=rows, a=(a_ws, 0), out=(c_ws, 0))
        inner.pop('a_pitch', None)
        middle, _ = kernels(inner, {'kind': 'gemm_tiles', 'tile': plan['tile']}, tail, (c_ws, 0))
        if a_pitch and a_pitch != k:
            a_words = (m - 1) * a_pitch + k
            wrap = [
                f'%row = arith.divui %i, %c{k} : index',
                f'%col = arith.remui %i, %c{k} : index',
                f'%rm = arith.remui %row, %c{m} : index',
                f'%rp = arith.muli %rm, %c{a_pitch} : index',
                f'%w = arith.addi %rp, %col : index',
            ]
        else:
            a_words = m * k
            wrap = [f'%w = arith.remui %i, %c{m * k} : index']
        first = copy_kernel(rows * k, a_words, wrap, '%w', info['a'], (a_ws, 0), plan['block'])
        last = copy_kernel(m * n, rows * n, [], '%i', (c_ws, 0), out, plan['block'])
        for kernel_ in (first, *middle, last):
            kernel_.notes = dict(kernel_.notes, m=m, n=n, k=k, rows=rows)
        return [first, *middle, last], {a_ws: rows * k, c_ws: rows * n}
    if plan['kind'] == 'elementwise':
        if tail:
            if not getattr(info['kernel'], 'pointwise', None):
                raise lower.Unsupported('elementwise', f"fused tail after {info.get('op')}")
            # an elementwise chain: one flat loop (lower.fused_pointwise), 'ordered'
            kernel = lower.fused_pointwise(info['kernel'], tail, out)
        else:
            kernel = copy.deepcopy(info['kernel'])
        name, sites, _, strings = kernel.steps[0]
        kernel.steps = [(name, sites, [plan['grid'], plan['block']], strings)]
        return [kernel], {}
    raise ValueError(plan['kind'])


def copy_kernel(n, words, index_lines, index, source, destination, block):
    """dst[i] = src[index(i)] for i < n: one flat parallel loop (lower.pointwise_source with an empty body)."""
    text, site = lower.pointwise_source(n, [(words, index_lines, index)], [], '%x0', {}, False)
    buffers = [(4 * words, False), (4 * n, True)]
    contract = {'schema': 'kcert.source-contract/v1',
                'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', 4 * words]}]},
                            {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'scalars': [{'argument': 2, 'lower': 0, 'upper': n}], 'separations': [[0, 1]]}
    return lower.Kernel(family='copy', source=text, contract=contract, witness=lower.witness(buffers, [n]),
                        steps=[('loop.parallelize', [site], [max(1, min(65535, math.ceil(n / block))), block], [])],
                        arguments=[('buffer', *source), ('buffer', *destination), ('integer', n)],
                        notes={'n': n, 'words': words})


# ---------------------------------------------------------------- moves

def rne_moves(info, plan, tf32):
    """h100@v0 tf32 track only (#1426): the direct-RNE WGMMA GEMM (wgmma_rne) at its measured selectors, and from
    there its grid and reduce-block moves. Empty on every other profile, so a100@v0 moves are unchanged."""
    import wgmma_rne
    if not tf32 or not wgmma_rne.enabled():
        return []
    layout = 'tn' if info['b_transposed'] else 'nn'
    offered = wgmma_rne.plans_for(info['m'], info['n'], info['k'], layout)
    if not offered:
        return []
    if plan['kind'] != 'gemm_rne':
        return [{'kind': 'gemm_rne', **p, 'block': 256} for p in wgmma_rne.starts(offered)]
    result = wgmma_rne.plan_moves(plan, offered, 'gemm_rne')
    result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
    return result


def small_tn_moves(info, public_inputs):
    import small_tn
    return [{'kind': 'small_tn_rne', 'tile': list(tile)} for tile in small_tn.TILES
            if small_tn.admits(info, tile, public_inputs)]


def plan_moves(info, plan, *, tf32, small_tn_inputs=None):
    """Every plan one move away: one parameter changed, or the lowering swapped (with default parameters)."""
    small = []
    if tf32 and small_tn_inputs is not None:
        import wgmma_rne
        if wgmma_rne.enabled():
            small = small_tn_moves(info, small_tn_inputs)
    if plan['kind'] == 'small_tn_rne':
        return [baseline(info), *(candidate for candidate in small if candidate != plan)]
    if plan['kind'] == 'inline':                       # member moves are the beam's (fusion_inline.member_moves)
        return []
    owner = extensions.for_kind(plan['kind'])
    if owner is not None and getattr(owner, 'GROUP_PLANS', False):     # a group plan (family_cell): its own moves
        return [copy.deepcopy(p) for p in owner.moves(info, plan, tf32)]
    module = extensions.for_family(info['family'])
    if module is not None:
        return [copy.deepcopy(p) for p in module.moves(info, plan, tf32)] + small
    result = []
    kind = plan['kind']
    if info['family'] == 'gemm':
        m, n, k = info['m'], info['n'], info['k']

        all_tiles = TILES + hopper_fp32.tiles()          # h100@v0: the 128 x 128 x 8 tiles of #1425, after the rest

        def fits(rows):
            # split-K partials: a batched tile must not cross a slice, so BM divides M (the slice's rows) and
            # hence the S*M workspace rows
            return [list(t) for t in all_tiles if m % t[0] == 0 and rows % t[0] == 0 and t[1] <= n]

        # an unbatched tile shifts its origin at the edges: it only needs to fit inside the matrix
        tiles = [list(t) for t in all_tiles if t[0] <= m and t[1] <= n]
        if kind == 'gemm_tiles':
            result += [dict(plan, tile=t) for t in tiles if t != plan['tile']]
        if kind != 'gemm_tiles' and tiles:
            result.append({'kind': 'gemm_tiles', 'tile': tiles[0]})
        # fewer rows than any tile (ResNet18's classifier, M = 2): rows padded to an 8-row tile
        padded = [list(t) for t in TILES if m < t[0] <= 8 and t[1] <= n]
        if kind != 'gemm_padded' and not tiles and padded:
            result.append({'kind': 'gemm_padded', 'rows': padded[0][0], 'tile': padded[0], 'block': 256})
        if kind == 'gemm_padded':
            result += [dict(plan, tile=t, rows=t[0]) for t in padded if t != plan['tile']]
            result += [dict(plan, block=b) for b in BLOCKS if b != plan['block']]
        # transposed split-K for few rows: partials tiles cover the N features (BM divides N), BN <= M
        t_tiles = [list(t) for t in T_TILES if n % t[0] == 0 and t[1] <= m] if info['b_transposed'] else []
        if kind != 'gemm_splitk_t' and m < 64 and t_tiles:
            slices = next((q for q in SLICES[2:] if k % q == 0), None)       # start at 8 slices
            if slices:
                result.append({'kind': 'gemm_splitk_t', 'slices': slices, 'partials': t_tiles[0]})
        if kind == 'gemm_splitk_t':
            result += [dict(plan, slices=q) for q in SLICES if q != plan['slices'] and k % q == 0]
            result += [dict(plan, partials=t) for t in t_tiles if t != plan['partials']]
        # the warp GEMV (#1472): few rows and a Linear weight, K a multiple of 32
        if kind == 'gemm_warp':
            result += gemv_warp.moves(plan, k)
        elif info['b_transposed'] and gemv_warp.admissible(m, k):
            result.append({'kind': 'gemm_warp', **gemv_warp.START})
        elif info.get('gemv_classifier'):
            # #1519 (opt-in): a non-recurrent classifier at 8 < M <= 16 (marked by engine only under the flag)
            result.append({'kind': 'gemm_warp', 'classifier': True, **gemv_warp.START})
        tiny_output = m * n <= BLOCKS[0]
        if kind != 'gemm_folds':
            result.append({'kind': 'gemm_folds', 'block': 256})
            if tiny_output:
                result.append({'kind': 'gemm_folds', 'block': 32})
        else:
            fold_blocks = (32,) + BLOCKS if tiny_output else BLOCKS
            result += [dict(plan, block=b) for b in fold_blocks if b != plan['block']]
        singles = single_slices(m, info['n'], k) if tf32 and info['b_transposed'] else []
        if singles and not (kind == 'gemm_splitk' and plan['body'] == 'single'):
            q = singles[0]                        # the smallest admissible split; `slices` moves refine it
            result.append({'kind': 'gemm_splitk', 'body': 'single', 'slices': q,
                           'partials': [single_grids(q * m, info['n'])[-1]], 'reduce': [min(4, q), 256]})
            # Seed each applicable checked schedule directly from the strict donor. The tail schedule
            # requires split-K, so it must not depend on the baseline direct plan winning a beam round.
            seeded = set()
            # The tail benchmark used S = 4. Try it first without delaying S = 1 for the peel.
            for slices in sorted(singles, key=lambda q: (q not in (1, 4), q)):
                for schedule in single_schedules(info, slices):
                    if schedule in seeded:
                        continue
                    result.append({'kind': 'gemm_splitk', 'body': 'single', 'slices': slices,
                                   'partials': [single_grids(slices * m, n, schedule_bn(schedule),
                                                             schedule_bm(schedule))[-1]],
                                   'reduce': [min(4, slices), 256], 'schedule': schedule})
                    seeded.add(schedule)
        result += rne_moves(info, plan, tf32)
        result += hopper_fp32.stagger_moves(info, plan, BLOCKS)     # h100@v0 only (#1425)
        for body in ('fma',) + (('split',) if tf32 else ()):
            if kind == 'gemm_splitk' and plan['body'] == body:
                continue
            for slices in SLICES:
                if k % slices == 0 and (body == 'fma' or k // slices <= SPLIT_K_LIMIT) and \
                        (body == 'split' or fits(slices * m)):
                    result.append({'kind': 'gemm_splitk', 'body': body, 'slices': slices,
                                   'partials': [216] if body == 'split' else fits(slices * m)[0],
                                   'reduce': [min(4, slices), 256]})
                    break                         # the smallest admissible split; `slices` moves refine it
        result += hopper_fp32.split_starts(info, plan, fits)        # h100@v0 only (#1425)
        if kind == 'gemm_splitk' and plan['body'] == 'single':
            q = plan['slices']
            unroll, block = plan['reduce']
            schedule = plan.get('schedule')
            bn, bm = schedule_bn(schedule), schedule_bm(schedule)
            result += [dict(plan, partials=[g]) for g in single_grids(q * m, info['n'], bn, bm) if [g] != plan['partials']]
            result += [dict(plan, slices=r, partials=[single_grids(r * m, info['n'], bn, bm)[-1]], reduce=[min(unroll, r), block])
                       for r in singles if r != q]
            if schedule is not None:
                result.append({key: value for key, value in plan.items() if key != 'schedule'})
            result += [dict(plan, schedule=mode) for mode in single_schedules(info, q)
                       if tf32 and mode != schedule]
            # the wide tile has half the tiles: also offer it at its own largest grid
            result += [dict(plan, schedule=WIDE, partials=[g]) for g in [single_grids(q * m, info['n'], 256)[-1]]
                       if tf32 and schedule != WIDE and WIDE in single_schedules(info, q) and [g] != plan['partials']]
            # the small tile (#1472) has four times the tiles: also offer it at its own largest grid
            result += [dict(plan, schedule=SMALL, partials=[g]) for g in [single_grids(q * m, info['n'], 64, 64)[-1]]
                       if tf32 and schedule != SMALL and SMALL in single_schedules(info, q) and [g] != plan['partials']]
            if q > 1 or schedule == SMALL:        # at S = 1 the tail is fused (but not for the small tile's reduce)
                result += [dict(plan, reduce=[u, block]) for u in REDUCE_UNROLL if u != unroll and u <= q]
                result += [dict(plan, reduce=[unroll, b]) for b in BLOCKS if b != block]
        elif kind == 'gemm_splitk':
            fma = plan['body'] == 'fma'
            for slices in SLICES:
                if slices == plan['slices'] or k % slices or (not fma and k // slices > SPLIT_K_LIMIT):
                    continue
                moved = dict(plan, slices=slices, reduce=[min(plan['reduce'][0], slices), plan['reduce'][1]])
                if fma:
                    tiles = fits(slices * m)
                    if not tiles:
                        continue
                    if plan['partials'] not in tiles:
                        moved['partials'] = tiles[0]
                result.append(moved)
            if plan['body'] == 'split':
                result += [dict(plan, partials=[g]) for g in SPLIT_GRIDS if [g] != plan['partials']]
            else:
                result += [dict(plan, partials=t) for t in fits(plan['slices'] * m) if t != plan['partials']]
            unroll, block = plan['reduce']
            result += [dict(plan, reduce=[u, block]) for u in REDUCE_UNROLL if u != unroll and u <= plan['slices']]
            result += [dict(plan, reduce=[unroll, b]) for b in BLOCKS if b != block]
        result = [p for p in result if 'schedule' not in p or
                  (tf32 and p['schedule'] in single_schedules(info, p['slices']))]
        if kind in ('gemm_folds', 'gemm_tiles') and info.get('a_pitch') and m < 64 and tiles and not plan.get('pack_a'):
            tile = plan.get('tile', tiles[0])
            result.append({'kind': 'gemm_tiles', 'tile': tile if tile in tiles else tiles[0], 'pack_a': True})
    elif kind == 'elementwise':
        n = info['n']
        for block in BLOCKS:
            for grid in sorted({math.ceil(n / block), 216, 432, 864, 1728}):
                if (block, grid) != (plan['block'], plan['grid']) and grid <= 65535:
                    result.append(dict(plan, block=block, grid=grid))
    return [copy.deepcopy(p) for p in result] + small


def tail_ops(info):
    """Elementwise ops a group anchored at this stage can fuse after its anchor."""
    module = extensions.for_family(info['family'])
    if module is not None:
        return set(module.TAIL_OPS)
    # tanh/sigmoid/hardtanh: only the split-K reduce takes them (splitk.tail_lines); other GEMM plans refuse such a
    # group (the ordered tile epilogue pass admits the ReLU form only)
    if info['family'] == 'gemm':
        return {'relu', 'tanh', 'sigmoid', 'hardtanh'}
    if info['family'] == 'elementwise' and getattr(info.get('kernel'), 'pointwise', None):
        return set(lower.TAIL_UNARY) | set(lower.TAIL_BINARY) | set(lower.TAIL_MASKED)   # elementwise chains (lower.fused_pointwise)
    return set()
