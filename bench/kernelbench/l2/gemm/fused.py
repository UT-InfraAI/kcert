"""Level 2 GEMM chains with the elementwise tail fused into the GEMM (contraction.ordered_fp32_tiles_epilogue).

`fused_chain` takes the same op list as `problems.elementwise` and builds one exact stage: the ordered GEMM
whose epilogue applies the bias and the ops per output word, then stores into ``out``. Each op uses the same
FP32 operations, in the same order, as the unfused epilogue stage of `stages.emit_chain`, so both pipelines
publish identical words.
"""
from __future__ import annotations

from bench.kernelbench.l1.gemm.gemm_epilogue.workload import EpilogueShape, PASS
from bench.kernelbench.l2.gemm.chain import Chain, Stage

SUPPORTED = ('add', 'sub', 'mul', 'div', 'relu', 'leaky', 'hardtanh', 'scaled_residual')


def epilogue_steps(ops, bias=True):
    steps, views = [], []
    value = 'dot'
    count = 0

    def fresh():
        nonlocal count
        count += 1
        return f't{count}'
    if bias:
        views.append(('bias', 'column'))
        steps.append(('load', 'b', 'bias', 'column'))
        steps.append(('add', fresh(), value, 'b'))
        value = steps[-1][1]
    for op in ops:
        kind = op[0]
        if kind in ('add', 'sub', 'mul', 'div'):
            steps.append((kind, fresh(), value, float(op[1])))
            value = steps[-1][1]
        elif kind == 'relu':                       # v <= 0 ? 0 : v
            p = fresh()
            steps += [('cmp', p, 'ole', value, 0.0), ('select', fresh(), p, 0.0, value)]
            value = steps[-1][1]
        elif kind == 'leaky':                      # v <= 0 ? v * s : v
            scaled, p = fresh(), fresh()
            steps += [('mul', scaled, value, float(op[1])), ('cmp', p, 'ole', value, 0.0),
                      ('select', fresh(), p, scaled, value)]
            value = steps[-1][1]
        elif kind == 'hardtanh':                   # v <= lo ? lo : v; hi <= v ? hi : v
            lo, hi = float(op[1]), float(op[2])
            p = fresh()
            steps += [('cmp', p, 'ole', value, lo), ('select', fresh(), p, lo, value)]
            value = steps[-1][1]
            q = fresh()
            steps += [('cmp', q, 'ole', hi, value), ('select', fresh(), q, hi, value)]
            value = steps[-1][1]
        elif kind == 'scaled_residual':            # (v * scale) + v with separate roundings
            scaled = fresh()
            steps += [('mul', scaled, value, float(op[1])), ('add', fresh(), scaled, value)]
            value = steps[-1][1]
        else:
            raise ValueError(f'op {kind} has no fused epilogue yet')
    return tuple(views), tuple(steps)


def fused_chain(m, n, k, ops, *, bias=True, tile):
    views, steps = epilogue_steps(ops, bias)
    shape = EpilogueShape(m, n, k, 'gemm_epilogue', views=views, steps=steps)
    allocations = [('x', m * k, 'input'), ('weight', n * k, 'parameter')]
    allocations += [(view, shape.view_words(kind), 'parameter') for view, kind in views]
    allocations.append(('out', m * n, 'output'))
    buffers = [('x', True, False), ('weight', True, False), ('out', False, True)] + [(v, True, False) for v, _ in views]
    stage = Stage('gemm', 'gemm', shape.source(), 0, buffers,
                  [('gemm_rows', 0, m), ('gemm_columns', n, n), ('gemm_k', 0, k)], [(PASS, [], list(tile), [])])
    stage.layout = shape
    stage.spec = ('gemm_epilogue', 'x', 'weight', 'out')
    return Chain(allocations, [('gemm_rows', m), ('gemm_columns', n), ('gemm_k', k)], [stage], 'out')


def tf32_fused_chain(m, n, k, ops, *, bias=True, grid):
    """The TF32-on route of `fused_chain`: the guard-free single-pass TF32 GEMM with the same epilogue
    (`contraction.tf32_mma_gemm_epilogue [grid]`, Tf32EpilogueShape) as one budget stage of the core-checked mixed
    pipeline (relation `tf32-mma-gemm-epilogue-output-budget/v1`, `tmef_mixed_stage_sound`) in an `a100-tf32-mma/v1`
    session, under the v2 contract of the guard-free kernel (tf32mma.premised). X, W and every epilogue view are
    declared caller inputs. The epilogue applies the same FP32 operations to the GEMM word as the unfused route's
    flat stage does to the stored word, so the two TF32 routes publish identical words."""
    from bench.kernelbench.l1.gemm.tf32_mma_gemm.epilogue_workload import Tf32EpilogueShape, PASS as TF32_PASS, POLICY
    from bench.kernelbench.l2.gemm.tf32mma import premised, served
    reason = served(m, n, k)
    if reason:
        raise ValueError(reason)
    views, steps = epilogue_steps(ops, bias)
    shape = Tf32EpilogueShape(m, n, k, 'gemm_epilogue', views=views, steps=steps, b_transposed=True)
    chain = fused_chain(m, n, k, ops, bias=bias, tile=(int(grid),))
    [stage] = chain.stages
    stage.source = shape.source()
    stage.plan = [(TF32_PASS, [], [int(grid)], [])]
    stage.layout = shape
    stage.policy = POLICY
    stage.fixed_contract = premised(shape.contract())
    stage.declaration = {'producers': ['caller', 'caller', None] + ['caller'] * len(views) + [None] * len(stage.scalars)}
    chain.tile = ('tf32', int(grid), 1)
    return chain


# The elementwise problems of problems.py and their op lists.
OPS = {9: [('sub', 2.0), ('mul', 1.5), ('relu',)], 12: [('mul', 2.0), ('leaky', 0.1)],
       40: [('scaled_residual', 0.5)], 63: [('relu',), ('div', 2.0)],
       76: [('relu',)]}
