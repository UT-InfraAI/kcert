"""Checked stride-one transposed Conv2d, pool, Hardtanh, spatial mean, and tanh."""
from bench.kernelbench.l1.conv.conv_standard import workload as standard
from bench.kernelbench.l1.conv.conv_transpose_common import prelayout, workload as transposed
from bench.kernelbench.l2.common import sources
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import tiles
from bench.kernelbench.l2.l2_norm_chain.workload import tf32_stage


def mapped_fold(name, source, views, sites, buffers, rows, owners, block, unroll):
    steps = []
    if unroll:
        steps.append(('loop.unroll_hint', sites['fold_site'], [unroll], []))
    steps.append(('loop.map_output_folds_tiled', sites['map_site'],
                  [rows, block, tiles(owners, block)], ['static_launch']))
    return Stage(name, source, buffer_contract(views, rows), [*buffers, ('scalar', 'rows')], steps)


def spec(batch=128, side=256, ic=64, oc=64, *, grid=216, pool_block=256, reduce_block=128, output_launch=None,
         word_fixture=False):
    """``output_launch`` = (grid, block) of the `output` stage's loop.map_output_folds (default None: the registered
    [tiles(rows, reduce_block), reduce_block]). Its source has one output column per row, so the pass maps the rows to
    blocks and the one column to thread 0: the registered launch runs 64 active threads, 128 rows each
    (study/compiler_requests/h100-l2-10-38-55). (rows, 32) gives every row its own block; the source, its fold
    order and every word are unchanged."""
    g = transposed.ConvTranspose(batch*oc, oc, ic, (side, side), (3, 3), (1, 1), (1, 1))
    direct = g.equivalent_conv()
    if (direct.inputs,direct.weights,direct.outputs) != (g.inputs,g.weights,g.outputs):
        raise AssertionError('pre-layout geometry does not preserve allocation sizes')
    block = prelayout.PRELAYOUT_BLOCK
    packed = Stage('prelayout', prelayout.source(g, rounded=True), prelayout.contract(g), ['w','prelaid'],
                   [('loop.parallelize', [prelayout.ROUNDED_SITE], [tiles(g.weights, block),block], [])])
    conv = (Stage('conv', standard.source(direct), standard.contract(direct),
                  ['x', 'prelaid', 'y', ('scalar', 'rows')])
            if word_fixture else tf32_stage(direct, w='prelaid', weight_producer={'stage': 0}, grid=grid))
    source, views, pool = sources.window_pool(
        'pool', rows=g.rows, channels=g.oc, plane=g.out, window=(2,2), fold='max', row_views=('bias',),
        prologue=(('addf','bias'),), epilogue=(('clamp',('lo','hi')),),
        constants=(('lo',-1.),('hi',1.)))
    pool_stage = mapped_fold('pool',source,views,pool,['y','bias','pooled'],g.rows,pool['positions'],pool_block,4)

    height, width = pool['pooled']
    source, views, partial = sources.segment_fold(
        'partial', rows=g.rows, columns=width, count=height, pitch=width, row_stride=height*width)
    partial_stage = mapped_fold('partial',source,views,partial,['pooled','partial'],g.rows,width,reduce_block,4)
    source, views, final = sources.segment_fold(
        'output', rows=g.rows, columns=1, count=width, pitch=1, row_stride=width,
        constants=(('divisor',float(height*width)),('zero_f',0.),('one_f',1.),
                   ('two_f',2.),('negative_two',-2.),('negative_one',-1.)),
        epilogue=(('divf','divisor'),('tanh',('zero_f','one_f','two_f','negative_two','negative_one'))))
    finish = Stage('output',source,buffer_contract(views,g.rows),['partial','out',('scalar','rows')],
                   [('loop.unroll_hint',final['fold_site'],[4],[]),
                    ('loop.map_output_folds',final['map_site'],
                     list(output_launch) if output_launch else [tiles(g.rows,reduce_block),reduce_block],[])])
    allocations = [Allocation(name,words) for name,words in
                   [('x',g.inputs),('w',g.weights),('bias',g.oc),('prelaid',g.weights),('y',g.outputs),
                    ('pooled',pool['outputs']),('partial',g.rows*width),('out',g.rows)]]
    s = PipelineSpec(allocations,[('rows',0)],[packed,conv,pool_stage,partial_stage,finish])
    s.geometry,s.direct,s.rows_capacity,s.full = g,direct,g.rows,dict(rows=g.rows)
    return s


def activities(s):
    g = s.geometry
    return [dict(rows=rows) for rows in (g.rows, min(g.rows, g.oc+1), 0)]


def active_words(s, name, values):
    g = s.geometry
    if name == 'prelaid':
        return g.weights
    return values['rows'] * s.allocations[s.index[name]].elements // g.rows
