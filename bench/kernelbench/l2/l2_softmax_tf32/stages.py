"""Registered TF32 phase convolution and computed channel-softmax stages (#498).

The softmax statistics are stored as FP32 words and read by a flat finish.
This keeps the same ordered maximum, sum, division and activation words while
giving the output channels separate parallel owners.
"""
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common.sources import Text, _apply, NEG_INF
from bench.kernelbench.l2.common.reductions import EXP
from bench.kernelbench.l2.l2_tconv.stages import conv_stage


def module(name, args, body):
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({", ".join(args)}) kernel {{
{body}      gpu.return
    }}
  }}
}}
'''.encode()


def channel_statistics(rows, channels, plane):
    words, positions = rows*channels*plane, rows*plane
    root = Text(6)
    for name, value in [('zero', 0), ('one', 1), ('channels', channels), ('plane', plane),
                        ('row_stride', channels*plane)]:
        root.op(name, f'arith.constant {value} : index')
    root.op('zero_float', 'arith.constant 0.0 : f32')
    root.op('negative_infinity', f'arith.constant {NEG_INF} : f32')
    site = len(root.lines)
    row = Text(8)
    row.op('base', 'arith.muli %r, %row_stride : index')
    row.op('stat_base', 'arith.muli %r, %plane : index')
    col = Text(10)
    col.op('column_base', 'arith.addi %base, %column : index')
    col.op('stat_index', 'arith.addi %stat_base, %column : index')

    def load(t):
        t.op('offset', 'arith.muli %k, %plane : index')
        t.op('index', 'arith.addi %column_base, %offset : index')
        t.op('x', f'memref.load %input[%index] : memref<{words}xf32>')
        t.op('cb', f'memref.load %conv_bias[%k] : memref<{channels}xf32>')
        t.op('v', 'arith.addf %x, %cb : f32')

    first = Text(12)
    load(first)
    first.op('greater', 'arith.cmpf ogt, %v, %running_max : f32')
    first.op('unordered', 'arith.cmpf uno, %v, %v : f32')
    first.op('ordered_max', 'arith.select %greater, %v, %running_max : f32')
    first.op('next_max', 'arith.select %unordered, %v, %ordered_max : f32')
    second = Text(12)
    load(second)
    second.op('shifted', 'arith.subf %v, %maximum : f32')
    second.op('e', f'math.exp %shifted {EXP} : f32')
    second.op('next_sum', 'arith.addf %running_sum, %e : f32')
    args = [f'%input: memref<{words}xf32>', f'%conv_bias: memref<{channels}xf32>',
            f'%maxima: memref<{positions}xf32>', f'%sums: memref<{positions}xf32>', '%batches: index']
    body = f'''{root.text()}      scf.for %r = %zero to %batches step %one {{
{row.text()}        scf.for %column = %zero to %plane step %one {{
{col.text()}          %maximum = scf.for %k = %zero to %channels step %one iter_args(%running_max = %negative_infinity) -> (f32) {{
{first.text()}            scf.yield %next_max : f32
          }}
          %sum = scf.for %k = %zero to %channels step %one iter_args(%running_sum = %zero_float) -> (f32) {{
{second.text()}            scf.yield %next_sum : f32
          }}
          memref.store %maximum, %maxima[%stat_index] : memref<{positions}xf32>
          memref.store %sum, %sums[%stat_index] : memref<{positions}xf32>
        }}
      }}
'''
    views = [(words, False), (channels, False), (positions, True), (positions, True)]
    return module('channel_statistics', args, body), views, [site]


def channel_finish(rows, channels, plane, *, biased):
    words, positions = rows*channels*plane, rows*plane
    root = Text(6)
    for name, value in [('zero', 0), ('one', 1), ('channels', channels), ('plane', plane)]:
        root.op(name, f'arith.constant {value} : index')
    for name, value in [('fzero', '0.0'), ('fone', '1.0'), ('fmone', '-1.0'), ('ftwo', '2.0')]:
        root.op(name, f'arith.constant {value} : f32')
    site = len(root.lines)
    t = Text(8)
    t.op('row', 'arith.divui %i, %plane : index')
    t.op('channel', 'arith.remui %row, %channels : index')
    t.op('batch', 'arith.divui %row, %channels : index')
    t.op('column', 'arith.remui %i, %plane : index')
    t.op('stat_base', 'arith.muli %batch, %plane : index')
    t.op('stat_index', 'arith.addi %stat_base, %column : index')
    t.op('x', f'memref.load %input[%i] : memref<{words}xf32>')
    t.op('cb', f'memref.load %conv_bias[%channel] : memref<{channels}xf32>')
    t.op('v', 'arith.addf %x, %cb : f32')
    t.op('maximum', f'memref.load %maxima[%stat_index] : memref<{positions}xf32>')
    t.op('sum', f'memref.load %sums[%stat_index] : memref<{positions}xf32>')
    t.op('shifted', 'arith.subf %v, %maximum : f32')
    t.op('e', f'math.exp %shifted {EXP} : f32')
    t.op('softmax', 'arith.divf %e, %sum : f32')
    value = '%softmax'
    if biased:
        t.op('bias_word', f'memref.load %bias[%channel] : memref<{channels}xf32>')
        t.op('biased', 'arith.addf %softmax, %bias_word : f32')
        value = t.op('scaled', 'arith.mulf %biased, %ftwo : f32')
    value = _apply(t, [('sigmoid', ('zero', 'one', 'minus_one'))], value,
                   {'zero': '%fzero', 'one': '%fone', 'minus_one': '%fmone'}, 'post')
    t.raw(f'memref.store {value}, %output[%i] : memref<{words}xf32>')
    body = root.text()+'      scf.for %i = %zero to %count step %one {\n'+t.text()+'      }\n'
    args = [f'%input: memref<{words}xf32>', f'%conv_bias: memref<{channels}xf32>']
    views = [(words, False), (channels, False)]
    if biased:
        args += [f'%bias: memref<{channels}xf32>']
        views += [(channels, False)]
    args += [f'%maxima: memref<{positions}xf32>', f'%sums: memref<{positions}xf32>',
             f'%output: memref<{words}xf32>', '%count: index']
    views += [(positions, False), (positions, False), (words, True)]
    return module('channel_finish', args, body), views, site


def fused_channel(number, g, block, unroll, *, reader=None):
    """The same word chain with the output channels expanded in one owner."""
    from bench.kernelbench.l2.common.reductions import channel_softmax
    constants = [('zero', 0.), ('one', 1.), ('minus_one', -1.), ('two', 2.)]
    post = ([('addf', 'bias'), ('mulf', 'two')] if number == 91 else [])
    post += [('sigmoid', ('zero', 'one', 'minus_one'))]
    names = ['conv_bias']+(['bias'] if number == 91 else [])
    text, views, info = channel_softmax('softmax_finish', rows=g.batches, width=g.oc, columns=g.out_plane,
                                       channel_views=names, constants=constants,
                                       prologue=[('addf', 'conv_bias')], epilogue=post, reader=reader)
    steps = []
    if unroll:
        steps += [('loop.unroll_hint', info['max_site'], [unroll], []),
                  ('loop.unroll_hint', info['sum_site'], [unroll], [])]
    steps += [('loop.map_output_folds_tiled', info['map_site'],
               [g.batches, block, -(-g.out_plane//block)], ['static_launch'])]
    inputs = ['y'] if reader is None else [name for name, _ in reader[0]]
    return Stage('softmax_finish', text, buffer_contract(views, g.batches),
                 inputs+names+['out', ('scalar', 'batches')], steps)


def spec(number, g, *, grid=431, stats_block=128, finish_block=256, fused=False, softmax_unroll=0, phase_staged=False):
    if number not in (49, 91):
        raise ValueError(number)
    biased = number == 91
    conv = conv_stage(g, grid, phase_staged=phase_staged)
    text, views, site = channel_statistics(g.batches, g.oc, g.out_plane)
    stats = Stage('statistics', text, buffer_contract(views, g.batches),
                  ['y', 'conv_bias', 'maxima', 'sums', ('scalar', 'batches')],
                  [('loop.map_output_folds_tiled', site, [g.batches, stats_block, -(-g.out_plane//stats_block)],
                    ['static_launch'])])
    text, views, site = channel_finish(g.batches, g.oc, g.out_plane, biased=biased)
    binds = ['y', 'conv_bias']+(['bias'] if biased else [])+['maxima', 'sums', 'out', ('scalar', 'count')]
    finish = Stage('finish', text, buffer_contract(views, g.outputs), binds,
                   [('loop.parallelize', [site], [min(65535, -(-g.outputs//finish_block)), finish_block], [])])
    alloc = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('conv_bias', g.oc)]
    if biased:
        alloc += [Allocation('bias', g.oc)]
    alloc += [Allocation('y', g.outputs), Allocation('maxima', g.batches*g.out_plane),
              Allocation('sums', g.batches*g.out_plane), Allocation('out', g.outputs)]
    if fused:
        alloc = [a for a in alloc if a.name not in ('maxima', 'sums')]
    stages = [conv, fused_channel(number, g, stats_block, softmax_unroll)] if fused else [conv, stats, finish]
    s = PipelineSpec(alloc, [('rows', 0), ('batches', 0)]+([] if fused else [('count', 0)]), stages)
    s.geometry, s.rows_capacity, s.problem = g, g.rows, number
    s.full = {'rows': g.rows, 'batches': g.batches}
    if not fused:
        s.full['count'] = g.outputs
    s.consistent = lambda v: (v['rows'] >= v['batches']*g.oc and
                              v.get('count', v['batches']*g.oc*g.out_plane) == v['batches']*g.oc*g.out_plane)
    return s


def activities(s):
    g = s.geometry
    partial = {'rows': min(g.rows, g.oc+1), 'batches': 1}
    if 'count' in s.full:
        partial['count'] = g.oc*g.out_plane
    return [dict(s.full), partial, {k: 0 for k in s.full}]
