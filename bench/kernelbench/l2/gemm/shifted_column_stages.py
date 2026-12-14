"""Mapped source for the dense shifted column-statistics tree."""

from bench.kernelbench.l2.common.norms import nearest
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract
from bench.kernelbench.l2.common.sources import Text, f32
from bench.kernelbench.l2.gemm import shifted_column_batchnorm as shifted
from bench.kernelbench.l2.l2_softmax_tf32.stages import module


def leaf_spec(plan, *, block=128):
    """Coalesce columns at every raw-input load and both partial stores."""
    rows, columns = plan.rows, plan.columns
    workers, tiles = shifted.LEAF_WORKERS, shifted.TILES
    steps = rows // shifted.ROW_MULTIPLE
    owners = workers * columns
    words, partials = rows * columns, tiles * owners
    prefix = ['matrix', 'bias'] + (['scale'] if plan.scale is not None else [])
    specs = [(name, words if name == 'matrix' else columns, False) for name in prefix]
    specs += [('first', partials, True), ('second', partials, True)]

    root = Text(6)
    for name, value in [('zero', 0), ('one', 1), ('columns', columns), ('owners', owners),
                        ('steps', steps), ('tile_words', steps * owners)]:
        root.op(name, f'arith.constant {value} : index')
    root.op('initial', 'arith.constant 0.0 : f32')
    tile = Text(8)
    tile.op('tile_base', 'arith.muli %tile, %tile_words : index')
    tile.op('partial_base', 'arith.muli %tile, %owners : index')
    owner = Text(10)
    owner.op('column', 'arith.remui %owner, %columns : index')
    owner.op('base', 'arith.addi %tile_base, %owner : index')
    owner.op('b', f'memref.load %bias[%column] : memref<{columns}xf32>')
    anchor = owner.op('anchor_raw', f'memref.load %matrix[%column] : memref<{words}xf32>')
    anchor = owner.op('anchor_biased', f'arith.addf {anchor}, %b : f32')
    if plan.scale is not None:
        owner.op('factor', f'memref.load %scale[%column] : memref<{columns}xf32>')
        anchor = owner.op('anchor', f'arith.mulf {anchor}, %factor : f32')

    fold = Text(12)
    fold.op('offset', 'arith.muli %step, %owners : index')
    fold.op('index', 'arith.addi %base, %offset : index')
    value = fold.op('raw', f'memref.load %matrix[%index] : memref<{words}xf32>')
    value = fold.op('biased', f'arith.addf {value}, %b : f32')
    if plan.scale is not None:
        value = fold.op('scaled', f'arith.mulf {value}, %factor : f32')
    delta = fold.op('delta', f'arith.subf {value}, {anchor} : f32')
    square = fold.op('square', f'arith.mulf {delta}, {delta} : f32')
    fold.op('next_first', f'arith.addf %d, {delta} : f32')
    fold.op('next_second', f'arith.addf %q, {square} : f32')
    fold.raw('scf.yield %next_first, %next_second : f32, f32')

    body = root.text() + f'''      scf.for %tile = %zero to %tiles step %one {{
{tile.text()}        scf.for %owner = %zero to %owners step %one {{
{owner.text()}          %sum, %squares = scf.for %step = %zero to %steps step %one
            iter_args(%d = %initial, %q = %initial) -> (f32, f32) {{
{fold.text()}          }}
          %out_index = arith.addi %partial_base, %owner : index
          memref.store %sum, %first[%out_index] : memref<{partials}xf32>
          memref.store %squares, %second[%out_index] : memref<{partials}xf32>
        }}
      }}
'''
    arguments = [f'%{name}: memref<{size}xf32>' for name, size, _ in specs] + ['%tiles: index']
    bindings = [name for name, _, _ in specs] + [('scalar', 'tiles')]
    contract = buffer_contract([(size, writable) for _, size, writable in specs], tiles)
    schedule = [('loop.map_output_folds_tiled', [len(root.lines)], [tiles, block, -(-owners // block)], ['static_launch'])]
    stage = Stage('shifted_moment_leaves', module('shifted_moment_leaves', arguments, body), contract, bindings, schedule)
    pipeline = PipelineSpec([Allocation(name, size) for name, size, _ in specs], [('tiles', 0)], [stage])
    pipeline.full = {'tiles': tiles}
    return pipeline


def statistics_spec(plan, *, block=128):
    """Finish the same rounded tree and publish training statistics and state."""
    leaves = leaf_spec(plan, block=block)
    rows, columns = plan.rows, plan.columns
    words, partials = rows * columns, leaves.allocations[-1].elements
    workers = shifted.FINISH_WORKERS
    tile_span = shifted.LEAF_WORKERS * columns
    inputs = [(a.name, a.elements, False) for a in leaves.allocations]
    inputs += [(name, columns, False) for name in ('running_mean', 'running_var')]
    outputs = [(name, columns, True) for name in ('mean', 'variance', 'denom', 'new_running_mean', 'new_running_var')]
    allocations = inputs + outputs

    root = Text(6)
    for name, value in [('zero', 0), ('one', 1), ('width', columns),
                        ('steps', shifted.FINISH_STEPS), ('finish_stride', workers * tile_span)]:
        root.op(name, f'arith.constant {value} : index')
    for worker in range(workers):
        root.op(f'tile_start{worker}', f'arith.constant {worker * tile_span} : index')
    for leaf in range(shifted.LEAF_WORKERS):
        root.op(f'leaf{leaf}', f'arith.constant {leaf * columns} : index')
    for name, value in [('initial', 0.0), ('count', rows), ('degrees', rows - 1), ('eps', 1e-5),
                        ('keep', 0.9), ('momentum', 0.1)]:
        root.op(name, f'arith.constant {f32(nearest(value))} : f32')

    element = Text(10)
    element.op('out_index', 'arith.addi %column, %output_base : index')
    bias = element.op('b', f'memref.load %bias[%column] : memref<{columns}xf32>')
    anchor = element.op('sample', f'memref.load %matrix[%column] : memref<{words}xf32>')
    anchor = element.op('biased', f'arith.addf {anchor}, {bias} : f32')
    if plan.scale is not None:
        factor = element.op('factor', f'memref.load %scale[%column] : memref<{columns}xf32>')
        anchor = element.op('scaled', f'arith.mulf {anchor}, {factor} : f32')

    for worker in range(workers):
        loop = Text(12)
        loop.op(f'offset{worker}', f'arith.muli %step{worker}, %finish_stride : index')
        loop.op(f'tile_base{worker}', f'arith.addi %offset{worker}, %tile_start{worker} : index')
        loop.op(f'base{worker}', f'arith.addi %tile_base{worker}, %column : index')
        addresses = [loop.op(f'address{worker}_{leaf}', f'arith.addi %base{worker}, %leaf{leaf} : index')
                     for leaf in range(shifted.LEAF_WORKERS)]
        for moment in ('first', 'second'):
            values = [loop.op(f'{moment}_{worker}_{i}', f'memref.load %{moment}[{index}] : memref<{partials}xf32>')
                      for i, index in enumerate(addresses)]
            a = loop.op(f'{moment}_a{worker}', f'arith.addf {values[0]}, {values[1]} : f32')
            b = loop.op(f'{moment}_b{worker}', f'arith.addf {values[2]}, {values[3]} : f32')
            total = loop.op(f'{moment}_tile{worker}', f'arith.addf {a}, {b} : f32')
            loop.op(f'{moment}_next{worker}', f'arith.addf %{moment}_carry{worker}, {total} : f32')
        element.raw(f'%u{worker}, %v{worker} = scf.for %step{worker} = %zero to %steps step %one '
                    f'iter_args(%first_carry{worker} = %initial, %second_carry{worker} = %initial) -> (f32, f32) {{')
        for line in loop.lines:
            element.raw('  ' + line.strip())
        element.raw(f'  scf.yield %first_next{worker}, %second_next{worker} : f32, f32')
        element.raw('}')

    first, second = '%u0', '%v0'
    for worker in range(1, workers):
        first = element.op(f'first_join{worker}', f'arith.addf {first}, %u{worker} : f32')
        second = element.op(f'second_join{worker}', f'arith.addf {second}, %v{worker} : f32')
    element.op('shifted_mean', f'arith.divf {first}, %count : f32')
    element.op('averaged_square', f'arith.divf {second}, %count : f32')
    element.op('mean_square', 'arith.mulf %shifted_mean, %shifted_mean : f32')
    element.op('raw_variance', 'arith.subf %averaged_square, %mean_square : f32')
    element.op('nonpositive', 'arith.cmpf ole, %raw_variance, %initial : f32')
    element.op('clamped_variance', 'arith.select %nonpositive, %initial, %raw_variance : f32')
    element.op('radicand', 'arith.addf %clamped_variance, %eps : f32')
    element.op('root', 'math.sqrt %radicand : f32')
    element.op('average', f'arith.addf {anchor}, %shifted_mean : f32')
    element.op('variance_sum', 'arith.mulf %clamped_variance, %count : f32')
    element.op('unbiased', 'arith.divf %variance_sum, %degrees : f32')
    for state, statistic in [('mean', '%average'), ('var', '%unbiased')]:
        prior = element.op(f'old_{state}', f'memref.load %running_{state}[%column] : memref<{columns}xf32>')
        kept = element.op(f'kept_{state}', f'arith.mulf {prior}, %keep : f32')
        moving = element.op(f'moving_{state}', f'arith.mulf {statistic}, %momentum : f32')
        element.op(f'updated_{state}', f'arith.addf {kept}, {moving} : f32')
    for name, value in [('mean', '%average'), ('variance', '%raw_variance'), ('denom', '%root'),
                        ('new_running_mean', '%updated_mean'), ('new_running_var', '%updated_var')]:
        element.raw(f'memref.store {value}, %{name}[%out_index] : memref<{columns}xf32>')

    body = root.text() + f'''      scf.for %group = %zero to %finish step %one {{
        %output_base = arith.muli %group, %width : index
        scf.for %column = %zero to %width step %one {{
{element.text()}        }}
      }}
'''
    arguments = [f'%{name}: memref<{size}xf32>' for name, size, _ in allocations] + ['%finish: index']
    bindings = [name for name, _, _ in allocations] + [('scalar', 'finish')]
    contract = buffer_contract([(size, writable) for _, size, writable in allocations], 1)
    schedule = [('loop.map_output_folds_tiled', [len(root.lines)], [1, block, -(-columns // block)], ['static_launch'])]
    finish = Stage('shifted_moment_finish', module('shifted_moment_finish', arguments, body), contract, bindings, schedule)
    pipeline = PipelineSpec([Allocation(name, size) for name, size, _ in allocations],
                            [('tiles', 0), ('finish', 0)], [*leaves.stages, finish])
    pipeline.full = {'tiles': shifted.TILES, 'finish': 1}
    pipeline.consistent = lambda values: values['finish'] == 0 or values['tiles'] == shifted.TILES
    return pipeline
