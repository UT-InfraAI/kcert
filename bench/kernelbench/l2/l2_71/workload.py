"""Level 2 #71: ordered FP32 convolution, channel bias, division and LeakyReLU."""
from bench.kernelbench.l1.conv.conv_standard import workload as standard
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage, buffer_contract

PROBLEM = 71
BATCH, IC, OC = 128, 8, 64
SPATIAL, KERNEL = (128, 128), (3, 3)
TILE = (64, 64, 40, 16, 64, 2, 1)
CONV_PASS = 'contraction.ordered_fp32_conv'
FUSED_PASS = 'contraction.ordered_fp32_conv_epilogue'
SLOPE = '0x3C23D70A'  # Binary32 representation of the Model's 0.01.


def geometry(batches=BATCH, ic=IC, oc=OC, spatial=SPATIAL):
    return standard.Conv(batches * oc, oc, ic, spatial, KERNEL, bias=True)


def epilogue_operations(prefix, value, bias, zero, divisor, slope):
    """Strict FP32 instructions used by the serial and split source templates."""
    return [
        f'%{prefix}_bias = arith.addf {value}, {bias} : f32',
        f'%{prefix}_div = arith.divf %{prefix}_bias, {divisor} : f32',
        f'%{prefix}_pos = arith.cmpf ogt, %{prefix}_div, {zero} : f32',
        f'%{prefix}_neg = arith.mulf %{prefix}_div, {slope} : f32',
        f'%{prefix}_out = arith.select %{prefix}_pos, %{prefix}_div, %{prefix}_neg : f32',
    ]


def conv_source(g, *, epilogue):
    """The standard ordered fold with the single visible store at the source's tail."""
    text = standard.source(g, rounded=False).decode()
    bias_load = f'          %bias_value = memref.load %bias[%channel] : memref<{g.oc}xf32>\n'
    bias_add = '          %biased = arith.addf %sum, %bias_value : f32\n'
    store = 'memref.store %biased, %output[%out_index]'
    assert text.count(bias_load + bias_add) == text.count(store) == 1
    if not epilogue:
        return text.replace(bias_load + bias_add, '').replace(store, store.replace('%biased', '%sum')).encode()
    constants = ('      %ep_divisor = arith.constant 2.0 : f32\n'
                 f'      %ep_slope = arith.constant {SLOPE} : f32\n')
    operations = epilogue_operations('ep', '%sum', '%bias_value', '%zero_float', '%ep_divisor', '%ep_slope')
    return (text.replace('      scf.for %r =', constants + '      scf.for %r =', 1)
            .replace(bias_add, ''.join('          ' + operation + '\n' for operation in operations))
            .replace(store, store.replace('%biased', '%ep_out')).encode())


def split_epilogue_source(g):
    operations = '\n'.join('        ' + operation for operation in epilogue_operations(
        'ep', '%value', '%channel_bias', '%zero_float', '%ep_divisor', '%ep_slope'))
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @epilogue(%conv: memref<{g.outputs}xf32>, %bias: memref<{g.oc}xf32>, %out: memref<{g.outputs}xf32>, %count: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %plane = arith.constant {g.out_plane} : index
      %channels = arith.constant {g.oc} : index
      %zero_float = arith.constant 0.0 : f32
      %ep_divisor = arith.constant 2.0 : f32
      %ep_slope = arith.constant {SLOPE} : f32
      scf.for %i = %zero to %count step %one {{
        %row = arith.divui %i, %plane : index
        %channel = arith.remui %row, %channels : index
        %value = memref.load %conv[%i] : memref<{g.outputs}xf32>
        %channel_bias = memref.load %bias[%channel] : memref<{g.oc}xf32>
{operations}
        memref.store %ep_out, %out[%i] : memref<{g.outputs}xf32>
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


class SplitSpec(PipelineSpec):
    def consistent(self, values):
        return values['count'] == values['rows'] * self.geometry.out_plane


def spec(batches=BATCH, ic=IC, oc=OC, spatial=SPATIAL, tile=TILE, fused=True):
    g = geometry(batches, ic, oc, spatial)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights), Allocation('bias', g.oc),
                   Allocation('out', g.outputs)]
    if fused:
        stage = Stage('fused_conv_epilogue', conv_source(g, epilogue=True), standard.contract(g),
                      ['x', 'w', 'bias', 'out', ('scalar', 'rows')], [(FUSED_PASS, [], list(tile), [])], b'%kce_')
        result = PipelineSpec(allocations, [('rows', g.rows)], [stage])
        result.geometry, result.rows_capacity = g, g.rows
        return result
    allocations.insert(3, Allocation('conv', g.outputs))
    conv = Stage('ordered_conv', conv_source(g, epilogue=False), standard.contract(g),
                 ['x', 'w', 'bias', 'conv', ('scalar', 'rows')], [(CONV_PASS, [], list(tile), [])], b'%kgt_cp0')
    epilogue = Stage('epilogue', split_epilogue_source(g),
                     buffer_contract([(g.outputs, False), (g.oc, False), (g.outputs, True)], g.outputs),
                     ['conv', 'bias', 'out', ('scalar', 'count')],
                     [('loop.parallelize', [7], [min(65535, (g.outputs + 255) // 256), 256], []),
                      ('loop.vectorize', [14], [4], [])])
    result = SplitSpec(allocations, [('rows', g.rows), ('count', g.outputs)], [conv, epilogue])
    result.geometry, result.rows_capacity = g, g.rows
    return result
