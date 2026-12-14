"""Two checked convolution tails matching the pinned CUDA activation graphs."""
from bench.kernelbench.l1.conv.conv_standard import workload as standard
from bench.kernelbench.l2.l2_71.workload import FUSED_PASS, TILE, geometry
from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec, Stage

PROBLEMS = (57, 69)
THREE = '0x40400000'
SIXTH = '0x3E2AAAAB'
UPPER = {57: '0x3F800000', 69: '0x40C00000'}
DIRECT_PASS = 'contraction.tf32_row_conv_epilogue'
DIRECT_RELATION = 'tf32-row-conv-epilogue-output-budget/v1'


def tail(number):
    """The exact rounded, two-operand arithmetic and ordered selections."""
    if number == 57:
        return [
            '%h0 = arith.cmpf ole, %biased, %zero_float : f32',
            '%h1 = arith.select %h0, %zero_float, %biased : f32',
            '%h2 = arith.addf %h1, %ep_three : f32',
            '%h3 = arith.mulf %h2, %ep_sixth : f32',
            '%h4 = arith.cmpf ogt, %zero_float, %h3 : f32',
            '%h5 = arith.select %h4, %zero_float, %h3 : f32',
            '%h6 = arith.cmpf ogt, %h5, %ep_upper : f32',
            '%h7 = arith.select %h6, %ep_upper, %h5 : f32',
            '%h8 = arith.mulf %h1, %h7 : f32',
        ]
    if number == 69:
        return [
            '%h0 = arith.addf %biased, %ep_three : f32',
            '%h1 = arith.cmpf ogt, %zero_float, %h0 : f32',
            '%h2 = arith.select %h1, %zero_float, %h0 : f32',
            '%h3 = arith.cmpf ogt, %h2, %ep_upper : f32',
            '%h4 = arith.select %h3, %ep_upper, %h2 : f32',
            '%h5 = arith.mulf %biased, %h4 : f32',
            '%h6 = arith.mulf %h5, %ep_sixth : f32',
            '%h7 = arith.cmpf ole, %h6, %zero_float : f32',
            '%h8 = arith.select %h7, %zero_float, %h6 : f32',
        ]
    raise ValueError(f'unsupported HardSwish problem {number}')


def source(g, number, *, rounded=False):
    text = standard.source(g, rounded=rounded).decode()
    constants = (f'      %ep_three = arith.constant {THREE} : f32\n'
                 f'      %ep_sixth = arith.constant {SIXTH} : f32\n'
                 f'      %ep_upper = arith.constant {UPPER[number]} : f32\n')
    index = '%out_index = arith.addi %out_base, %position : index\n          '
    publication = 'memref.store %biased, %output[%out_index]'
    assert text.count(index + publication) == 1
    operations = ''.join(operation + '\n          ' for operation in tail(number))
    return (text.replace('      scf.for %r =', constants + '      scf.for %r =', 1)
            .replace(index + publication, operations + index + publication.replace('%biased', '%h8')).encode())


def spec(number, batches=128, ic=8, oc=64, spatial=(128, 128), tile=TILE, *, direct_tf32=False, grid=132):
    g = geometry(batches, ic, oc, spatial)
    allocations = [Allocation('x', g.inputs), Allocation('w', g.weights),
                   Allocation('bias', g.oc), Allocation('out', g.outputs)]
    bindings = ['x', 'w', 'bias', 'out', ('scalar', 'rows')]
    if direct_tf32:
        contract = standard.premised_contract(g)
        rounded_operands = (g.arguments['input'], g.arguments['weight'])
        for buffer in contract['buffers']:
            if buffer['argument'] in rounded_operands:
                buffer['alignment'] = 16
        stage = Stage('direct_tf32_conv_epilogue', source(g, number, rounded=True), contract,
                      bindings, [(DIRECT_PASS, [], [grid], [])], b'%ktg_d0_0_0_0ech')
        stage.policy = standard.POLICY
        stage.producers = ['caller', 'caller', 'caller', None, None]
    else:
        stage = Stage('fused_conv_epilogue', source(g, number), standard.contract(g),
                      bindings, [(FUSED_PASS, [], list(tile), [])], b'%kce_upper')
    result = PipelineSpec(allocations, [('rows', g.rows)], [stage])
    result.geometry, result.rows_capacity = g, g.rows
    return result
