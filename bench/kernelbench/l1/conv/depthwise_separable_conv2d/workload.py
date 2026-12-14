"""Pinned depthwise-separable 2D convolution (KernelBench L1 #86) as two public sources.

Stage 1 (exact policy) is the 3x3 depthwise convolution with padding 1. Plane p = b*C + c reads
weight row p mod C in the original [C, 1, 3, 3] layout. Output (p, oh, ow) starts from +0 and,
for each tap (kh outer, kw inner), applies acc = fma(w[c,kh,kw], x[p, oh+kh-1, ow+kw-1], acc)
only when that input position lies inside the plane; a tap outside the plane leaves acc
unchanged (an arith.select between the FMA and the carry). The load row and column are
(oh+kh+H-1) mod H and (ow+kw+W-1) mod W, which equal oh+kh-1 and ow+kw-1 for every inside tap
and stay in the plane for the discarded ones. This is the loop of PyTorch's conv_depthwise2d_forward_kernel, which skips padded taps.

Stage 2 (a100-tf32-mma/v1) is the pointwise 1x1 convolution, the KW=1 TF32 Conv1d source of
the #87 package over L = H*W, reading stage 1's output in place.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

from bench.kernelbench.l1.conv.pointwise_conv2d import workload as pointwise

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '86_conv_depthwise_separable_2D.py'
BATCH, IN_CHANNELS, OUT_CHANNELS, HEIGHT, WIDTH, KERNEL, PADDING = 16, 64, 128, 512, 512, 3, 1
PLANES = BATCH * IN_CHANNELS
ROWS = BATCH * OUT_CHANNELS
LENGTH = HEIGHT * WIDTH
WEIGHT_SEED = 42
GUARD = 4096
POISON = 0xA5
INPUT, WEIGHT, OUTPUT, COUNT = 0, 1, 2, 3
POLICY = pointwise.POLICY
# Small checked capacity (batches, in_channels, out_channels, height, width): the pointwise stage
# needs OC a multiple of 16 and IC a multiple of 8; H*W = 70 leaves a partial 64-column tile.
SMALL = (2, 8, 16, 5, 14)


def depthwise_sizes(planes, channels, height, width):
    return planes * height * width, channels * KERNEL * KERNEL, planes * height * width


def depthwise_source(planes, channels, height, width):
    inputs, weights, outputs = depthwise_sizes(planes, channels, height, width)
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @depthwise_conv2d(%input: memref<{inputs}xf32>, %weight: memref<{weights}xf32>, %output: memref<{outputs}xf32>, %planes: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %channels = arith.constant {channels} : index
      %height = arith.constant {height} : index
      %width = arith.constant {width} : index
      %height_less_one = arith.constant {height - 1} : index
      %width_less_one = arith.constant {width - 1} : index
      %plane = arith.constant {height * width} : index
      %taps = arith.constant {KERNEL * KERNEL} : index
      %kernel_width = arith.constant {KERNEL} : index
      %zero_float = arith.constant 0.0 : f32
      scf.for %p = %zero to %planes step %one {{
        %base = arith.muli %p, %plane : index
        %channel = arith.remui %p, %channels : index
        %weight_base = arith.muli %channel, %taps : index
        scf.for %position = %zero to %plane step %one {{
          %sum = scf.for %tap = %zero to %taps step %one iter_args(%acc = %zero_float) -> (f32) {{
            %out_h = arith.divui %position, %width : index
            %out_w = arith.remui %position, %width : index
            %kh = arith.divui %tap, %kernel_width : index
            %kw = arith.remui %tap, %kernel_width : index
            %padded_row = arith.addi %out_h, %kh : index
            %padded_column = arith.addi %out_w, %kw : index
            %row_low = arith.cmpi uge, %padded_row, %one : index
            %row_high = arith.cmpi ule, %padded_row, %height : index
            %row_inside = arith.andi %row_low, %row_high : i1
            %column_low = arith.cmpi uge, %padded_column, %one : index
            %column_high = arith.cmpi ule, %padded_column, %width : index
            %column_inside = arith.andi %column_low, %column_high : i1
            %inside = arith.andi %row_inside, %column_inside : i1
            %row_shifted = arith.addi %padded_row, %height_less_one : index
            %column_shifted = arith.addi %padded_column, %width_less_one : index
            %row = arith.remui %row_shifted, %height : index
            %column = arith.remui %column_shifted, %width : index
            %row_base = arith.muli %row, %width : index
            %local = arith.addi %row_base, %column : index
            %address = arith.addi %base, %local : index
            %x = memref.load %input[%address] : memref<{inputs}xf32>
            %weight_index = arith.addi %weight_base, %tap : index
            %w = memref.load %weight[%weight_index] : memref<{weights}xf32>
            %product = math.fma %w, %x, %acc : f32
            %next = arith.select %inside, %product, %acc : f32
            scf.yield %next : f32
          }}
          %out_index = arith.addi %base, %position : index
          memref.store %sum, %output[%out_index] : memref<{outputs}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def _readable(argument, elements):
    return {'argument': argument, 'alignment': 4, 'readable': True, 'writable': False,
            'initialized': [{'start': ['view_offset', argument], 'length': ['constant', elements * 4]}]}


def depthwise_contract(planes, channels, height, width):
    inputs, weights, _ = depthwise_sizes(planes, channels, height, width)
    return {'schema': 'kcert.source-contract/v1', 'scalars': [{'argument': COUNT, 'lower': 0, 'upper': planes}],
            'buffers': [_readable(INPUT, inputs), _readable(WEIGHT, weights),
                        {'argument': OUTPUT, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[INPUT, OUTPUT], [WEIGHT, OUTPUT]]}


def depthwise_witness(planes, channels, height, width):
    inputs, weights, outputs = depthwise_sizes(planes, channels, height, width)
    record = {'arguments': [{'allocation': 0, 'extent': inputs}, {'allocation': 1, 'extent': weights},
                            {'allocation': 2, 'extent': outputs}, {'integer': 0}],
              'allocations': [], 'windows': []}
    for identity, elements in enumerate((inputs, weights, outputs)):
        size = elements * 4
        record['allocations'].append({'identity': identity, 'base': (identity + 1) * 0x1000000000,
            'virtual_base': (identity + 1) * 0x1000000000, 'size': size + GUARD, 'live': True,
            'readable': identity != OUTPUT, 'writable': identity == OUTPUT,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': [POISON if identity == OUTPUT else 0]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [POISON]}}]}})
        record['windows'].extend({'identity': identity, 'start': start, 'count': 16} for start in (0, size))
    return record


def stages(batches=SMALL[0], in_channels=SMALL[1], out_channels=SMALL[2], height=SMALL[3], width=SMALL[4]):
    """(source, contract, witness) of the depthwise stage and of the pointwise stage."""
    planes = batches * in_channels
    first = (depthwise_source(planes, in_channels, height, width), depthwise_contract(planes, in_channels, height, width),
             depthwise_witness(planes, in_channels, height, width))
    second = pointwise.fixture(batches * out_channels, out_channels, in_channels, height * width)
    return first, second


def original_stages():
    return stages(BATCH, IN_CHANNELS, OUT_CHANNELS, HEIGHT, WIDTH)


def pinned_problem():
    upstream = PACKAGE / 'upstream'
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    return {'schema': 'kcert.kernelbench-problem/v1',
        'problem_id': 'kernelbench/level1/86_conv_depthwise_separable_2D',
        'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
            'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
            'source_path': 'KernelBench/level1/' + UPSTREAM, 'source_sha256': digest(upstream / UPSTREAM),
            'license': 'MIT', 'license_sha256': digest(upstream / 'LICENSE'),
            'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(upstream / 'eval.py')},
        'benchmark': {'dtype': 'float32', 'input_shape': [BATCH, IN_CHANNELS, HEIGHT, WIDTH],
            'weight_shapes': {'depthwise': [IN_CHANNELS, 1, KERNEL, KERNEL], 'pointwise': [OUT_CHANNELS, IN_CHANNELS, 1, 1]},
            'output_shape': [BATCH, OUT_CHANNELS, HEIGHT, WIDTH],
            'module': 'nn.Conv2d(64, 64, 3, stride=1, padding=1, dilation=1, groups=64, bias=False) then nn.Conv2d(64, 128, kernel_size=1, bias=False)',
            'input_distribution': 'torch.rand (uniform [0,1))',
            'weight_state': f'default nn.Conv2d initialization on the CPU after torch.manual_seed({WEIGHT_SEED}) and torch.cuda.manual_seed({WEIGHT_SEED}), as eval.set_seed(seed_num=42); then moved to the device',
            'input_bytes': BATCH * IN_CHANNELS * LENGTH * 4, 'intermediate_bytes': BATCH * IN_CHANNELS * LENGTH * 4,
            'output_bytes': ROWS * LENGTH * 4,
            'pinned_precision_modes': {
                'evaluator_sets': 'nothing: no allow_tf32, cudnn.benchmark, cudnn.deterministic or float32 matmul precision setting anywhere in KernelBench 423217d9',
                'torch.backends.cudnn.allow_tf32': True, 'torch.backends.cuda.matmul.allow_tf32': False,
                'torch.backends.cudnn.benchmark': False, 'torch.backends.cudnn.deterministic': False,
                'depthwise_stage': 'at::native conv_depthwise2d_forward_kernel<3> (PyTorch native FP32 FMA kernel, not cuDNN; unaffected by allow_tf32)',
                'pointwise_stage': 'cuDNN cutlass_80_tensorop_s1688gemm_256x64_16x4_nn_align4 (TF32 tensor cores)'},
            'secondary_precision_modes': {'torch.backends.cudnn.allow_tf32': False,
                'consequence': 'pointwise stage on cuDNN _5x_cudnn_ampere_scudnn_128x64_relu_interior_nn_v1 (FP32 SIMT); depthwise stage unchanged'}},
        'numerical_contract': {
            'depthwise_source': 'per output, a +0 FP32 accumulator and the 9 taps in (kh, kw) order; an in-plane tap applies acc = fma(w, x, acc), a padded tap leaves acc unchanged',
            'pointwise_source': 'per output, 64 single-rounding FP32 FMAs acc = fma(rna(w[oc,ic]), rna(d[b,ic,h,w]), acc) in increasing ic, rna = tf32-rna/v1, on the depthwise output d',
            'policies': {'depthwise': 'exact', 'pointwise': POLICY},
            'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
            'boundary': 'The depthwise stage is compared bitwise with PyTorch; the pointwise stage carries the source_api_tf32_mma_refinement budget; no universal PyTorch equivalence is claimed.'},
        'formal_scope': {'small_source_capacity': dict(zip(('batches', 'in_channels', 'out_channels', 'height', 'width'), SMALL)),
            'full_fixture_generator': 'workload.original_stages',
            'sources': ['depthwise.mlir', 'pointwise.mlir'], 'kernel_specific_production_proofs': False}}


def save_fixture(directory=PACKAGE, shape=SMALL):
    directory.mkdir(parents=True, exist_ok=True)
    for name, (src, con, wit) in zip(('depthwise', 'pointwise'), stages(*shape)):
        (directory / f'{name}.mlir').write_bytes(src)
        (directory / f'{name}.contract.json').write_text(json.dumps(con, indent=2) + '\n')
        (directory / f'{name}.witness.json').write_text(json.dumps(wit, indent=2) + '\n')


if __name__ == '__main__':
    save_fixture()
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
