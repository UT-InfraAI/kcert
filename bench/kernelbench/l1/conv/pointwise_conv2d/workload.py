"""Pinned pointwise 2D convolution (KernelBench L1 #87) as a TF32 Conv1d with one tap.

A 1x1 Conv2d on contiguous NCHW data is the Conv1d of contraction.tf32_mma (#366) with
kernel width 1 over the flattened spatial length L = H*W: row r = b*OC + oc reads weight row
r mod OC in the original [OC, IC, 1, 1] layout, and output (r, j) applies IC FP32 FMAs from +0,
acc = fma(rna(w[oc, ic]), rna(x[b, ic, j]), acc), in increasing ic, where rna is tf32-rna/v1
(NaN to 0x7fc00000, every other word to (bits + 0x1000) & 0xffffe000) spelled as integer
operations. The input, weight and output views keep the original layouts; nothing is copied.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '87_conv_pointwise_2D.py'
BATCH, IN_CHANNELS, OUT_CHANNELS, HEIGHT, WIDTH = 16, 64, 128, 1024, 1024
LENGTH = HEIGHT * WIDTH
ROWS = BATCH * OUT_CHANNELS
WEIGHT_SEED = 42  # KernelBench eval.set_seed(seed_num=42) before Model construction
GUARD = 4096
POISON = 0xA5
INPUT, WEIGHT, OUTPUT, COUNT = 0, 1, 2, 3
POLICY = 'a100-tf32-mma/v1'
PASS = 'contraction.tf32_mma'
# Small checked capacity: (rows, out_channels, in_channels, length); two batches, a partial 64-column tile.
SMALL = (32, 16, 8, 70)

RNA = '''            %{v}b = arith.bitcast %{v} : f32 to i32
            %{v}m = arith.andi %{v}b, %magnitude : i32
            %{v}n = arith.cmpi ugt, %{v}m, %infinity : i32
            %{v}a = arith.addi %{v}b, %half : i32
            %{v}k = arith.andi %{v}a, %keep : i32
            %{v}s = arith.select %{v}n, %canonical, %{v}k : i32
            %{v}r = arith.bitcast %{v}s : i32 to f32
'''


def sizes(rows, out_channels, in_channels, length, kernel=1):
    batches = (rows + out_channels - 1) // out_channels
    return batches * in_channels * length, out_channels * in_channels * kernel, rows * (length - kernel + 1)


def source(rows, out_channels, in_channels, length, kernel=1, rounded=True):
    """The TF32 Conv1d source of #366 (``rounded``) or its strict FP32 counterpart."""
    inputs, weights, outputs = sizes(rows, out_channels, in_channels, length, kernel)
    body = (RNA.format(v='w') + RNA.format(v='x')) if rounded else ''
    operands = '%wr, %xr' if rounded else '%w, %x'
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @conv1d(%input: memref<{inputs}xf32>, %weight: memref<{weights}xf32>, %output: memref<{outputs}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %out_channels = arith.constant {out_channels} : index
      %length = arith.constant {length} : index
      %batch_stride = arith.constant {in_channels * length} : index
      %out_length = arith.constant {length - kernel + 1} : index
      %terms = arith.constant {in_channels * kernel} : index
      %kernel_width = arith.constant {kernel} : index
      %zero_float = arith.constant 0.0 : f32
      %magnitude = arith.constant 2147483647 : i32
      %infinity = arith.constant 2139095040 : i32
      %half = arith.constant 4096 : i32
      %keep = arith.constant -8192 : i32
      %canonical = arith.constant 2143289344 : i32
      scf.for %r = %zero to %rows step %one {{
        %batch = arith.divui %r, %out_channels : index
        %channel = arith.remui %r, %out_channels : index
        %base = arith.muli %batch, %batch_stride : index
        %weight_base = arith.muli %channel, %terms : index
        %out_base = arith.muli %r, %out_length : index
        scf.for %position = %zero to %out_length step %one {{
          %sum = scf.for %t = %zero to %terms step %one iter_args(%acc = %zero_float) -> (f32) {{
            %ic = arith.divui %t, %kernel_width : index
            %tap = arith.remui %t, %kernel_width : index
            %row = arith.muli %ic, %length : index
            %column = arith.addi %position, %tap : index
            %local = arith.addi %row, %column : index
            %address = arith.addi %base, %local : index
            %x = memref.load %input[%address] : memref<{inputs}xf32>
            %weight_index = arith.addi %weight_base, %t : index
            %w = memref.load %weight[%weight_index] : memref<{weights}xf32>
{body}            %next = math.fma {operands}, %acc : f32
            scf.yield %next : f32
          }}
          %out_index = arith.addi %out_base, %position : index
          memref.store %sum, %output[%out_index] : memref<{outputs}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def contract(rows, out_channels, in_channels, length, kernel=1):
    """Every row prefix up to capacity; initialized readonly input and weight; output separated from both."""
    inputs, weights, _ = sizes(rows, out_channels, in_channels, length, kernel)

    def readable(argument, elements):
        return {'argument': argument, 'alignment': 4, 'readable': True, 'writable': False,
                'initialized': [{'start': ['view_offset', argument], 'length': ['constant', elements * 4]}]}
    return {'schema': 'kcert.source-contract/v1', 'scalars': [{'argument': COUNT, 'lower': 0, 'upper': rows}],
            'buffers': [readable(INPUT, inputs), readable(WEIGHT, weights),
                        {'argument': OUTPUT, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[INPUT, OUTPUT], [WEIGHT, OUTPUT]]}


def witness(rows, out_channels, in_channels, length, kernel=1):
    """Zero active rows; only establishes satisfiability."""
    inputs, weights, outputs = sizes(rows, out_channels, in_channels, length, kernel)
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


def fixture(rows=SMALL[0], out_channels=SMALL[1], in_channels=SMALL[2], length=SMALL[3], rounded=True):
    return (source(rows, out_channels, in_channels, length, rounded=rounded),
            contract(rows, out_channels, in_channels, length), witness(rows, out_channels, in_channels, length))


def original_fixture(rounded=True):
    return fixture(ROWS, OUT_CHANNELS, IN_CHANNELS, LENGTH, rounded=rounded)


def pinned_problem():
    upstream = PACKAGE / 'upstream'
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    return {'schema': 'kcert.kernelbench-problem/v1',
        'problem_id': 'kernelbench/level1/87_conv_pointwise_2D',
        'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
            'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
            'source_path': 'KernelBench/level1/' + UPSTREAM, 'source_sha256': digest(upstream / UPSTREAM),
            'license': 'MIT', 'license_sha256': digest(upstream / 'LICENSE'),
            'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(upstream / 'eval.py')},
        'benchmark': {'dtype': 'float32', 'input_shape': [BATCH, IN_CHANNELS, HEIGHT, WIDTH],
            'weight_shape': [OUT_CHANNELS, IN_CHANNELS, 1, 1], 'output_shape': [BATCH, OUT_CHANNELS, HEIGHT, WIDTH],
            'module': 'nn.Conv2d(64, 128, kernel_size=1, stride=1, padding=0, bias=False)',
            'input_distribution': 'torch.rand (uniform [0,1))',
            'weight_state': f'default nn.Conv2d initialization on the CPU after torch.manual_seed({WEIGHT_SEED}) and torch.cuda.manual_seed({WEIGHT_SEED}), as eval.set_seed(seed_num=42); then moved to the device',
            'input_bytes': BATCH * IN_CHANNELS * LENGTH * 4, 'output_bytes': ROWS * LENGTH * 4,
            'fma_count': ROWS * LENGTH * IN_CHANNELS,
            'pinned_precision_modes': {
                'evaluator_sets': 'nothing: no allow_tf32, cudnn.benchmark, cudnn.deterministic or float32 matmul precision setting anywhere in KernelBench 423217d9',
                'torch.backends.cudnn.allow_tf32': True, 'torch.backends.cudnn.conv.fp32_precision': 'tf32',
                'torch.backends.cuda.matmul.allow_tf32': False, 'torch.backends.cudnn.benchmark': False,
                'torch.backends.cudnn.deterministic': False,
                'consequence': 'eager cuDNN dispatches cutlass_80_tensorop_s1688gemm_256x64_16x4_nn_align4 (TF32 tensor cores, m16n8k8); warmed torch.compile wraps cutlass_80_tensorop_s1688gemm_128x128_16x5_tn_align4 in two Triton layout copies'},
            'secondary_precision_modes': {'torch.backends.cudnn.allow_tf32': False,
                'consequence': 'cuDNN _5x_cudnn_ampere_scudnn_128x64_relu_interior_nn_v1 (FP32 SIMT)'}},
        'numerical_contract': {'source': 'per output, a +0 FP32 accumulator updated by 64 single-rounding FP32 FMAs acc = fma(rna(w[oc,ic]), rna(x[b,ic,h,w]), acc) in increasing ic, rna = tf32-rna/v1',
            'policy': POLICY,
            'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
            'pytorch_correspondence': 'Measured, not proved: under the pinned defaults the reference runs TF32 tensor cores; the strict FP32 result (TF32 off) fails the pinned criterion against it on 315,616,397 of 2,147,483,648 outputs (seed 42 input).',
            'boundary': 'source_api_tf32_mma_refinement bounds every native word against the TF32 source chain; no universal PyTorch equivalence is claimed.'},
        'formal_scope': {'small_source_capacity': dict(zip(('rows', 'out_channels', 'in_channels', 'length'), SMALL)),
            'full_fixture_generator': 'workload.original_fixture', 'source': 'source.mlir', 'contract': 'contract.json',
            'kernel_specific_production_proofs': False}}


def save_fixture(directory=PACKAGE, shape=SMALL):
    src, con, wit = fixture(*shape)
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'source.mlir').write_bytes(src)
    for name, value in (('contract.json', con), ('witness.json', wit)):
        (directory / name).write_text(json.dumps(value, indent=2) + '\n')


if __name__ == '__main__':
    save_fixture()
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
