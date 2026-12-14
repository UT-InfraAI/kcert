"""Pinned FP32 RMSNorm over the feature dimension as one ordinary KDSL source.

For every batch ``n`` and spatial position ``p`` (the flattened ``(h, w)``
index), the source computes

    total = sum_f x[n, f, p]^2          (increasing f, from +0, one rounding per op)
    rms   = sqrt(total / F + eps)        (strict FP32 division, addition, sqrt)
    out[n, f, p] = x[n, f, p] / rms      (one strict FP32 division per feature)

The spatial positions are the columns of each batch.  The feature stores are
written out explicitly, one per feature, so every output element of an owner
``(n, p)`` is a separate store at ``n*F*P + f*P + p``.
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import struct

BATCHES, FEATURES, HEIGHT, WIDTH = 112, 64, 512, 512
COLUMNS = HEIGHT * WIDTH
EPS_BITS = 0x3727C5AC  # FP32 nearest-even rounding of the Python float 1e-5
PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '36_RMSNorm_.py'
GUARD = 16
POISON = 0xA5


def fp32_literal(value):
    bits = struct.unpack('<I', struct.pack('<f', value))[0]
    if struct.unpack('<f', struct.pack('<I', bits))[0] != value:
        raise ValueError('value is not exactly representable in FP32')
    return f'0x{bits:08X}'


def source(batches=2, features=4, columns=5, name='rmsnorm'):
    """The fused source for static capacity ``[batches, features, columns]``."""
    if min(batches, features, columns) < 1:
        raise ValueError('positive static capacities required')
    elements = batches * features * columns
    memref = f'memref<{elements}xf32>'
    offsets = ''.join(f'      %feature_offset_{f} = arith.constant {f * columns} : index\n' for f in range(1, features))
    stores = []
    for f in range(features):
        if f == 0:
            stores.append(f'          %index_0 = arith.addi %base, %column : index\n')
        else:
            stores.append(f'          %feature_base_{f} = arith.addi %base, %feature_offset_{f} : index\n'
                          f'          %index_{f} = arith.addi %feature_base_{f}, %column : index\n')
        stores.append(f'          %value_{f} = memref.load %input[%index_{f}] : {memref}\n'
                      f'          %normalized_{f} = arith.divf %value_{f}, %rms : f32\n'
                      f'          memref.store %normalized_{f}, %output[%index_{f}] : {memref}\n')
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}(%input: {memref}, %output: {memref}, %batches: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %features = arith.constant {features} : index
      %columns = arith.constant {columns} : index
      %batch_pitch = arith.constant {features * columns} : index
      %initial = arith.constant 0.0 : f32
      %count = arith.constant {fp32_literal(float(features))} : f32
      %eps = arith.constant 0x{EPS_BITS:08X} : f32
{offsets}      scf.for %batch = %zero to %batches step %one {{
        %base = arith.muli %batch, %batch_pitch : index
        scf.for %column = %zero to %columns step %one {{
          %total = scf.for %feature = %zero to %features step %one iter_args(%acc = %initial) -> (f32) {{
            %offset = arith.muli %feature, %columns : index
            %feature_base = arith.addi %base, %offset : index
            %index = arith.addi %feature_base, %column : index
            %x = memref.load %input[%index] : {memref}
            %square = arith.mulf %x, %x : f32
            %next = arith.addf %acc, %square : f32
            scf.yield %next : f32
          }}
          %mean = arith.divf %total, %count : f32
          %shifted = arith.addf %mean, %eps : f32
          %rms = math.sqrt %shifted : f32
{''.join(stores)}        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


# Source sites: the prefix has 8 + (features - 1) instructions; the batch loop follows.
def batch_loop(features):
    return [8 + features - 1]


def feature_fold(features):
    return batch_loop(features) + [1, 0]


def contract(batches=2, features=4, columns=5):
    elements = batches * features * columns
    return {'schema': 'kcert.source-contract/v1',
            'scalars': [{'argument': 2, 'lower': 0, 'upper': batches}],
            'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                         'initialized': [{'start': ['view_offset', 0], 'length': ['constant', elements * 4]}]},
                        {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
            'separations': [[0, 1]]}


def witness(batches=2, features=4, columns=5):
    """Compact witness: zero active batches establishes satisfiability; the contract allows every prefix."""
    elements = batches * features * columns
    result = {'arguments': [{'allocation': 0, 'extent': elements}, {'allocation': 1, 'extent': elements}, {'integer': 0}],
              'allocations': [], 'windows': []}
    for identity in (0, 1):
        size = elements * 4
        result['allocations'].append({
            'identity': identity, 'base': (identity + 1) * 0x1000000000, 'virtual_base': (identity + 1) * 0x1000000000,
            'size': size + GUARD, 'live': True, 'readable': identity == 0, 'writable': identity == 1,
            'buffer': {'kind': 'segments', 'segments': [
                {'size': size, 'buffer': {'kind': 'pattern', 'bytes': [0 if identity == 0 else POISON]}},
                {'size': GUARD, 'buffer': {'kind': 'pattern', 'bytes': [POISON]}}]}})
        result['windows'].extend({'identity': identity, 'start': start, 'count': 16} for start in (0, size))
    return result


def fixture(batches=2, features=4, columns=5):
    return source(batches, features, columns), contract(batches, features, columns), witness(batches, features, columns)


def small_caller(base_witness, values, batches):
    """A dense caller with the given input words, a poisoned output and 16-byte tails."""
    caller = copy.deepcopy(base_witness)
    caller.pop('windows', None)
    caller['arguments'][-1]['integer'] = batches
    for identity, allocation in enumerate(caller['allocations']):
        allocation.pop('buffer')
        if identity == 0:
            allocation['bytes'] = list(struct.pack(f'<{len(values)}f', *values) + bytes([POISON]) * GUARD)
        else:
            allocation['bytes'] = [POISON] * allocation['size']
    return caller


def ordered_rmsnorm(values, batches, features, columns):
    """Independent NumPy oracle of the source trace: every operation rounds once in FP32."""
    import numpy as np
    data = np.asarray(values, dtype='<f4').reshape(-1, features, columns)[:batches]
    eps = np.array([EPS_BITS], dtype='<u4').view('<f4')[0]
    total = np.zeros((batches, columns), dtype='<f4')
    with np.errstate(over='ignore', invalid='ignore', under='ignore', divide='ignore'):
        for f in range(features):
            square = np.multiply(data[:, f, :], data[:, f, :], dtype='<f4')
            np.add(total, square, out=total)
        mean = np.divide(total, np.float32(features), dtype='<f4')
        shifted = np.add(mean, eps, dtype='<f4')
        rms = np.sqrt(shifted, dtype='<f4')
        out = np.divide(data, rms[:, None, :], dtype='<f4')
    return out


def save_fixture(directory=PACKAGE, shape=(2, 4, 5)):
    src, con, wit = fixture(*shape)
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'source.mlir').write_bytes(src)
    for name, value in (('contract.json', con), ('witness.json', wit)):
        (directory / name).write_text(json.dumps(value, indent=2) + '\n')
    return src, con, wit


def pinned_problem():
    upstream = PACKAGE / 'upstream'
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    return {'schema': 'kcert.kernelbench-problem/v1', 'problem_id': 'kernelbench/level1/36_RMSNorm_',
            'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
                         'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
                         'source_path': 'KernelBench/level1/' + UPSTREAM, 'source_sha256': digest(upstream / UPSTREAM),
                         'license': 'MIT', 'license_sha256': digest(upstream / 'LICENSE'),
                         'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(upstream / 'eval.py')},
            'benchmark': {'dtype': 'float32', 'shape': [BATCHES, FEATURES, HEIGHT, WIDTH], 'reduction_dimension': 1,
                          'eps': 1e-5, 'eps_fp32_bits': f'0x{EPS_BITS:08X}',
                          'input_bytes': BATCHES * FEATURES * COLUMNS * 4, 'output_bytes': BATCHES * FEATURES * COLUMNS * 4},
            'numerical_contract': {
                'source': 'per (batch, position): zero-initialized FP32 sum of x*x in increasing feature order; '
                          'one strict FP32 division by the feature count, one FP32 addition of fp32(1e-5), one strict '
                          'nearest-even FP32 sqrt; then one strict FP32 division of every feature value; no reassociation, '
                          'reciprocal substitution or fast-math',
                'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
                'boundary': 'PyTorch does not specify its CUDA reduction tree. Finite comparison to the actual pinned Model '
                            'is separate from the KDSL exact source-refinement proof; no universal PyTorch equivalence is claimed.'},
            'formal_scope': {'small_source_capacity': [2, 4, 5], 'full_fixture_generator': 'workload.fixture',
                             'source': 'source.mlir', 'contract': 'contract.json', 'kernel_specific_production_proofs': False}}


if __name__ == '__main__':
    save_fixture()
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
