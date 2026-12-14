"""Pinned depthwise 3x3 convolution: per output, nine FP32 FMAs from +0 in (kh, kw) order."""
from __future__ import annotations
import copy
import hashlib
import json
from pathlib import Path
import struct

BATCH, CHANNELS, HEIGHT, WIDTH, KERNEL = 16, 64, 512, 512, 3
PLANES = BATCH * CHANNELS
OUT_HEIGHT, OUT_WIDTH = HEIGHT - KERNEL + 1, WIDTH - KERNEL + 1
WEIGHT_SEED = 42  # KernelBench eval.set_seed(seed_num=42) before Model construction
PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '82_conv_depthwise_2D_square_input_square_kernel.py'
GUARD = 16
POISON = 0xA5
# Argument order of the source kernel.
INPUT, WEIGHT, OUTPUT, COUNT = 0, 1, 2, 3


def geometry(planes, channels, height, width):
    if min(planes, channels, height, width) < 1 or height < KERNEL or width < KERNEL:
        raise ValueError('positive capacities and at least one complete window required')
    out_h, out_w = height - KERNEL + 1, width - KERNEL + 1
    return dict(planes=planes, channels=channels, height=height, width=width, out_height=out_h, out_width=out_w,
                inputs=planes * height * width, weights=channels * KERNEL * KERNEL, outputs=planes * out_h * out_w)


def fixture(planes=4, channels=2, height=5, width=6):
    """Plane p = batch * channels + channel reads weight row p mod channels.

    The compact witness permits zero activity; the contract still allows every plane prefix.
    """
    g = geometry(planes, channels, height, width)
    inputs, weights, outputs = g['inputs'], g['weights'], g['outputs']
    taps = KERNEL * KERNEL
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @depthwise_conv2d(%input: memref<{inputs}xf32>, %weight: memref<{weights}xf32>, %output: memref<{outputs}xf32>, %planes: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %channels = arith.constant {channels} : index
      %width = arith.constant {width} : index
      %plane = arith.constant {height * width} : index
      %outputs = arith.constant {g['out_height'] * g['out_width']} : index
      %output_width = arith.constant {g['out_width']} : index
      %taps = arith.constant {taps} : index
      %kernel_width = arith.constant {KERNEL} : index
      %zero_float = arith.constant 0.0 : f32
      scf.for %p = %zero to %planes step %one {{
        %base = arith.muli %p, %plane : index
        %out_base = arith.muli %p, %outputs : index
        %channel = arith.remui %p, %channels : index
        %weight_base = arith.muli %channel, %taps : index
        scf.for %position = %zero to %outputs step %one {{
          %sum = scf.for %tap = %zero to %taps step %one iter_args(%acc = %zero_float) -> (f32) {{
            %out_h = arith.divui %position, %output_width : index
            %out_w = arith.remui %position, %output_width : index
            %kh = arith.divui %tap, %kernel_width : index
            %kw = arith.remui %tap, %kernel_width : index
            %row = arith.addi %out_h, %kh : index
            %column = arith.addi %out_w, %kw : index
            %row_base = arith.muli %row, %width : index
            %local = arith.addi %row_base, %column : index
            %address = arith.addi %base, %local : index
            %x = memref.load %input[%address] : memref<{inputs}xf32>
            %weight_index = arith.addi %weight_base, %tap : index
            %w = memref.load %weight[%weight_index] : memref<{weights}xf32>
            %next = math.fma %w, %x, %acc : f32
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

    def readable(argument, elements):
        return {"argument": argument, "alignment": 4, "readable": True, "writable": False,
                "initialized": [{"start": ["view_offset", argument], "length": ["constant", elements * 4]}]}
    contract = {"schema": "kcert.source-contract/v1",
                "scalars": [{"argument": COUNT, "lower": 0, "upper": planes}],
                "buffers": [readable(INPUT, inputs), readable(WEIGHT, weights),
                            {"argument": OUTPUT, "alignment": 4, "readable": False, "writable": True, "initialized": []}],
                "separations": [[INPUT, OUTPUT], [WEIGHT, OUTPUT]]}
    witness = {"arguments": [{"allocation": 0, "extent": inputs}, {"allocation": 1, "extent": weights},
                             {"allocation": 2, "extent": outputs}, {"integer": 0}],
               "allocations": [], "windows": []}
    for identity, elements in enumerate((inputs, weights, outputs)):
        size = elements * 4
        witness["allocations"].append({"identity": identity, "base": (identity + 1) * 0x1000000000,
            "virtual_base": (identity + 1) * 0x1000000000, "size": size + GUARD, "live": True,
            "readable": identity != OUTPUT, "writable": identity == OUTPUT,
            "buffer": {"kind": "segments", "segments": [
                {"size": size, "buffer": {"kind": "pattern", "bytes": [POISON if identity == OUTPUT else 0]}},
                {"size": GUARD, "buffer": {"kind": "pattern", "bytes": [POISON]}}]}})
        witness["windows"].extend({"identity": identity, "start": start, "count": 16} for start in (0, size))
    return source, contract, witness


def small_caller(witness, inputs, weights, planes):
    """Dense small caller: explicit input/weight bytes, poisoned output and 16-byte guards."""
    caller = copy.deepcopy(witness)
    caller.pop("windows", None)
    caller["arguments"][-1]["integer"] = planes
    for identity, allocation in enumerate(caller["allocations"]):
        allocation.pop("buffer")
        if identity == OUTPUT:
            allocation["bytes"] = [POISON] * allocation["size"]
        else:
            words = inputs if identity == INPUT else weights
            allocation["bytes"] = list(struct.pack(f'<{len(words)}I', *words) + bytes([POISON]) * GUARD)
    return caller


def save_fixture(directory, shape=(PLANES, CHANNELS, HEIGHT, WIDTH)):
    source, contract, witness = fixture(*shape)
    directory.mkdir(parents=True, exist_ok=True)
    (directory / 'source.mlir').write_bytes(source)
    for name, value in [('contract.json', contract), ('witness.json', witness)]:
        (directory / name).write_text(json.dumps(value, indent=2) + '\n')
    return source, contract, witness


def pinned_problem():
    upstream = PACKAGE / 'upstream'
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    return {'schema': 'kcert.kernelbench-problem/v1',
        'problem_id': 'kernelbench/level1/82_conv_depthwise_2D_square_input_square_kernel',
        'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
            'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
            'source_path': 'KernelBench/level1/' + UPSTREAM, 'source_sha256': digest(upstream / UPSTREAM),
            'license': 'MIT', 'license_sha256': digest(upstream / 'LICENSE'),
            'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(upstream / 'eval.py')},
        'benchmark': {'dtype': 'float32', 'input_shape': [BATCH, CHANNELS, HEIGHT, WIDTH],
            'weight_shape': [CHANNELS, 1, KERNEL, KERNEL], 'output_shape': [BATCH, CHANNELS, OUT_HEIGHT, OUT_WIDTH],
            'module': 'nn.Conv2d(64, 64, 3, stride=1, padding=0, groups=64, bias=False)',
            'input_distribution': 'torch.rand (uniform [0,1))',
            'weight_state': f'default nn.Conv2d initialization after torch.manual_seed({WEIGHT_SEED}) and torch.cuda.manual_seed({WEIGHT_SEED}), as eval.set_seed(seed_num=42)',
            'input_bytes': PLANES * HEIGHT * WIDTH * 4, 'output_bytes': PLANES * OUT_HEIGHT * OUT_WIDTH * 4,
            'precision_modes': {'torch.backends.cudnn.allow_tf32': False, 'torch.backends.cuda.matmul.allow_tf32': False}},
        'numerical_contract': {'source': 'per output, a +0 FP32 accumulator updated by nine single-rounding FP32 FMAs acc = fma(w[kh,kw], x[oh+kh, ow+kw], acc), kh outer and kw inner; no reassociation, contraction change or fast-math',
            'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
            'pytorch_correspondence': 'PyTorch 2.11 dispatches FP32 depthwise convolution to at::native conv_depthwise2d_forward_kernel (not cuDNN), whose 3x3 loop accumulates value += weight * input from 0 in the same order; nvcc contracts it to FMA. Finite original-shape outputs are compared bitwise, separately from the KDSL refinement proof.',
            'boundary': 'No universal PyTorch implementation equivalence is claimed; the pinned criterion is also checked.'},
        'formal_scope': {'small_source_capacity': {'planes': 4, 'channels': 2, 'height': 5, 'width': 6},
            'full_fixture_generator': 'workload.fixture', 'source': 'source.mlir', 'contract': 'contract.json',
            'kernel_specific_production_proofs': False},
        'starting_revision': '56af9fe77d77508f1bc65398b0af0a6eda5c4cd8'}


if __name__ == '__main__':
    save_fixture(PACKAGE, (4, 2, 5, 6))
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
