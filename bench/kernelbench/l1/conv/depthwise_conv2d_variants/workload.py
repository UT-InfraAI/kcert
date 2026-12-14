"""Pinned depthwise convolutions with KH x KW kernels (KernelBench L1 #83, #84, #85).

Per output, KH*KW FP32 FMAs from +0 in (kh, kw) order. The source structure is the #82
package's with the tap count, kernel width and plane geometry generalized.
"""
from __future__ import annotations
import copy
import hashlib
import json
from pathlib import Path
import struct

PACKAGE = Path(__file__).resolve().parent
WEIGHT_SEED = 42  # KernelBench eval.set_seed(seed_num=42) before Model construction
GUARD = 16
POISON = 0xA5
# Argument order of the source kernel.
INPUT, WEIGHT, OUTPUT, COUNT = 0, 1, 2, 3

VARIANTS = {
    83: dict(batch=64, channels=8, height=512, width=512, kh=3, kw=1,
             upstream='83_conv_depthwise_2D_square_input_asymmetric_kernel.py',
             upstream_sha256='09f5690aceba6d92769440e5a2698a76aec7b1f45d63e3198af5884c4d40ea10',
             module='nn.Conv2d(8, 8, kernel_size=(3, 1), stride=1, padding=0, dilation=1, groups=8, bias=False)'),
    84: dict(batch=64, channels=128, height=256, width=512, kh=3, kw=3,
             upstream='84_conv_depthwise_2D_asymmetric_input_square_kernel.py',
             upstream_sha256='1af31dab803ef4f4e5b94f7bbe54260ef23930715610d1cbd8e7cdcd88e5c45c',
             module='nn.Conv2d(128, 128, kernel_size=(3, 3), stride=1, padding=0, groups=128, bias=False)'),
    85: dict(batch=32, channels=128, height=128, width=256, kh=3, kw=7,
             upstream='85_conv_depthwise_2D_asymmetric_input_asymmetric_kernel.py',
             upstream_sha256='5538e14c57c791611e5e6a663cbed1051af510257a603100a25cbebc78b7a8aa',
             module='nn.Conv2d(128, 128, (3, 7), stride=(1, 1), padding=(0, 0), dilation=(1, 1), groups=128, bias=False)'),
}


def directory(variant):
    return PACKAGE / f'l1_{variant}'


def small_shapes(variant):
    """Two small checked capacities (planes, channels, height, width) for a variant's kernel."""
    v = VARIANTS[variant]
    extra_h, extra_w = v['kh'] - 3, v['kw'] - 3
    return [(4, 2, 5 + extra_h, 6 + extra_w), (3, 3, 4 + extra_h, 7 + extra_w)]


def original_shape(variant):
    v = VARIANTS[variant]
    return (v['batch'] * v['channels'], v['channels'], v['height'], v['width'])


def geometry(planes, channels, height, width, kh, kw):
    if min(planes, channels, height, width, kh, kw) < 1 or height < kh or width < kw:
        raise ValueError('positive capacities and at least one complete window required')
    out_h, out_w = height - kh + 1, width - kw + 1
    return dict(planes=planes, channels=channels, height=height, width=width, kh=kh, kw=kw,
                out_height=out_h, out_width=out_w, inputs=planes * height * width,
                weights=channels * kh * kw, outputs=planes * out_h * out_w)


def fixture(planes, channels, height, width, kh, kw):
    """Plane p = batch * channels + channel reads weight row p mod channels.

    The compact witness permits zero activity; the contract still allows every plane prefix.
    """
    g = geometry(planes, channels, height, width, kh, kw)
    inputs, weights, outputs = g['inputs'], g['weights'], g['outputs']
    taps = kh * kw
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
      %kernel_width = arith.constant {kw} : index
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


def variant_fixture(variant, shape=None):
    v = VARIANTS[variant]
    return fixture(*(shape or small_shapes(variant)[0]), v['kh'], v['kw'])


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


def pinned_problem(variant):
    v = VARIANTS[variant]
    upstream = PACKAGE / 'upstream'
    digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
    b, c, h, w, kh, kw = v['batch'], v['channels'], v['height'], v['width'], v['kh'], v['kw']
    oh, ow = h - kh + 1, w - kw + 1
    planes, channels, sh, sw = small_shapes(variant)[0]
    return {'schema': 'kcert.kernelbench-problem/v1',
        'problem_id': 'kernelbench/level1/' + v['upstream'][:-3],
        'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
            'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
            'source_path': 'KernelBench/level1/' + v['upstream'], 'source_sha256': digest(upstream / v['upstream']),
            'license': 'MIT', 'license_sha256': digest(upstream / 'LICENSE'),
            'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(upstream / 'eval.py')},
        'benchmark': {'dtype': 'float32', 'input_shape': [b, c, h, w], 'weight_shape': [c, 1, kh, kw],
            'output_shape': [b, c, oh, ow], 'module': v['module'],
            'input_distribution': 'torch.rand (uniform [0,1))',
            'weight_state': f'default nn.Conv2d initialization after torch.manual_seed({WEIGHT_SEED}) and torch.cuda.manual_seed({WEIGHT_SEED}), as eval.set_seed(seed_num=42)',
            'input_bytes': b * c * h * w * 4, 'output_bytes': b * c * oh * ow * 4,
            'precision_modes': {'torch.backends.cudnn.allow_tf32': False, 'torch.backends.cuda.matmul.allow_tf32': False}},
        'numerical_contract': {'source': f'per output, a +0 FP32 accumulator updated by {kh * kw} single-rounding FP32 FMAs acc = fma(w[kh,kw], x[oh+kh, ow+kw], acc), kh outer and kw inner; no reassociation, contraction change or fast-math',
            'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
            'pytorch_correspondence': 'PyTorch 2.11 dispatches FP32 depthwise convolution to at::native conv_depthwise2d_forward_kernel (not cuDNN; the 3x3 specialization for #84 and the generic kernel for #83 and #85, confirmed with the profiler), whose loop accumulates value += weight * input from 0 in the same (kh, kw) order; nvcc contracts it to FMA. Original-shape outputs are compared bitwise, separately from the KDSL refinement proof.',
            'boundary': 'No universal PyTorch implementation equivalence is claimed; the pinned criterion is also checked.'},
        'formal_scope': {'small_source_capacity': {'planes': planes, 'channels': channels, 'height': sh, 'width': sw,
                                                   'kernel_height': kh, 'kernel_width': kw},
            'full_fixture_generator': 'workload.fixture', 'source': f'l1_{variant}/source.mlir',
            'contract': f'l1_{variant}/contract.json', 'kernel_specific_production_proofs': False},
        'starting_revision': '30ffc9e9a8a23124574bee7121a217f343a901f3'}


def save_fixture(target, source, contract, witness):
    target.mkdir(parents=True, exist_ok=True)
    (target / 'source.mlir').write_bytes(source)
    for name, value in [('contract.json', contract), ('witness.json', witness)]:
        (target / name).write_text(json.dumps(value, indent=2) + '\n')


if __name__ == '__main__':
    for variant in VARIANTS:
        save_fixture(directory(variant), *variant_fixture(variant))
        (directory(variant) / 'problem.json').write_text(json.dumps(pinned_problem(variant), indent=2) + '\n')
