"""Pinned standard Conv1d: per output, 192 FP32 FMAs from +0 in (in_channel outer, tap inner) order."""
from __future__ import annotations
import copy
import hashlib
import json
from pathlib import Path
import struct

BATCH, IN_CHANNELS, OUT_CHANNELS, LENGTH, KERNEL = 32, 64, 128, 131072, 3
ROWS = BATCH * OUT_CHANNELS
OUT_LENGTH = LENGTH - KERNEL + 1
TERMS = IN_CHANNELS * KERNEL
WEIGHT_SEED = 42  # KernelBench eval.set_seed(seed_num=42) before Model construction
PACKAGE = Path(__file__).resolve().parent
UPSTREAM = '67_conv_standard_1D.py'
GUARD = 4096
POISON = 0xA5
# Argument order of the source kernel.
INPUT, WEIGHT, OUTPUT, COUNT = 0, 1, 2, 3
SMALL = (4, 2, 2, 6)  # rows, out_channels, in_channels, length


def geometry(rows, out_channels, in_channels, length):
    if min(rows, out_channels, in_channels, length) < 1 or length < KERNEL or rows % out_channels:
        raise ValueError('positive capacities, complete batches and at least one complete window required')
    batches = rows // out_channels
    out_length = length - KERNEL + 1
    return dict(rows=rows, batches=batches, out_channels=out_channels, in_channels=in_channels, length=length,
                out_length=out_length, terms=in_channels * KERNEL, inputs=batches * in_channels * length,
                weights=out_channels * in_channels * KERNEL, outputs=rows * out_length)


def fixture(rows=SMALL[0], out_channels=SMALL[1], in_channels=SMALL[2], length=SMALL[3]):
    """Row r = batch * out_channels + out_channel reads weight row r mod out_channels.

    Term t = in_channel * 3 + tap of row r at position j reads input[batch, t / 3, j + t mod 3] and
    weight[out_channel, t / 3, t mod 3] (the original [OC, IC, 3] layout). The compact witness
    permits zero activity; the contract allows every row prefix up to capacity.
    """
    g = geometry(rows, out_channels, in_channels, length)
    inputs, weights, outputs = g['inputs'], g['weights'], g['outputs']
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @conv1d(%input: memref<{inputs}xf32>, %weight: memref<{weights}xf32>, %output: memref<{outputs}xf32>, %rows: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %out_channels = arith.constant {out_channels} : index
      %length = arith.constant {length} : index
      %batch_stride = arith.constant {in_channels * length} : index
      %out_length = arith.constant {g['out_length']} : index
      %terms = arith.constant {g['terms']} : index
      %kernel_width = arith.constant {KERNEL} : index
      %zero_float = arith.constant 0.0 : f32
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
                "scalars": [{"argument": COUNT, "lower": 0, "upper": rows}],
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


def small_caller(witness, inputs, weights, rows):
    """Dense small caller: explicit input/weight bytes, poisoned output and 16-byte guards."""
    caller = copy.deepcopy(witness)
    caller.pop("windows", None)
    caller["arguments"][-1]["integer"] = rows
    for identity, allocation in enumerate(caller["allocations"]):
        allocation.pop("buffer")
        if identity == OUTPUT:
            allocation["bytes"] = [POISON] * allocation["size"]
        else:
            words = inputs if identity == INPUT else weights
            allocation["bytes"] = list(struct.pack(f'<{len(words)}I', *words) + bytes([POISON]) * GUARD)
    return caller


def save_fixture(directory, shape=SMALL):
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
        'problem_id': 'kernelbench/level1/67_conv_standard_1D',
        'upstream': {'repository': 'https://github.com/ScalingIntelligence/KernelBench',
            'commit': '423217d9fda91e0c2d67e4a43bf62f96f6d104f1',
            'source_path': 'KernelBench/level1/' + UPSTREAM, 'source_sha256': digest(upstream / UPSTREAM),
            'license': 'MIT', 'license_sha256': digest(upstream / 'LICENSE'),
            'evaluator_path': 'src/kernelbench/eval.py', 'evaluator_sha256': digest(upstream / 'eval.py')},
        'benchmark': {'dtype': 'float32', 'input_shape': [BATCH, IN_CHANNELS, LENGTH],
            'weight_shape': [OUT_CHANNELS, IN_CHANNELS, KERNEL], 'output_shape': [BATCH, OUT_CHANNELS, OUT_LENGTH],
            'module': 'nn.Conv1d(64, 128, 3, stride=1, padding=0, dilation=1, groups=1, bias=False)',
            'input_distribution': 'torch.rand (uniform [0,1))',
            'weight_state': f'default nn.Conv1d initialization on the CPU after torch.manual_seed({WEIGHT_SEED}) and torch.cuda.manual_seed({WEIGHT_SEED}), as eval.set_seed(seed_num=42); then moved to the device',
            'input_bytes': BATCH * IN_CHANNELS * LENGTH * 4, 'output_bytes': ROWS * OUT_LENGTH * 4,
            'fma_count': ROWS * OUT_LENGTH * TERMS,
            'pinned_precision_modes': {
                'evaluator_sets': 'nothing: no allow_tf32, cudnn.benchmark, cudnn.deterministic or float32 matmul precision setting anywhere in KernelBench 423217d9',
                'torch.backends.cudnn.allow_tf32': True, 'torch.backends.cudnn.conv.fp32_precision': 'tf32',
                'torch.backends.cuda.matmul.allow_tf32': False, 'torch.backends.cudnn.benchmark': False,
                'torch.backends.cudnn.deterministic': False,
                'consequence': 'the pinned reference runs cuDNN sm80_xmma_fprop_implicit_gemm_tf32f32 (TF32 tensor cores, RNA-rounded inputs)'},
            'secondary_precision_modes': {'torch.backends.cudnn.allow_tf32': False, 'torch.backends.cuda.matmul.allow_tf32': False,
                'consequence': 'cuDNN _5x_cudnn_ampere_scudnn_128x64_relu_interior_nn_v1, bitwise equal to the strict source trace'}},
        'numerical_contract': {'source': 'per output, a +0 FP32 accumulator updated by 192 single-rounding FP32 FMAs acc = fma(w[oc,ic,k], x[b,ic,j+k], acc), ic outer and k inner; no reassociation, contraction change or fast-math',
            'upstream_criterion': {'rtol': 1e-4, 'atol': 1e-4, 'equal_nan': False},
            'pytorch_correspondence': 'With cudnn.allow_tf32=False, PyTorch 2.11 / cuDNN 9.19 FP32 output equals the strict source trace bitwise on the measured original-shape inputs. Under the pinned default (TF32 allowed) the reference rounds x and w to TF32; the strict source then fails the pinned criterion on about 20% of outputs, as does the correctly rounded exact result.',
            'boundary': 'No universal PyTorch implementation equivalence is claimed; finite comparisons are separate from the KDSL refinement proof.'},
        'formal_scope': {'small_source_capacity': dict(zip(('rows', 'out_channels', 'in_channels', 'length'), SMALL)),
            'full_fixture_generator': 'workload.fixture', 'source': 'source.mlir', 'contract': 'contract.json',
            'kernel_specific_production_proofs': False},
        'starting_revision': 'b99b2ed32eeeeb29e8690413dc7af20533ca2aa4'}


if __name__ == '__main__':
    save_fixture(PACKAGE, SMALL)
    (PACKAGE / 'problem.json').write_text(json.dumps(pinned_problem(), indent=2) + '\n')
