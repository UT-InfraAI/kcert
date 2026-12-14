"""Generate the ordinary serial source and fixed, unrestricted caller domain."""
from pathlib import Path
import json
import struct
from bench.kernelbench.l1.pool_reduce.max_pool1d.reference import output_length

FULL_SHAPE = (64, 192, 65536)


def fixture(channels=2, length=24, *, window=8, stride=1, padding=4, dilation=3, compact=False):
    outputs = output_length(length, window, stride, padding, dilation)
    if min(channels, outputs) <= 0 or length < padding:
        raise ValueError('Require positive capacities, an output, and length >= padding')
    ni, no = channels * length, channels * outputs
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @max_pool1d(%input: memref<{ni}xf32>, %output: memref<{no}xf32>, %channels: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %length = arith.constant {length} : index
      %outputs = arith.constant {outputs} : index
      %window = arith.constant {window} : index
      %stride = arith.constant {stride} : index
      %dilation = arith.constant {dilation} : index
      %bias = arith.constant {length-padding} : index
      %twice_length = arith.constant {2*length} : index
      %padding = arith.constant 0xFF800000 : f32
      scf.for %channel = %zero to %channels step %one {{
        %base = arith.muli %channel, %length : index
        %out_base = arith.muli %channel, %outputs : index
        scf.for %position = %zero to %outputs step %one {{
          %result = scf.for %lane = %zero to %window step %one iter_args(%acc = %padding) -> (f32) {{
            %start = arith.muli %position, %stride : index
            %offset = arith.muli %lane, %dilation : index
            %unbiased = arith.addi %start, %offset : index
            %biased = arith.addi %unbiased, %bias : index
            %local = arith.remui %biased, %length : index
            %address = arith.addi %base, %local : index
            %loaded = memref.load %input[%address] : memref<{ni}xf32>
            %left_pad = arith.cmpi ult, %biased, %length : index
            %right_pad = arith.cmpi uge, %biased, %twice_length : index
            %invalid = arith.ori %left_pad, %right_pad : i1
            %x = arith.select %invalid, %padding, %loaded : f32
            %acc_ordered = arith.cmpf ole, %acc, %acc : f32
            %keep_acc = arith.cmpf ole, %x, %acc : f32
            %picked = arith.select %keep_acc, %acc, %x : f32
            %retain_nan = arith.select %acc_ordered, %picked, %acc : f32
            %x_ordered = arith.cmpf ole, %x, %x : f32
            %next = arith.select %x_ordered, %retain_nan, %x : f32
            scf.yield %next : f32
          }}
          %out_index = arith.addi %out_base, %position : index
          memref.store %result, %output[%out_index] : memref<{no}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()
    contract = {'schema': 'kcert.source-contract/v1', 'scalars': [{'argument': 2, 'lower': 0, 'upper': channels}],
                'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', ni*4]}]},
                            {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'separations': [[0, 1]]}
    witness = {'arguments': [{'allocation': 0}, {'allocation': 1}, {'integer': 0 if compact else channels}], 'allocations': []}
    for identity, elements in enumerate((ni, no)):
        entry = {'identity': identity, 'base': (identity+1)*0x1000000000, 'virtual_base': (identity+1)*0x1000000000,
                 'size': elements*4+16, 'live': True, 'readable': identity == 0, 'writable': identity == 1}
        if compact:
            witness['arguments'][identity]['extent'] = elements
            entry['buffer'] = {'kind': 'segments', 'segments': [
                {'size': elements*4, 'buffer': {'kind': 'pattern', 'bytes': [0 if identity == 0 else 165]}},
                {'size': 16, 'buffer': {'kind': 'pattern', 'bytes': [165]}}]}
        else:
            data = b''.join(struct.pack('<f', -float(i % 17 + 1)) for i in range(elements)) if identity == 0 else bytes([165]) * (elements*4)
            entry['bytes'] = list(data + bytes([165])*16)
        witness['allocations'].append(entry)
    if compact:
        witness['windows'] = [{'identity': e['identity'], 'start': s, 'count': 16}
                              for e in witness['allocations'] for s in (0, e['size']-16)]
    return source, contract, witness


def save_fixture(directory, **kwargs):
    directory = Path(directory); directory.mkdir(parents=True, exist_ok=True)
    source, contract, witness = fixture(**kwargs)
    (directory/'source.mlir').write_bytes(source)
    for name, value in [('contract.json', contract), ('witness.json', witness)]:
        (directory/name).write_text(json.dumps(value, indent=2)+'\n')
    return source, contract, witness


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser();parser.add_argument('--output', type=Path, required=True);parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    save_fixture(args.output, **({'channels': 64*192, 'length': 65536, 'compact': True} if args.full else {}))
