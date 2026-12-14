"""Ordinary serial MLIR with two independently guarded padded coordinates."""
import json
from pathlib import Path
import struct

from bench.kernelbench.l1.pool_reduce.max_pool2d.reference import output_shape

FULL_SHAPE = (32, 64, 512, 512)
MAP_SITE = [18]


def fixture(channels=2, height=4, width=5, *, window=(4, 4), stride=(1, 1),
            padding=(1, 1), dilation=(1, 1), compact=False):
    if (min(channels, height, width, *window, *stride, *dilation) <= 0
            or min(padding) < 0 or height < padding[0] or width < padding[1]):
        raise ValueError('require positive dimensions and nonnegative coordinate biases')
    rows, columns = output_shape(height, width, window, stride, padding, dilation)
    if min(rows, columns) <= 0:
        raise ValueError('require at least one output per axis')
    plane, outputs = height*width, rows*columns
    ni, no = channels*plane, channels*outputs
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @max_pool2d(%input: memref<{ni}xf32>, %output: memref<{no}xf32>, %channels: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %height = arith.constant {height} : index
      %width = arith.constant {width} : index
      %outputs = arith.constant {outputs} : index
      %output_width = arith.constant {columns} : index
      %window_width = arith.constant {window[1]} : index
      %window_count = arith.constant {window[0]*window[1]} : index
      %stride_h = arith.constant {stride[0]} : index
      %stride_w = arith.constant {stride[1]} : index
      %dilation_h = arith.constant {dilation[0]} : index
      %dilation_w = arith.constant {dilation[1]} : index
      %bias_h = arith.constant {height-padding[0]} : index
      %bias_w = arith.constant {width-padding[1]} : index
      %twice_height = arith.constant {2*height} : index
      %twice_width = arith.constant {2*width} : index
      %plane = arith.constant {plane} : index
      %padding = arith.constant 0xFF800000 : f32
      scf.for %channel = %zero to %channels step %one {{
        %base = arith.muli %channel, %plane : index
        %out_base = arith.muli %channel, %outputs : index
        scf.for %position = %zero to %outputs step %one {{
          %result = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %padding) -> (f32) {{
            %row = arith.divui %position, %output_width : index
            %column = arith.remui %position, %output_width : index
            %lane_row = arith.divui %lane, %window_width : index
            %lane_column = arith.remui %lane, %window_width : index
            %start_h = arith.muli %row, %stride_h : index
            %start_w = arith.muli %column, %stride_w : index
            %offset_h = arith.muli %lane_row, %dilation_h : index
            %offset_w = arith.muli %lane_column, %dilation_w : index
            %unbiased_h = arith.addi %start_h, %offset_h : index
            %unbiased_w = arith.addi %start_w, %offset_w : index
            %biased_h = arith.addi %unbiased_h, %bias_h : index
            %biased_w = arith.addi %unbiased_w, %bias_w : index
            %safe_h = arith.remui %biased_h, %height : index
            %safe_w = arith.remui %biased_w, %width : index
            %safe_row = arith.muli %safe_h, %width : index
            %safe_local = arith.addi %safe_row, %safe_w : index
            %address = arith.addi %base, %safe_local : index
            %loaded = memref.load %input[%address] : memref<{ni}xf32>
            %top_pad = arith.cmpi ult, %biased_h, %height : index
            %bottom_pad = arith.cmpi uge, %biased_h, %twice_height : index
            %left_pad = arith.cmpi ult, %biased_w, %width : index
            %right_pad = arith.cmpi uge, %biased_w, %twice_width : index
            %invalid_h = arith.ori %top_pad, %bottom_pad : i1
            %invalid_w = arith.ori %left_pad, %right_pad : i1
            %invalid = arith.ori %invalid_h, %invalid_w : i1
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
    contract = {'schema': 'kcert.source-contract/v1',
                'scalars': [{'argument': 2, 'lower': 0, 'upper': channels}],
                'buffers': [
                    {'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                     'initialized': [{'start': ['view_offset', 0], 'length': ['constant', ni*4]}]},
                    {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'separations': [[0, 1]]}
    witness = {'arguments': [{'allocation': 0}, {'allocation': 1},
                             {'integer': 0 if compact else channels}], 'allocations': []}
    for identity, elements in enumerate((ni, no)):
        entry = {'identity': identity, 'base': (identity+1)*0x1000000000,
                 'virtual_base': (identity+1)*0x1000000000, 'size': elements*4+16,
                 'live': True, 'readable': identity == 0, 'writable': identity == 1}
        if compact:
            witness['arguments'][identity]['extent'] = elements
            entry['buffer'] = {'kind': 'segments', 'segments': [
                {'size': elements*4, 'buffer': {'kind': 'pattern', 'bytes': [0 if identity == 0 else 165]}},
                {'size': 16, 'buffer': {'kind': 'pattern', 'bytes': [165]}}]}
        else:
            data = (b''.join(struct.pack('<f', -float(i % 17 + 1)) for i in range(elements))
                    if identity == 0 else bytes([165])*(elements*4))
            entry['bytes'] = list(data + bytes([165])*16)
        witness['allocations'].append(entry)
    if compact:
        witness['windows'] = [{'identity': e['identity'], 'start': start, 'count': 16}
                              for e in witness['allocations'] for start in (0, e['size']-16)]
    return source, contract, witness


def save_fixture(directory, **kwargs):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    source, contract, witness = fixture(**kwargs)
    (directory/'source.mlir').write_bytes(source)
    for name, value in [('contract.json', contract), ('witness.json', witness)]:
        (directory/name).write_text(json.dumps(value, indent=2)+'\n')
    return source, contract, witness


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    save_fixture(args.output, **({'channels': 2048, 'height': 512, 'width': 512,
                                'compact': True} if args.full else {}))
