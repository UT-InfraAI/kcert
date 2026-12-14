"""Immutable serial AvgPool3d sources: guarded padded windows, ordered sum, exact division."""
import json
from pathlib import Path
import struct

from bench.kernelbench.l1.pool_reduce.avg_pool3d.reference import DEFAULTS, output_shape

PACKAGE = Path(__file__).resolve().parent
SMALL = (2, 5, 6, 8)  # flattened batch/channel, D, H, W
ALTERNATE = (1, 4, 7, 5)
FULL = (16*32, 128, 128, 256)
SHAPE = (16, 32, 128, 128, 256)
EDGE_WORDS = (0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x3F800000, 0xBF800000,
              0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
              0x7FC12345, 0xFFC12345, 0x7FA12345, 0xFFA12345)


def constants(shape, p):
    _, depth, height, width = shape
    od, oh, ow = output_shape(shape[1:], **p)
    values = [('zero', 0), ('one', 1), ('depth', depth), ('height', height), ('width', width),
              ('outputs', od*oh*ow), ('output_hw', oh*ow), ('output_width', ow),
              ('window_hw', p['window'][1]*p['window'][2]), ('window_width', p['window'][2]),
              ('window_count', p['window'][0]*p['window'][1]*p['window'][2])]
    values.extend(('stride_'+axis, value) for axis, value in zip('dhw', p['stride']))
    values.extend(('bias_'+axis, n-b) for axis, n, b in zip('dhw', shape[1:], p['padding']))
    values.extend([('twice_depth', 2*depth), ('twice_height', 2*height), ('twice_width', 2*width),
                   ('input_hw', height*width), ('volume', depth*height*width)])
    return values


MAP_SITE = [len(constants(SMALL, DEFAULTS))+2]
FOLD_SITE = MAP_SITE+[2, 0]


def fixture(shape=SMALL, *, compact=False, sum_only=False, **parameters):
    channels, depth, height, width = shape
    p = dict(DEFAULTS, **parameters)
    od, oh, ow = output_shape(shape[1:], **p)
    if channels <= 0 or any(n < b for n, b in zip(shape[1:], p['padding'])):
        raise ValueError('positive volumes and nonnegative coordinate biases required')
    ni, no = channels*depth*height*width, channels*od*oh*ow
    if not compact and max(ni, no)*4 > 1 << 20:
        raise ValueError('large caller capacities require compact=True')
    names = constants(shape, p)
    assert len(names)+2 == MAP_SITE[0]
    count = p['window'][0]*p['window'][1]*p['window'][2]
    lines = ['module attributes {gpu.container_module} {', '  gpu.module @device {',
             f'    gpu.func @avg_pool3d(%input: memref<{ni}xf32>, %output: memref<{no}xf32>, %channels: index) kernel {{']
    lines.extend(f'      %{name} = arith.constant {value} : index' for name, value in names)
    lines.extend(['      %zero_float = arith.constant 0.0 : f32',
                  f'      %divisor = arith.constant {count}.0 : f32',
                  '      scf.for %channel = %zero to %channels step %one {',
                  '        %base = arith.muli %channel, %volume : index',
                  '        %out_base = arith.muli %channel, %outputs : index',
                  '        scf.for %position = %zero to %outputs step %one {',
                  '          %sum = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %zero_float) -> (f32) {',
                  '            %out_d = arith.divui %position, %output_hw : index',
                  '            %out_hw = arith.remui %position, %output_hw : index',
                  '            %out_h = arith.divui %out_hw, %output_width : index',
                  '            %out_w = arith.remui %out_hw, %output_width : index',
                  '            %lane_d = arith.divui %lane, %window_hw : index',
                  '            %lane_hw = arith.remui %lane, %window_hw : index',
                  '            %lane_h = arith.divui %lane_hw, %window_width : index',
                  '            %lane_w = arith.remui %lane_hw, %window_width : index'])
    for axis, size in zip('dhw', ('depth', 'height', 'width')):
        lines.extend([
            f'            %start_{axis} = arith.muli %out_{axis}, %stride_{axis} : index',
            f'            %unbiased_{axis} = arith.addi %start_{axis}, %lane_{axis} : index',
            f'            %biased_{axis} = arith.addi %unbiased_{axis}, %bias_{axis} : index',
            f'            %safe_{axis} = arith.remui %biased_{axis}, %{size} : index'])
    lines.extend(['            %safe_plane = arith.muli %safe_d, %input_hw : index',
                  '            %safe_row = arith.muli %safe_h, %width : index',
                  '            %safe_dh = arith.addi %safe_plane, %safe_row : index',
                  '            %safe_local = arith.addi %safe_dh, %safe_w : index',
                  '            %address = arith.addi %base, %safe_local : index',
                  f'            %loaded = memref.load %input[%address] : memref<{ni}xf32>'])
    for axis, size in zip('dhw', ('depth', 'height', 'width')):
        lines.extend([f'            %low_{axis} = arith.cmpi ult, %biased_{axis}, %{size} : index',
                      f'            %high_{axis} = arith.cmpi uge, %biased_{axis}, %twice_{size} : index',
                      f'            %invalid_{axis} = arith.ori %low_{axis}, %high_{axis} : i1'])
    lines.extend(['            %invalid_dh = arith.ori %invalid_d, %invalid_h : i1',
                  '            %invalid = arith.ori %invalid_dh, %invalid_w : i1',
                  '            %x = arith.select %invalid, %zero_float, %loaded : f32',
                  '            %next = arith.addf %acc, %x : f32',
                  '            scf.yield %next : f32', '          }'])
    if not sum_only:
        lines.append('          %result = arith.divf %sum, %divisor : f32')
    lines.extend(['          %out_index = arith.addi %out_base, %position : index',
                  f'          memref.store %{"sum" if sum_only else "result"}, %output[%out_index] : memref<{no}xf32>',
                  '        }', '      }', '      gpu.return', '    }', '  }', '}', ''])
    contract = dict(schema='kcert.source-contract/v1',
        scalars=[dict(argument=2, lower=0, upper=channels)],
        buffers=[dict(argument=0, alignment=4, readable=True, writable=False,
                      initialized=[dict(start=['view_offset', 0], length=['constant', ni*4])]),
                 dict(argument=1, alignment=4, readable=False, writable=True, initialized=[])],
        separations=[[0, 1]])
    witness = dict(arguments=[dict(allocation=0), dict(allocation=1),
                              dict(integer=0 if compact else channels)], allocations=[])
    for identity, elements in enumerate((ni, no)):
        base = (identity+1)*0x1000000000
        entry = dict(identity=identity, base=base, virtual_base=base, size=elements*4+32,
                     live=True, readable=identity == 0, writable=identity == 1)
        if compact:
            witness['arguments'][identity]['extent'] = elements
            entry['buffer'] = dict(kind='segments', segments=[
                dict(size=elements*4, buffer=dict(kind='pattern', bytes=[0 if identity == 0 else 165])),
                dict(size=32, buffer=dict(kind='pattern', bytes=[0xD0+identity]))])
        else:
            data = (struct.pack('<'+str(elements)+'I', *[EDGE_WORDS[i % len(EDGE_WORDS)] for i in range(elements)])
                    if identity == 0 else bytes([165])*elements*4)
            entry['bytes'] = list(data+bytes([0xD0+identity])*32)
        witness['allocations'].append(entry)
    witness['allocations'].append(dict(identity=2, base=0x3000000000, virtual_base=0x3000000000,
        size=19, live=True, readable=True, writable=False, bytes=list(range(19))))
    if compact:
        witness['windows'] = [dict(identity=i, start=offset, count=32)
            for i, elements in enumerate((ni, no)) for offset in (0, elements*4)]
        witness['windows'].append(dict(identity=2, start=0, count=19))
    return '\n'.join(lines).encode(), contract, witness


def value_cases(shape=SMALL):
    if shape == FULL:
        raise ValueError('use compact full-capacity callers')
    count = shape[0]*shape[1]*shape[2]*shape[3]
    patterns = dict(positive=[0x3F000000, 0x3F800000, 0x40000000],
        negative=[0xBF800000, 0xC0000000, 0xC0400000], zeros=[0, 0x80000000],
        negative_zero=[0x80000000], cancellation=[0x4B800000, 0x3F800000, 0xCB800000],
        rounding=[0x3F800001, 0x33800000, 0x3F7FFFFF, 0x34000000],
        infinities=[0xFF800000, 0x7F800000], overflow=[0x7F7FFFFF],
        nan_payloads=[0x7F800123, 0xFFC00456, 0x7FC00789, 0xFF800ABC],
        subnormals=[1, 0x80000001, 0x7FFFFF, 0x807FFFFF],
        negative_underflow=[0x80000001, 0x80000000], mixed=EDGE_WORDS)
    return {label: [pattern[i % len(pattern)] for i in range(count)] for label, pattern in patterns.items()}


def save_fixture(directory, shape=SMALL, **parameters):
    directory = Path(directory)
    directory.mkdir(parents=True, exist_ok=True)
    source, contract, witness = fixture(shape, **parameters)
    (directory/'source.mlir').write_bytes(source)
    for name, value in [('contract.json', contract), ('witness.json', witness)]:
        (directory/name).write_text(json.dumps(value, indent=2)+'\n')
    return source, contract, witness


if __name__ == '__main__':
    save_fixture(PACKAGE)
    save_fixture(PACKAGE/'full', FULL, compact=True)
