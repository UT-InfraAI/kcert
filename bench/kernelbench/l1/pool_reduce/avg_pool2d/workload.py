"""Faithful ordered 11x11 sums followed by exact division by 121."""
import json
from pathlib import Path
import struct

from bench.kernelbench.l1.pool_reduce.avg_pool2d.reference import DEFAULTS, output_shape

PACKAGE = Path(__file__).resolve().parent
SMALL = (2, 23, 24)
FULL = (16*64, 2048, 2048)
MAP_SITE = [13]
EDGE_WORDS = (0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x3F800000, 0xBF800000,
              0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
              0x7FC12345, 0xFFC12345, 0x7FA12345, 0xFFA12345)


def fixture(shape=SMALL, *, compact=False, sum_only=False, **parameters):
    channels, height, width = shape
    p = dict(DEFAULTS, **parameters)
    oh, ow = output_shape(shape[1:], **p)
    if channels <= 0:
        raise ValueError('positive channel capacity required')
    plane, outputs = height*width, oh*ow
    ni, no = channels*plane, channels*outputs
    if not compact and max(ni, no)*4 > 1 << 20:
        raise ValueError('large caller capacities require compact=True')
    constants = [('zero', 0), ('one', 1), ('height', height), ('width', width),
                 ('plane', plane), ('outputs', outputs), ('output_width', ow),
                 ('window_width', p['window'][1]), ('window_count', p['window'][0]*p['window'][1]),
                 ('stride_h', p['stride'][0]), ('stride_w', p['stride'][1])]
    assert len(constants)+2 == MAP_SITE[0]
    lines = ['module attributes {gpu.container_module} {', '  gpu.module @device {',
        f'    gpu.func @avg_pool2d(%input: memref<{ni}xf32>, %output: memref<{no}xf32>, %channels: index) kernel {{']
    lines.extend(f'      %{name} = arith.constant {value} : index' for name, value in constants)
    lines += ['      %zero_float = arith.constant 0.0 : f32',
              f'      %divisor = arith.constant {p["window"][0]*p["window"][1]}.0 : f32',
              '      scf.for %channel = %zero to %channels step %one {',
              '        %base = arith.muli %channel, %plane : index',
              '        %out_base = arith.muli %channel, %outputs : index',
              '        scf.for %position = %zero to %outputs step %one {',
              '          %sum = scf.for %lane = %zero to %window_count step %one iter_args(%acc = %zero_float) -> (f32) {',
              '            %out_h = arith.divui %position, %output_width : index',
              '            %out_w = arith.remui %position, %output_width : index',
              '            %lane_h = arith.divui %lane, %window_width : index',
              '            %lane_w = arith.remui %lane, %window_width : index',
              '            %start_h = arith.muli %out_h, %stride_h : index',
              '            %start_w = arith.muli %out_w, %stride_w : index',
              '            %row = arith.addi %start_h, %lane_h : index',
              '            %column = arith.addi %start_w, %lane_w : index',
              '            %row_base = arith.muli %row, %width : index',
              '            %local = arith.addi %row_base, %column : index',
              '            %address = arith.addi %base, %local : index',
              f'            %loaded = memref.load %input[%address] : memref<{ni}xf32>',
              '            %next = arith.addf %acc, %loaded : f32',
              '            scf.yield %next : f32', '          }']
    if not sum_only:
        lines.append('          %result = arith.divf %sum, %divisor : f32')
    lines += ['          %out_index = arith.addi %out_base, %position : index',
              f'          memref.store %{ "sum" if sum_only else "result"}, %output[%out_index] : memref<{no}xf32>',
              '        }', '      }', '      gpu.return', '    }', '  }', '}', '']
    contract = dict(schema='kcert.source-contract/v1',
        scalars=[dict(argument=2, lower=0, upper=channels)],
        buffers=[dict(argument=0, alignment=4, readable=True, writable=False,
                      initialized=[dict(start=['view_offset', 0], length=['constant', ni*4])]),
                 dict(argument=1, alignment=4, readable=False, writable=True, initialized=[])],
        separations=[[0, 1]])
    witness = dict(arguments=[dict(allocation=0), dict(allocation=1), dict(integer=0 if compact else channels)],
                   allocations=[])
    for identity, elements in enumerate((ni, no)):
        base = (identity+1)*0x1000000000
        allocation = dict(identity=identity, base=base, virtual_base=base, size=elements*4+32,
                          live=True, readable=identity == 0, writable=identity == 1)
        if compact:
            witness['arguments'][identity]['extent'] = elements
            allocation['buffer'] = dict(kind='segments', segments=[
                dict(size=elements*4, buffer=dict(kind='pattern', bytes=[0 if identity == 0 else 165])),
                dict(size=32, buffer=dict(kind='pattern', bytes=[0xD0+identity]))])
        else:
            data = (struct.pack('<'+str(elements)+'I', *[EDGE_WORDS[i % len(EDGE_WORDS)] for i in range(elements)])
                    if identity == 0 else bytes([165])*elements*4)
            allocation['bytes'] = list(data+bytes([0xD0+identity])*32)
        witness['allocations'].append(allocation)
    witness['allocations'].append(dict(identity=2, base=0x3000000000, virtual_base=0x3000000000,
        size=19, live=True, readable=True, writable=False, bytes=list(range(19))))
    if compact:
        witness['windows'] = [dict(identity=i, start=offset, count=32)
            for i, elements in enumerate((ni, no)) for offset in (0, elements*4)]
        witness['windows'].append(dict(identity=2, start=0, count=19))
    return '\n'.join(lines).encode(), contract, witness


def value_cases(shape=SMALL):
    if shape == FULL:
        raise ValueError('full-capacity data require a streaming generator')
    count = shape[0]*shape[1]*shape[2]
    patterns = dict(positive=[0x3F000000, 0x3F800000, 0x40000000],
        negative=[0xBF800000, 0xC0000000, 0xC0400000], zeros=[0, 0x80000000],
        negative_zero=[0x80000000], cancellation=[0x4B800000, 0x3F800000, 0xCB800000],
        infinities=[0xFF800000, 0x7F800000], overflow=[0x7F7FFFFF],
        nan_payloads=[0x7F800123, 0xFFC00456, 0x7FC00789, 0xFF800ABC],
        subnormals=[1, 0x80000001, 0x7FFFFF, 0x807FFFFF], mixed=EDGE_WORDS)
    return {label: [pattern[i % len(pattern)] for i in range(count)] for label, pattern in patterns.items()}


def save_fixture(directory, shape=SMALL, **parameters):
    directory = Path(directory); directory.mkdir(parents=True, exist_ok=True)
    source, contract, witness = fixture(shape, **parameters)
    (directory/'source.mlir').write_bytes(source)
    for name, value in [('contract.json', contract), ('witness.json', witness)]:
        (directory/name).write_text(json.dumps(value, indent=2)+'\n')
    return source, contract, witness
