"""Generate fixed padded average pooling with unrestricted FP32 inputs."""
import struct

SMALL = (2, 12)
FULL = (64 * 128, 65536)
EDGE_WORDS = (0, 0x80000000, 1, 0x80000001, 0x007FFFFF, 0x807FFFFF,
              0x00800000, 0x80800000, 0x3F800000, 0xBF800000,
              0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000,
              0x7FC12345, 0xFFC12345, 0x7FA12345, 0xFFA12345)


def fixture(channels=2, length=12, *, compact=False, words=None):
    if channels < 1 or length < 4:
        raise ValueError('positive channels and length at least padding four required')
    ni, no = channels * length, channels * (length + 1)
    source = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @avg_pool1d(%input: memref<{ni}xf32>, %output: memref<{no}xf32>, %channels: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %length = arith.constant {length} : index
      %outputs = arith.constant {length + 1} : index
      %window = arith.constant 8 : index
      %bias = arith.constant {length - 4} : index
      %twice_length = arith.constant {2 * length} : index
      %zero_float = arith.constant 0.0 : f32
      %reciprocal = arith.constant 0.125 : f32
      scf.for %channel = %zero to %channels step %one {{
        %base = arith.muli %channel, %length : index
        %out_base = arith.muli %channel, %outputs : index
        scf.for %position = %zero to %outputs step %one {{
          %sum = scf.for %lane = %zero to %window step %one iter_args(%acc = %zero_float) -> (f32) {{
            %unbiased = arith.addi %position, %lane : index
            %biased = arith.addi %unbiased, %bias : index
            %local = arith.remui %biased, %length : index
            %address = arith.addi %base, %local : index
            %loaded = memref.load %input[%address] : memref<{ni}xf32>
            %left_pad = arith.cmpi ult, %biased, %length : index
            %right_pad = arith.cmpi uge, %biased, %twice_length : index
            %invalid = arith.ori %left_pad, %right_pad : i1
            %x = arith.select %invalid, %zero_float, %loaded : f32
            %next = arith.addf %acc, %x : f32
            scf.yield %next : f32
          }}
          %result = arith.mulf %sum, %reciprocal : f32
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
                'buffers': [{'argument': 0, 'alignment': 4, 'readable': True, 'writable': False,
                             'initialized': [{'start': ['view_offset', 0], 'length': ['constant', ni * 4]}]},
                            {'argument': 1, 'alignment': 4, 'readable': False, 'writable': True, 'initialized': []}],
                'separations': [[0, 1]]}
    caller = {'arguments': [{'allocation': 0}, {'allocation': 1}, {'integer': 0 if compact else channels}], 'allocations': []}
    for identity, elements in enumerate((ni, no)):
        base = (identity + 1) * 0x1000000000
        entry = {'identity': identity, 'base': base, 'virtual_base': base, 'size': elements * 4 + 32,
                 'live': True, 'readable': identity == 0, 'writable': identity == 1}
        if compact:
            caller['arguments'][identity]['extent'] = elements
            entry['buffer'] = {'kind': 'segments', 'segments': [
                {'size': elements * 4, 'buffer': {'kind': 'pattern', 'bytes': [0, 0, 0, 0x3F] if identity == 0 else [0xA5]}},
                {'size': 32, 'buffer': {'kind': 'pattern', 'bytes': [0xD0 + identity]}}]}
        else:
            values = words if words is not None else [EDGE_WORDS[i % len(EDGE_WORDS)] for i in range(ni)]
            if len(values) != ni:
                raise ValueError('words must fill the input capacity')
            data = struct.pack('<' + str(ni) + 'I', *values) if identity == 0 else bytes([0xA5]) * (elements * 4)
            entry['bytes'] = list(data + bytes([0xD0 + identity]) * 32)
        caller['allocations'].append(entry)
    if compact:
        caller['windows'] = [{'identity': i, 'start': offset, 'count': 32}
                             for i, elements in enumerate((ni, no)) for offset in (0, elements * 4)]
    return source, contract, caller
