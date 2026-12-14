"""BitNet source, caller domain, and independent scalar reference.

The input layout is Torque v2's interleaved row-major uint32 layout at
ddb650c91af2b004a1c0741410c60bd2136e51fd. Scales are readonly buffers because
the public source ABI does not admit floating scalar arguments.
"""
from __future__ import annotations

import struct

TORQUE_REVISION = "ddb650c91af2b004a1c0741410c60bd2136e51fd"
SHAPES = ((2560, 2560), (3840, 2560), (13824, 2560), (2560, 6912),
          (3200, 3200), (4800, 3200), (20480, 3200), (3200, 10240))
GUARD = 16


def f32(value):
    return struct.unpack("<f", struct.pack("<f", value))[0]


def pack_codes(codes):
    """Pack logical 4*i+j at 2*i+8*j; never silently wrap a bad code."""
    if len(codes) != 16 or any(type(c) is not int or not 0 <= c <= 3 for c in codes):
        raise ValueError("sixteen two-bit integer codes required")
    return sum(c << (2*(j//4) + 8*(j % 4)) for j, c in enumerate(codes))


def unpack_codes(word):
    return [(word >> (2*(j//4) + 8*(j % 4))) & 3 for j in range(16)]


def reference(activations, words, n, k, scales):
    """Integer dot, signed conversion, then two separately rounded multiplies."""
    if len(activations) != k or len(words) != n*k//16:
        raise ValueError("reference input extent mismatch")
    result = bytearray()
    for row in range(n):
        acc = 0
        for kp in range(k//16):
            for j, code in enumerate(unpack_codes(words[row*(k//16)+kp])):
                a = activations[kp*16+j]
                a = a if a < 128 else a-256
                acc += a*(code-2)
        result += struct.pack("<f", f32(f32(f32(acc)*scales[0])*scales[1]))
    return bytes(result)


def source(n=16, k=32):
    if n <= 0 or n % 16 or k <= 0 or k % 16 or 256*k >= 2**31:
        raise ValueError("positive N,K multiples of sixteen with int32 headroom required")
    kp = k//16
    lines = [f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @bitnet(%activation: memref<{k}xi8>, %weight: memref<{n*kp}xi32>, %scales: memref<2xf32>, %output: memref<{n}xf32>, %groups: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %columns = arith.constant 16 : index
      %words = arith.constant {kp} : index
      %pitch = arith.constant {16*kp} : index
      %izero = arith.constant 0 : i32
      %mask = arith.constant 3 : i32
      %bias = arith.constant 2 : i32
      scf.for %group = %zero to %groups step %one {{
        %group_base = arith.muli %group, %pitch : index
        %out_base = arith.muli %group, %columns : index
        scf.for %column = %zero to %columns step %one {{
          %column_base = arith.muli %column, %words : index
          %weight_base = arith.addi %group_base, %column_base : index
          %sum = scf.for %kp = %zero to %words step %one iter_args(%acc = %izero) -> (i32) {{
            %wi = arith.addi %weight_base, %kp : index
            %packed = memref.load %weight[%wi] : memref<{n*kp}xi32>
            %ai = arith.muli %kp, %columns : index''']
    previous = "acc"
    for j in range(16):
        shift = 2*(j//4) + 8*(j % 4)
        lines.append(f'''            %j{j} = arith.constant {j} : index
            %s{j} = arith.constant {shift} : i32
            %aidx{j} = arith.addi %ai, %j{j} : index
            %a{j} = memref.load %activation[%aidx{j}] : memref<{k}xi8>
            %wide{j} = arith.extsi %a{j} : i8 to i32
            %shifted{j} = arith.shrui %packed, %s{j} : i32
            %code{j} = arith.andi %shifted{j}, %mask : i32
            %w{j} = arith.subi %code{j}, %bias : i32
            %product{j} = arith.muli %wide{j}, %w{j} : i32
            %sum{j} = arith.addi %{previous}, %product{j} : i32''')
        previous = f"sum{j}"
    lines.append(f'''            scf.yield %{previous} : i32
          }}
          %scale0 = memref.load %scales[%zero] : memref<2xf32>
          %scale1 = memref.load %scales[%one] : memref<2xf32>
          %float = arith.sitofp %sum : i32 to f32
          %scaled = arith.mulf %float, %scale0 : f32
          %result = arith.mulf %scaled, %scale1 : f32
          %oi = arith.addi %out_base, %column : index
          memref.store %result, %output[%oi] : memref<{n}xf32>
        }}
      }}
      gpu.return
    }}
  }}
}}
''')
    return "\n".join(lines).encode("ascii")


def contract(n=16, k=32):
    sizes, alignments = (k, n*k//4, 8, n*4), (16, 4, 4, 4)
    return {"schema": "kcert.source-contract/v1",
            "scalars": [{"argument": 4, "lower": 0, "upper": n//16}],
            "buffers": [{"argument": i, "alignment": alignments[i],
                         "readable": i != 3, "writable": i == 3,
                         "initialized": [{"start": ["view_offset", i], "length": ["constant", size]}]
                         if i != 3 else []} for i, size in enumerate(sizes)],
            "separations": [[i, 3] for i in range(3)]}


def caller(n=16, k=32, *, groups=None, case=0):
    """Compact patterns cover large shapes without dense JSON or file races."""
    if groups is None:
        groups = n//16
    patterns = (
        ([128, 127, 0, 255, 1, 129, 64, 192]*2, [1, 2, 3, 2, 3, 1, 2, 1]*2),
        ([128]*16, [3]*16),
        ([127]*16, [1]*16),
        ([128, 127]*8, [0, 3, 2, 1]*4),
    )
    a, codes = patterns[case]
    scales = (f32(1/127), f32(0.75))
    payloads = (bytes(a), struct.pack("<I", pack_codes(codes)), struct.pack("<2f", *scales), b"\xa5")
    sizes = (k, n*k//4, 8, n*4)
    allocations = []
    for i, (data, size) in enumerate(zip(payloads, sizes)):
        base = (i+1)*2**30
        allocations.append({"identity": i, "base": base, "virtual_base": base,
                            "size": size+GUARD, "live": True, "readable": True,
                            "writable": i == 3, "buffer": {"kind": "segments", "segments": [
                                {"size": size, "buffer": {"kind": "pattern", "bytes": list(data)}},
                                {"size": GUARD, "buffer": {"kind": "pattern", "bytes": [0xd0+i]}}]}})
    result = {"arguments": [{"allocation": i} for i in range(4)]+[{"integer": groups}],
              "allocations": allocations}
    if max(sizes) > 1024**2:
        result["windows"] = [{"identity": 3, "start": 0, "count": min(n*4+GUARD, 65536)}]
    return result


def expected_output(n, k, *, groups=None, case=0):
    from runtime.launch.caller_buffers import buffer_bytes
    call = caller(n, k, groups=groups, case=case)
    def read(i, start, size):
        a = call["allocations"][i]
        return buffer_bytes(a["buffer"], a["size"], start, size)
    count = call["arguments"][-1]["integer"]*16
    # This fixture repeats one packed word in every row; evaluate one row
    # independently, then retain inactive output and allocation guard bytes.
    word = struct.unpack("<I", read(1, 0, 4))[0]
    row = reference(read(0, 0, k), [word]*(k//16), 1, k, struct.unpack("<2f", read(2, 0, 8)))
    return row*count + read(3, count*4, (n-count)*4+GUARD)
