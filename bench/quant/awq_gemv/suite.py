"""Source package, complete caller bytes, and exact ordered GEMV observations."""
import json
from pathlib import Path

from bench.quant.awq_gemv.reference import gemv, round_bits
from bench.quant.awq_dequantize.suite import pack_lanes

PACKAGE = Path(__file__).resolve().parent
K, N, GROUP_SIZE = 256, 16, 128
COUNTS = (0, 1, 127, 128, 129, 256)


def check_shape(k, columns, group_size):
    """Check storage dimensions. Compiler admission checks numerical eligibility."""
    if any(type(v) is not int or v <= 0 for v in (k, columns, group_size)):
        raise ValueError("shape dimensions must be positive integers")
    if columns % 8 or k % group_size:
        raise ValueError("AWQ needs eight packed columns and complete scale groups")


def fixture_values(fmt="f16"):
    weights = [pack_lanes([(row*3+column*5) % 16 for column in range(pack*8, pack*8+8)])
               for row in range(K) for pack in range(N//8)]
    zeros = [pack_lanes([(group*7+column*3) % 16 for column in range(pack*8, pack*8+8)])
             for group in range(K//GROUP_SIZE) for pack in range(N//8)]
    scales = [round_bits(1/(2**(1+(group+column) % 6)), fmt)
              for group in range(K//GROUP_SIZE) for column in range(N)]
    activations = [round_bits(((row*7) % 17-8)/8, fmt) for row in range(K)]
    return weights, zeros, scales, activations


def make_contract(fmt="f16", *, one_column=False, k=K, columns=N, group_size=GROUP_SIZE):
    K, N, GROUP_SIZE = k, columns, group_size
    check_shape(K, N, GROUP_SIZE)
    width = 2 if fmt == "f16" else 4
    sizes = (K*(N//8)*4, (K//GROUP_SIZE)*(N//8)*4, (K//GROUP_SIZE)*N*width, K*width, (1 if one_column else N)*width)
    return {"schema": "kcert.source-contract/v1",
            "scalars": [{"argument": 5, "lower": 0, "upper": K}, {"argument": 6, "lower": 0, "upper": 1}],
            "buffers": [{"argument": i, "alignment": 4 if i < 2 else width,
                         "readable": i < 4, "writable": i == 4,
                         "initialized": [{"start": ["view_offset", i], "length": ["constant", size]}] if i < 4 else []}
                        for i, size in enumerate(sizes)],
            "separations": [[i, 4] for i in range(4)]}


def make_caller(rows=129, vectors=1, fmt="f16", *, one_column=False):
    if type(rows) is not int or not 0 <= rows <= K or type(vectors) is not int or not 0 <= vectors <= 1:
        raise ValueError("caller dimensions outside the contract")
    width = 2 if fmt == "f16" else 4
    weights, zeros, scales, activations = fixture_values(fmt)
    payloads = [b"".join(x.to_bytes(4, "little") for x in weights),
                b"".join(x.to_bytes(4, "little") for x in zeros),
                b"".join(x.to_bytes(width, "little") for x in scales),
                b"".join(x.to_bytes(width, "little") for x in activations),
                bytes([0xA5])*((1 if one_column else N)*width)]
    allocations = [{"identity": i, "base": 1048576*(i+1), "virtual_base": 1048576*(i+1),
                    "size": len(payload)+16, "live": True, "readable": True, "writable": i == 4,
                    "bytes": list(payload+bytes([0xD0+i])*16)} for i, payload in enumerate(payloads)]
    return {"arguments": [{"allocation": i} for i in range(5)]+[{"integer": rows}, {"integer": vectors}],
            "allocations": allocations}


def expected_observation(caller, fmt="f16", *, one_column=False):
    entries = {entry["identity"]: entry for entry in caller["allocations"]}
    ids = [caller["arguments"][i]["allocation"] for i in range(5)]
    width = 2 if fmt == "f16" else 4
    expected = {identity: bytearray(entry["bytes"]) for identity, entry in entries.items()}
    if caller["arguments"][6]["integer"]:
        def read(argument, count, size):
            raw = bytes(entries[ids[argument]]["bytes"])
            return [int.from_bytes(raw[i*size:(i+1)*size], "little") for i in range(count)]
        result = gemv(read(0, K*(N//8), 4), read(1, (K//GROUP_SIZE)*(N//8), 4),
                      read(2, (K//GROUP_SIZE)*N, width), read(3, K, width),
                      rows=caller["arguments"][5]["integer"], columns=N, group_size=GROUP_SIZE,
                      storage=fmt, result=fmt, selected_columns=[0] if one_column else None)
        payload = b"".join(bits.to_bytes(width, "little") for bits in result)
        expected[ids[4]][:len(payload)] = payload
    return {"allocations": [{"identity": entry["identity"], "bytes": list(expected[entry["identity"]])}
                            for entry in caller["allocations"]]}


def load(variant="f16"):
    directory = PACKAGE if variant == "f16" else PACKAGE/variant
    return ((directory/"source.mlir").read_bytes(), json.loads((directory/"contract.json").read_text()),
            json.loads((directory/"witness.json").read_text()))


def source(fmt="f16", *, one_column=False, k=K, columns=N, group_size=GROUP_SIZE):
    """Readable source with an explicit scalar FP32 fold and fixed operation order."""
    K, N, GROUP_SIZE = k, columns, group_size
    check_shape(K, N, GROUP_SIZE)
    width, packed, groups = (1 if one_column else N), N//8, K//GROUP_SIZE
    conversions = ("%weight32 = arith.extf %dequantized : f16 to f32\n"
                   "            %activation32 = arith.extf %activation : f16 to f32") if fmt == "f16" else ""
    term = "arith.mulf %activation32, %weight32 : f32" if fmt == "f16" else "arith.mulf %activation, %dequantized : f32"
    final = "%result = arith.truncf %sum : f32 to f16" if fmt == "f16" else ""
    result = "%result" if fmt == "f16" else "%sum"
    shift = ("%shift = arith.constant 0 : i32" if one_column else
             "%lane = arith.remui %column, %eight : index\n"
             "          %parity = arith.remui %lane, %two : index\n"
             "          %half_lane = arith.divui %lane, %two : index\n"
             "          %high_shift = arith.muli %parity, %sixteen : index\n"
             "          %low_shift = arith.muli %half_lane, %four : index\n"
             "          %shift_index = arith.addi %high_shift, %low_shift : index\n"
             "          %shift = arith.index_castui %shift_index : index to i32")
    program = f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @awq_gemv(%qweight: memref<{K*packed}xi32>, %qzeros: memref<{groups*packed}xi32>, %scales: memref<{groups*N}x{fmt}>, %activations: memref<{K}x{fmt}>, %output: memref<{width}x{fmt}>, %rows: index, %vectors: index) kernel {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %two = arith.constant 2 : index
      %four = arith.constant 4 : index
      %eight = arith.constant 8 : index
      %sixteen = arith.constant 16 : index
      %columns = arith.constant {width} : index
      %matrix_columns = arith.constant {N} : index
      %packed_columns = arith.constant {packed} : index
      %group_size = arith.constant {GROUP_SIZE} : index
      %rows_capacity = arith.constant {K} : index
      %mask = arith.constant 15 : i32
      %initial = arith.constant 0.0 : f32
      scf.for %batch = %zero to %vectors step %one {{
        %activation_base = arith.muli %batch, %rows_capacity : index
        %output_base = arith.muli %batch, %columns : index
        scf.for %column = %zero to %columns step %one {{
          %packed_column = arith.divui %column, %eight : index
          {shift}
          %sum = scf.for %row = %zero to %rows step %one iter_args(%acc = %initial) -> (f32) {{
            %group = arith.divui %row, %group_size : index
            %weight_base = arith.muli %row, %packed_columns : index
            %weight_index = arith.addi %weight_base, %packed_column : index
            %zero_base = arith.muli %group, %packed_columns : index
            %zero_index = arith.addi %zero_base, %packed_column : index
            %scale_base = arith.muli %group, %matrix_columns : index
            %scale_index = arith.addi %scale_base, %column : index
            %activation_index = arith.addi %activation_base, %row : index
            %packed_weight = memref.load %qweight[%weight_index] : memref<{K*packed}xi32>
            %packed_zero = memref.load %qzeros[%zero_index] : memref<{groups*packed}xi32>
            %shifted_weight = arith.shrui %packed_weight, %shift : i32
            %shifted_zero = arith.shrui %packed_zero, %shift : i32
            %weight = arith.andi %shifted_weight, %mask : i32
            %zero_point = arith.andi %shifted_zero, %mask : i32
            %difference = arith.subi %weight, %zero_point : i32
            %converted = arith.sitofp %difference : i32 to {fmt}
            %scale = memref.load %scales[%scale_index] : memref<{groups*N}x{fmt}>
            %dequantized = arith.mulf %converted, %scale : {fmt}
            %activation = memref.load %activations[%activation_index] : memref<{K}x{fmt}>
            {conversions}
            %product = {term}
            %next = arith.addf %acc, %product : f32
            scf.yield %next : f32
          }}
          {final}
          %output_index = arith.addi %output_base, %column : index
          memref.store {result}, %output[%output_index] : memref<{width}x{fmt}>
        }}
      }}
      gpu.return
    }}
  }}
}}
'''
    return ('\n'.join(line.rstrip() for line in program.splitlines())+'\n').encode()
