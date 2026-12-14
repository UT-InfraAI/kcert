"""Strict BF16 GEMM through the Session model and guarded scalar refinement."""

import struct

from test_bfloat_gemv import CORE
from kcert import Session


SOURCE = b"""
module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @bfloat_gemm(%a: memref<6xbf16>, %b: memref<6xbf16>, %out: memref<4xf32>) kernel
      attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %two = arith.constant 2 : index
      %three = arith.constant 3 : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %two step %one {
        %a_base = arith.muli %row, %three : index
        %out_base = arith.muli %row, %two : index
        scf.for %col = %zero to %two step %one {
          %b_base = arith.muli %col, %three : index
          %sum = scf.for %i = %zero to %three step %one iter_args(%carry = %initial) -> (f32) {
            %ai = arith.addi %a_base, %i : index
            %bi = arith.addi %b_base, %i : index
            %av = memref.load %a[%ai] : memref<6xbf16>
            %bv = memref.load %b[%bi] : memref<6xbf16>
            %x = arith.extf %av : bf16 to f32
            %y = arith.extf %bv : bf16 to f32
            %product = arith.mulf %x, %y : f32
            %next = arith.addf %carry, %product : f32
            scf.yield %next : f32
          }
          %offset = arith.addi %out_base, %col : index
          memref.store %sum, %out[%offset] : memref<4xf32>
        }
      }
      gpu.return
    }
  }
}
"""
CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [{"argument": i, "role": role, "alignment": 16}
                for i, role in enumerate(("input", "input", "output"))],
    "scalars": [],
    "separations": [[0, 2], [1, 2]],
}
EXPECTED = [-2, 7, -2, 16]


def caller():
    a = struct.pack("<6H", 0x3F80, 0x4000, 0x4040, 0x4080, 0x40A0, 0x40C0)
    b = struct.pack("<6H", 0x3F80, 0, 0xBF80, 0, 0x4000, 0x3F80)
    return {
        "arguments": [{"allocation": i} for i in range(3)],
        "allocations": [
            {"identity": i, "base": 4096 * (i + 1), "virtual_base": 4096 * (i + 1),
             "size": len(data), "live": True, "readable": i != 2, "writable": i == 2, "bytes": list(data)}
            for i, data in enumerate((a, b, bytes(16)))
        ],
    }


def make_sessions(witness, target, **kwargs):
    reference = Session(SOURCE, CONTRACT, witness=witness, target=target, executable=CORE, **kwargs)
    return reference, reference.lower("bfloat_gemm", "floating.bf16-dot.fma", at=[5, 2, 1, 4])


def check_output(allocations):
    return list(struct.unpack("<4f", bytes(allocations[2]["bytes"])))

