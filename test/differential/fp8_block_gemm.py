"""Blockwise-scaled E4M3 x E4M3 contraction tile (#1549): source, contract and callers.

The source computes, per output cell, ``acc = +0`` and for every K-block ``b``
``acc = fl(acc + fl(p_b * s[b]))`` where ``p_b`` is the strict FP32 fold from
``+0`` over the 32 widened E4M3 products of the block. ``contraction.fp8_block_mma_gemm``
replaces each ``p_b`` by one zero-seeded ``wgmma.m64n8k32.f32.e4m3.e4m3``.
"""

from __future__ import annotations

from copy import deepcopy
import random
import struct

POLICY = "fp8-block-gemm-native/v1"
PASS = "contraction.fp8_block_mma_gemm"
STAGE = "fp8_block_gemm"
SITE = [7]
ROWS = 64
COLUMNS = 8
TERMS = 32
FAMILIES = ("uniform", "subnormal", "mixed_exponents", "cancellation", "truncation_pileup")


def source(blocks: int = 4, rows: int = ROWS, columns: int = COLUMNS, op: str = "arith.addf",
           terms: int = TERMS) -> bytes:
    """The strict source tile; ``op`` replaces the accumulator update (negative tests)."""
    k = blocks * TERMS
    a_ty, b_ty = f"memref<{rows * k}xf8E4M3FN>", f"memref<{columns * k}xf8E4M3FN>"
    s_ty, o_ty = f"memref<{blocks}xf32>", f"memref<{rows * columns}xf32>"
    body = [
        "%k0 = arith.muli %blk, %c32 : index",
        "%ka0 = arith.addi %a_base, %k0 : index",
        "%kb0 = arith.addi %b_base, %k0 : index",
        f"%sv = memref.load %s[%blk] : {s_ty}",
    ]
    for j in range(terms):
        if j:
            body += [f"%ka{j} = arith.addi %ka{j - 1}, %one : index",
                     f"%kb{j} = arith.addi %kb{j - 1}, %one : index"]
        carry = "%initial" if j == 0 else f"%p{j - 1}"
        body += [f"%av{j} = memref.load %a[%ka{j}] : {a_ty}",
                 f"%bv{j} = memref.load %b[%kb{j}] : {b_ty}",
                 f"%x{j} = arith.extf %av{j} : f8E4M3FN to f32",
                 f"%y{j} = arith.extf %bv{j} : f8E4M3FN to f32",
                 f"%pr{j} = arith.mulf %x{j}, %y{j} : f32",
                 f"%p{j} = arith.addf {carry}, %pr{j} : f32"]
    body += [f"%scaled = arith.mulf %p{terms - 1}, %sv : f32",
             f"%next = {op} %acc, %scaled : f32",
             "scf.yield %next : f32"]
    inner = "\n".join(" " * 12 + line for line in body)
    return f"""
module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{STAGE}(%a: {a_ty}, %b: {b_ty}, %s: {s_ty}, %out: {o_ty}, %rows: index) kernel
      attributes {{known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>}} {{
      %zero = arith.constant 0 : index
      %one = arith.constant 1 : index
      %eight = arith.constant {columns} : index
      %kdim = arith.constant {k} : index
      %c32 = arith.constant 32 : index
      %nb = arith.constant {blocks} : index
      %initial = arith.constant 0.0 : f32
      scf.for %row = %zero to %rows step %one {{
        %a_base = arith.muli %row, %kdim : index
        %out_base = arith.muli %row, %eight : index
        scf.for %col = %zero to %eight step %one {{
          %b_base = arith.muli %col, %kdim : index
          %sum = scf.for %blk = %zero to %nb step %one iter_args(%acc = %initial) -> (f32) {{
{inner}
          }}
          %offset = arith.addi %out_base, %col : index
          memref.store %sum, %out[%offset] : {o_ty}
        }}
      }}
      gpu.return
    }}
  }}
}}
""".encode()


def contract(rows: int = ROWS) -> dict:
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [{"argument": i, "role": role, "alignment": 16}
                    for i, role in enumerate(("input", "input", "input", "output"))],
        "scalars": [{"argument": 4, "lower": 0, "upper": rows}],
        "separations": [[0, 3], [1, 3], [2, 3]],
    }


# ---- E4M3 (f8E4M3FN) and FP32 codecs ------------------------------------------------------

def e4m3_value(raw: int) -> float | None:
    """The exact value of an E4M3FN code (None for the NaN codes 0x7f and 0xff)."""
    exponent, mantissa = (raw >> 3) & 15, raw & 7
    if exponent == 15 and mantissa == 7:
        return None
    magnitude = mantissa * 2.0 ** -9 if exponent == 0 else (8 + mantissa) * 2.0 ** (exponent - 10)
    return -magnitude if raw & 0x80 else magnitude


def e4m3_code(exponent: int, mantissa: int, sign: int = 0) -> int:
    """The code with the given biased exponent (0..15) and mantissa (never the NaN code)."""
    exponent = max(0, min(15, exponent))
    if exponent == 15:
        mantissa = min(mantissa, 6)
    return (sign << 7) | (exponent << 3) | (mantissa & 7)


def f32_bits(value: float) -> int:
    return struct.unpack("<I", struct.pack("<f", value))[0]


def f32_value(bits: int) -> float:
    return struct.unpack("<f", struct.pack("<I", bits))[0]


# ---- Callers ----------------------------------------------------------------------------

def operands(family: str, blocks: int = 4, seed: int = 0, rows: int = ROWS) -> tuple[list[int], list[int], list[float]]:
    """E4M3 codes of A (rows x K) and B^T (8 x K), and one FP32 scale per block."""
    rng = random.Random(f"{family}/{blocks}/{seed}")
    k = blocks * TERMS

    def code(exponent, sign=None, mantissa=None):
        return e4m3_code(exponent, rng.randrange(8) if mantissa is None else mantissa,
                         rng.randrange(2) if sign is None else sign)

    if family == "uniform":
        a = [code(rng.randint(4, 11)) for _ in range(rows * k)]
        b = [code(rng.randint(4, 11)) for _ in range(COLUMNS * k)]
        scales = [rng.choice((1.0, 0.5, 2.0 ** -7, 3.0, 2.0 ** 9)) for _ in range(blocks)]
    elif family == "subnormal":
        a = [code(rng.choice((0, 1))) for _ in range(rows * k)]
        b = [code(rng.choice((0, 1, 7))) for _ in range(COLUMNS * k)]
        scales = [rng.choice((2.0 ** 60, 2.0 ** -40, 1.0)) for _ in range(blocks)]
    elif family == "mixed_exponents":
        a = [code(rng.randint(0, 15)) for _ in range(rows * k)]
        b = [code(rng.randint(0, 15)) for _ in range(COLUMNS * k)]
        scales = [rng.choice((1.0, -1.25, 2.0 ** -20, 2.0 ** 20)) * (1 + rng.random()) for _ in range(blocks)]
    elif family == "cancellation":
        # Equal and opposite large products cancel inside each block; two small products remain.
        a, b = [], []
        for _ in range(rows):
            for _ in range(blocks):
                large = [code(rng.randint(10, 14), sign=0) for _ in range(15)]
                small = [code(rng.randint(1, 4), sign=0)]
                a.extend(large + small + [w ^ 0x80 for w in large] + small)
        for _ in range(COLUMNS):
            for _ in range(blocks):
                large = [code(rng.randint(10, 14), sign=0) for _ in range(15)]
                small = [code(rng.randint(1, 4), sign=0)]
                b.extend(large + small + large + small)
        scales = [rng.choice((1.0, 2.0 ** -10, 2.0 ** 10)) for _ in range(blocks)]
        # The large partials of other blocks would hide the residue; cancel across blocks too.
        scales[-1] = -scales[0] if blocks > 1 else scales[0]
    elif family == "truncation_pileup":
        # One large product and 31 same-sign products about 2^-s smaller per block, so the
        # per-term losses below the tensor-core alignment window add up.
        a = []
        for row in range(rows):
            shift = 1 + row % 12
            for _ in range(blocks):
                a.append(e4m3_code(14, 0))
                a.extend(e4m3_code(max(0, 14 - shift), 7) for _ in range(TERMS - 1))
        one = e4m3_code(7, 0)
        b = []
        for col in range(COLUMNS):
            for _ in range(blocks):
                b.append(one)
                b.extend([one ^ (0x80 if col & 1 else 0)] * (TERMS - 1))
        scales = [1.0, 2.0 ** -3, 7.0, 0.75][:blocks]
    else:
        raise ValueError(family)
    return a, b, scales


def caller(a: list[int], b: list[int], scales: list[float], active_rows: int = ROWS, rows: int = ROWS) -> dict:
    data = (bytes(a), bytes(b), struct.pack(f"<{len(scales)}f", *scales), bytes([0xA5]) * (rows * COLUMNS * 4))
    return {
        "arguments": [{"allocation": i} for i in range(4)] + [{"integer": active_rows}],
        "allocations": [
            {"identity": i, "base": 4096 * (i + 1) * 4, "virtual_base": 4096 * (i + 1) * 4,
             "size": len(raw), "live": True, "readable": i != 3, "writable": i == 3, "bytes": list(raw)}
            for i, raw in enumerate(data)
        ],
    }


def family_caller(family: str, blocks: int = 4, seed: int = 0, active_rows: int = ROWS) -> dict:
    return caller(*operands(family, blocks, seed), active_rows=active_rows)


def with_bytes(original: dict, allocation: int, offset: int, raw: bytes) -> dict:
    changed = deepcopy(original)
    data = changed["allocations"][allocation]["bytes"]
    data[offset:offset + len(raw)] = list(raw)
    return changed

