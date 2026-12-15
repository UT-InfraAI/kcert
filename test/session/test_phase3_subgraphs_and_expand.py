"""Phase 3 tests: SubgraphRegistry (Session.lower K->M / 1->1) and Session.expand (1->K)."""
from __future__ import annotations

import copy
import json
import math
import os
from pathlib import Path
import struct
import tempfile
import unittest

from bench.kernelbench.l2.gemm.problems import PROBLEMS, chain_of
from kcert import Rejected, Session, discover_subgraphs

ROOT = Path(__file__).resolve().parents[2]
NATIVE_CORE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core"))


def _f32_bytes(vals: list[float]) -> list[int]:
    out: list[int] = []
    for v in vals:
        out.extend(struct.pack("<f", float(v)))
    return out


def _bytes_to_f32(raw: list[int]) -> list[float]:
    b = bytes(raw)
    return [struct.unpack("<f", b[i : i + 4])[0] for i in range(0, len(b), 4)]


def _make_caller(buffers: list[tuple[list[int], int]], scalars: list[int] | None = None) -> dict:
    step = 1 << 36
    allocs = []
    args = []
    for idx, (data, extent) in enumerate(buffers):
        base = (idx + 1) * step
        sz = max(32, len(data))
        padded = list(data) + [0] * (sz - len(data))
        allocs.append(
            {
                "identity": idx,
                "base": base,
                "virtual_base": base,
                "size": sz,
                "live": True,
                "readable": True,
                "writable": True,
                "bytes": padded,
            }
        )
        args.append({"allocation": idx, "offset": 0, "extent": extent, "stride": 1})
    for sv in scalars or []:
        args.append({"integer": int(sv)})
    return {"arguments": args, "allocations": allocs}


def _strip_gpu_wrapper_to_func(src_bytes: bytes, new_sym: str) -> str:
    """Convert a legacy `gpu.func @old(...) kernel { ... gpu.return }` module into a serial `func.func @new_sym(...)`."""
    lines = src_bytes.decode("ascii").splitlines()
    out: list[str] = []
    inside = False
    depth = 0
    for ln in lines:
        s = ln.strip()
        if not inside:
            if s.startswith("gpu.func "):
                # Extract signature between '(' and ')' (may span multiple lines)
                inside = True
                hdr = s[len("gpu.func ") :]
                # Replace @old with @new_sym
                at_end = hdr.index("(")
                hdr = f"@{new_sym}" + hdr[at_end:]
                hdr = hdr.replace(") kernel", ")")
                if "attributes {" in hdr:
                    hdr = hdr[: hdr.index("attributes {")].rstrip() + " {"
                depth += ln.count("{") - ln.count("}")
                out.append("  func.func " + hdr)
        else:
            depth += ln.count("{") - ln.count("}")
            if depth <= 0:
                out.append("  }")
                break
            if "attributes {" in s and "known_grid_size" in s:
                out[-1] = out[-1].rstrip() + " {"
                continue
            if s == "gpu.return":
                out.append("    return")
            else:
                # Re-indent cleanly
                stripped = ln[4:] if ln.startswith("    ") else ln
                out.append(stripped.replace(") kernel", ")"))
    return "\n".join(out)


# ---------------------------------------------------------------------------
# Fixture 1: Stable-row softmax tail (rows=2, width=128, leaves=32, tile=1)
#            preceded by an independent `side` stage and an upstream `scale` stage.
# ---------------------------------------------------------------------------
STABLE_ROW_TAIL_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%u: memref<16xf32>, %v: memref<16xf32>, %x: memref<256xf32>, %out: memref<256xf32>, %rows: index) {
    %dropped = memref.alloc() : memref<256xf32>
    %rowmax_p = memref.alloc() : memref<64xf32>
    %rowmax = memref.alloc() : memref<2xf32>
    %rowsum_p = memref.alloc() : memref<64xf32>
    %rowsum = memref.alloc() : memref<2xf32>
    %c128 = arith.constant 128 : index
    %count = arith.muli %rows, %c128 : index
    func.call @side(%u, %v) {kcert.stage = "side"} : (memref<16xf32>, memref<16xf32>) -> ()
    func.call @scale(%x, %dropped, %count) {kcert.stage = "scale"} : (memref<256xf32>, memref<256xf32>, index) -> ()
    func.call @rowmax_partial(%dropped, %rowmax_p, %rows) {kcert.stage = "rowmax_partial"} : (memref<256xf32>, memref<64xf32>, index) -> ()
    func.call @rowmax_final(%rowmax_p, %rowmax, %rows) {kcert.stage = "rowmax_final"} : (memref<64xf32>, memref<2xf32>, index) -> ()
    func.call @rowsum_partial(%dropped, %rowmax, %rowsum_p, %rows) {kcert.stage = "rowsum_partial"} : (memref<256xf32>, memref<2xf32>, memref<64xf32>, index) -> ()
    func.call @rowsum_final(%rowsum_p, %rowsum, %rows) {kcert.stage = "rowsum_final"} : (memref<64xf32>, memref<2xf32>, index) -> ()
    func.call @normalize(%dropped, %rowmax, %rowsum, %out, %count) {kcert.stage = "normalize"} : (memref<256xf32>, memref<2xf32>, memref<2xf32>, memref<256xf32>, index) -> ()
    return
  }

  func.func @side(%u: memref<16xf32>, %v: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c16 = arith.constant 16 : index
    scf.for %i = %c0 to %c16 step %c1 {
      %val = memref.load %u[%i] : memref<16xf32>
      memref.store %val, %v[%i] : memref<16xf32>
    }
    return
  }

  func.func @scale(%x: memref<256xf32>, %dropped: memref<256xf32>, %count: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %one = arith.constant 1.0 : f32
    scf.for %i = %c0 to %count step %c1 {
      %val = memref.load %x[%i] : memref<256xf32>
      %s = arith.mulf %val, %one : f32
      memref.store %s, %dropped[%i] : memref<256xf32>
    }
    return
  }

  func.func @rowmax_partial(%dropped: memref<256xf32>, %rowmax_p: memref<64xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c32 = arith.constant 32 : index
    %c4 = arith.constant 4 : index
    %ninf = arith.constant 0xFF800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c128 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c4 step %one iter_args(%acc = %ninf) -> (f32) {
          %kq = arith.muli %k, %c32 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %dropped[%element] : memref<256xf32>
          %keep = arith.cmpf ole, %w1, %acc : f32
          %next = arith.select %keep, %acc, %w1 : f32
          scf.yield %next : f32
        }
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowmax_p[%out_index] : memref<64xf32>
      }
    }
    return
  }

  func.func @rowmax_final(%rowmax_p: memref<64xf32>, %rowmax: memref<2xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %ninf = arith.constant 0xFF800000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c32 : index
      %out_base = arith.muli %o, %one : index
      scf.for %j = %zero to %one step %one {
        %jq = arith.muli %j, %c32 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %ninf) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %rowmax_p[%element] : memref<64xf32>
          %keep = arith.cmpf ole, %x1, %acc : f32
          %next = arith.select %keep, %acc, %x1 : f32
          scf.yield %next : f32
        }
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowmax[%out_index] : memref<2xf32>
      }
    }
    return
  }

  func.func @rowsum_partial(%dropped: memref<256xf32>, %rowmax: memref<2xf32>, %rowsum_p: memref<64xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    %c32 = arith.constant 32 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c128 : index
      %out_base = arith.muli %o, %c32 : index
      scf.for %j = %zero to %c32 step %one {
        %jq = arith.muli %j, %one : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c4 step %one iter_args(%acc = %f0) -> (f32) {
          %kq = arith.muli %k, %c32 : index
          %element = arith.addi %first, %kq : index
          %w1 = memref.load %dropped[%element] : memref<256xf32>
          %grp2 = arith.divui %element, %c128 : index
          %w3 = memref.load %rowmax[%grp2] : memref<2xf32>
          %v4 = arith.subf %w1, %w3 : f32
          %exp5 = math.exp %v4 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
          %next = arith.addf %acc, %exp5 : f32
          scf.yield %next : f32
        }
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowsum_p[%out_index] : memref<64xf32>
      }
    }
    return
  }

  func.func @rowsum_final(%rowsum_p: memref<64xf32>, %rowsum: memref<2xf32>, %outer: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c32 = arith.constant 32 : index
    %f0 = arith.constant 0x00000000 : f32
    scf.for %o = %zero to %outer step %one {
      %base = arith.muli %o, %c32 : index
      %out_base = arith.muli %o, %one : index
      scf.for %j = %zero to %one step %one {
        %jq = arith.muli %j, %c32 : index
        %first = arith.addi %base, %jq : index
        %total = scf.for %k = %zero to %c32 step %one iter_args(%acc = %f0) -> (f32) {
          %kq = arith.muli %k, %one : index
          %element = arith.addi %first, %kq : index
          %x1 = memref.load %rowsum_p[%element] : memref<64xf32>
          %next = arith.addf %acc, %x1 : f32
          scf.yield %next : f32
        }
        %out_index = arith.addi %out_base, %j : index
        memref.store %total, %rowsum[%out_index] : memref<2xf32>
      }
    }
    return
  }

  func.func @normalize(%dropped: memref<256xf32>, %rowmax: memref<2xf32>, %rowsum: memref<2xf32>, %out: memref<256xf32>, %count: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %c128 = arith.constant 128 : index
    scf.for %i = %zero to %count step %one {
      %w1 = memref.load %dropped[%i] : memref<256xf32>
      %grp2 = arith.divui %i, %c128 : index
      %w3 = memref.load %rowmax[%grp2] : memref<2xf32>
      %v4 = arith.subf %w1, %w3 : f32
      %exp5 = math.exp %v4 {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
      %w6 = memref.load %rowsum[%grp2] : memref<2xf32>
      %v7 = arith.divf %exp5, %w6 : f32
      memref.store %v7, %out[%i] : memref<256xf32>
    }
    return
  }
}
"""

STABLE_ROW_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "element": "f32", "extent": 16, "writable": False},
        {"argument": 1, "element": "f32", "extent": 16, "writable": True},
        {"argument": 2, "element": "f32", "extent": 256, "writable": False},
        {"argument": 3, "element": "f32", "extent": 256, "writable": True},
    ],
    "scalars": [
        {"argument": 4, "lower": 0, "upper": 2},
    ],
    "separations": [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
}


# ---------------------------------------------------------------------------
# Fixture 2: Hopper Direct-RNE GEMM (256x256x256)
# ---------------------------------------------------------------------------
DIRECT_RNE_GEMM_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<65536xf32>, %b: memref<65536xf32>, %c: memref<65536xf32>,
                      %active_m: index, %active_n: index, %active_k: index) {
    func.call @gemm(%a, %b, %c, %active_m, %active_n, %active_k) {kcert.stage = "gemm"} :
      (memref<65536xf32>, memref<65536xf32>, memref<65536xf32>, index, index, index) -> ()
    return
  }

  func.func @gemm(%a: memref<65536xf32>, %b: memref<65536xf32>, %c: memref<65536xf32>,
                  %active_m: index, %active_n: index, %active_k: index) {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %k = arith.constant 256 : index
    %n = arith.constant 256 : index
    %pb = arith.constant 256 : index
    %initial = arith.constant 0.0 : f32
    scf.for %row = %zero to %active_m step %one {
      %a_base = arith.muli %row, %k : index
      %c_base = arith.muli %row, %n : index
      scf.for %column = %zero to %n step %one {
        %dot = scf.for %inner = %zero to %active_k step %one iter_args(%carry = %initial) -> (f32) {
          %a_index = arith.addi %a_base, %inner : index
          %b_base = arith.muli %column, %pb : index
          %b_index = arith.addi %b_base, %inner : index
          %av = memref.load %a[%a_index] : memref<65536xf32>
          %bv = memref.load %b[%b_index] : memref<65536xf32>
          %next = math.fma %av, %bv, %carry : f32
          scf.yield %next : f32
        }
        %c_index = arith.addi %c_base, %column : index
        memref.store %dot, %c[%c_index] : memref<65536xf32>
      }
    }
    return
  }
}
"""

DIRECT_RNE_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "element": "f32", "extent": 65536, "writable": False},
        {"argument": 1, "element": "f32", "extent": 65536, "writable": False},
        {"argument": 2, "element": "f32", "extent": 65536, "writable": True},
    ],
    "scalars": [
        {"argument": 3, "lower": 0, "upper": 256},
        {"argument": 4, "lower": 0, "upper": 256},
        {"argument": 5, "lower": 0, "upper": 256},
    ],
    "separations": [[0, 1], [0, 2], [1, 2]],
    "values": [
        {"argument": 0, "format": "f32", "kind": "finite-magnitude", "magnitude_below_power": 54},
        {"argument": 0, "format": "f32", "kind": "no-subnormal"},
        {"argument": 1, "format": "f32", "kind": "finite-magnitude", "magnitude_below_power": 54},
        {"argument": 1, "format": "f32", "kind": "no-subnormal"},
    ],
}


# ---------------------------------------------------------------------------
# Fixture 3: Column BatchNorm 5-stage tail (rows=64, cols=256 from PROBLEMS[41])
# ---------------------------------------------------------------------------
def _build_column_batchnorm_program() -> tuple[str, dict]:
    chain = chain_of(PROBLEMS[41], PROBLEMS[41].tile, dims=(64, 256, 16))
    # Tail stages 1..5: mean_partial, mean_final, var_partial, var_final, normalize
    tail = chain.stages[1:]
    # Public buffers: gemm(16384), bias(256), gamma(256), beta(256), running_mean(256),
    #   running_var(256), mean(256), denom(256), new_running_mean(256), new_running_var(256), out(16384)
    # Internal scratch buffers: mean_p(512), var_p(512)
    pub_names = [
        ("gemm", 16384, False),
        ("bias", 256, False),
        ("gamma", 256, False),
        ("beta", 256, False),
        ("running_mean", 256, False),
        ("running_var", 256, False),
        ("mean", 256, True),
        ("denom", 256, True),
        ("new_running_mean", 256, True),
        ("new_running_var", 256, True),
        ("out", 16384, True),
    ]
    pub_scalars = [
        ("mean_partial_outer", 2),
        ("mean_final_outer", 1),
        ("var_partial_outer", 2),
        ("var_final_outer", 1),
        ("count", 16384),
    ]
    ext_by_name = {n: ext for n, ext, _ in pub_names}
    ext_by_name["mean_p"] = 512
    ext_by_name["var_p"] = 512

    param_decls = [f"%{n}: memref<{ext}xf32>" for n, ext, _ in pub_names] + [
        f"%{sn}: index" for sn, _ in pub_scalars
    ]
    # Map old chain argument index -> SSA name and type
    chain_idx_to_name = {i: n for i, n in enumerate(chain.names)}
    # Scalars start at len(chain.names) = 15: 15=gemm_rows,16=gemm_cols,17=gemm_k,18..22=tail scalars
    tail_scalar_map = {18 + i: sn for i, (sn, _) in enumerate(pub_scalars)}

    call_lines = []
    func_blocks = []
    for st in tail:
        binds = chain.bindings(st)
        arg_ssas = []
        arg_tys = []
        for b in binds:
            ai = b["argument"]
            if ai in chain_idx_to_name:
                nm = chain_idx_to_name[ai]
                arg_ssas.append(f"%{nm}")
                arg_tys.append(f"memref<{ext_by_name[nm]}xf32>")
            else:
                sn = tail_scalar_map[ai]
                arg_ssas.append(f"%{sn}")
                arg_tys.append("index")
        call_lines.append(
            f'    func.call @{st.name}({", ".join(arg_ssas)}) {{kcert.stage = "{st.name}"}} : ({", ".join(arg_tys)}) -> ()'
        )
        func_blocks.append(_strip_gpu_wrapper_to_func(st.source, st.name))

    mlir = (
        'module attributes {kcert.schema = "kcert.program/v1"} {\n'
        f"  func.func @pipeline({', '.join(param_decls)}) {{\n"
        "    %mean_p = memref.alloc() : memref<512xf32>\n"
        "    %var_p = memref.alloc() : memref<512xf32>\n"
        + "\n".join(call_lines)
        + "\n    return\n  }\n\n"
        + "\n\n".join(func_blocks)
        + "\n}\n"
    )
    n_bufs = len(pub_names)
    seps = [[i, j] for i in range(n_bufs) for j in range(i + 1, n_bufs)]
    contract = {
        "schema": "kcert.program-contract/v1",
        "buffers": [
            {"argument": i, "element": "f32", "extent": ext, "writable": wr}
            for i, (_n, ext, wr) in enumerate(pub_names)
        ],
        "scalars": [
            {"argument": n_bufs + i, "lower": 0, "upper": ub}
            for i, (_sn, ub) in enumerate(pub_scalars)
        ],
        "separations": seps,
    }
    return mlir, contract


# ---------------------------------------------------------------------------
# Expand Fixtures (compact CPU-executable shapes)
# ---------------------------------------------------------------------------
SPLIT_K_GEMM_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<32xf32>, %b: memref<32xf32>, %c: memref<16xf32>) {
    func.call @gemm(%a, %b, %c) {kcert.stage = "gemm"} : (memref<32xf32>, memref<32xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @gemm(%a: memref<32xf32>, %b: memref<32xf32>, %c: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %i = %c0 to %c4 step %c1 {
      %ab = arith.muli %i, %c8 : index
      %cb = arith.muli %i, %c4 : index
      scf.for %j = %c0 to %c4 step %c1 {
        %acc = scf.for %k = %c0 to %c8 step %c1 iter_args(%s = %f0) -> (f32) {
          %ai = arith.addi %ab, %k : index
          %kb = arith.muli %k, %c4 : index
          %bi = arith.addi %kb, %j : index
          %av = memref.load %a[%ai] : memref<32xf32>
          %bv = memref.load %b[%bi] : memref<32xf32>
          %nx = math.fma %av, %bv, %s : f32
          scf.yield %nx : f32
        }
        %ci = arith.addi %cb, %j : index
        memref.store %acc, %c[%ci] : memref<16xf32>
      }
    }
    return
  }
}
"""

SPLIT_K_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "element": "f32", "extent": 32, "writable": False},
        {"argument": 1, "element": "f32", "extent": 32, "writable": False},
        {"argument": 2, "element": "f32", "extent": 16, "writable": True},
    ],
    "scalars": [],
    "separations": [[0, 1], [0, 2], [1, 2]],
}


# Conv2D NCHW (B=1, IC=2, OC=2, H=4, W=4, KH=3, KW=3 -> OH=2, OW=2) + post-conv activation
NHWC_CONV_ACT_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<32xf32>, %w: memref<36xf32>, %out: memref<8xf32>) {
    %y = memref.alloc() : memref<8xf32>
    func.call @conv(%x, %w, %y) {kcert.stage = "conv"} : (memref<32xf32>, memref<36xf32>, memref<8xf32>) -> ()
    func.call @act(%y, %out) {kcert.stage = "act"} : (memref<8xf32>, memref<8xf32>) -> ()
    return
  }
  func.func @conv(%x: memref<32xf32>, %w: memref<36xf32>, %y: memref<8xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %idx = %c0 to %c8 step %c1 {
      %ow = arith.remui %idx, %c2 : index
      %r1 = arith.divui %idx, %c2 : index
      %oh = arith.remui %r1, %c2 : index
      %oc = arith.divui %r1, %c2 : index
      %sum = scf.for %ic = %c0 to %c2 step %c1 iter_args(%a0 = %f0) -> (f32) {
        %s1 = scf.for %kh = %c0 to %c3 step %c1 iter_args(%a1 = %a0) -> (f32) {
          %ih = arith.addi %oh, %kh : index
          %s2 = scf.for %kw = %c0 to %c3 step %c1 iter_args(%a2 = %a1) -> (f32) {
            %iw = arith.addi %ow, %kw : index
            %x1 = arith.muli %ic, %c4 : index
            %x2 = arith.addi %x1, %ih : index
            %x3 = arith.muli %x2, %c4 : index
            %xi = arith.addi %x3, %iw : index
            %w1 = arith.muli %oc, %c2 : index
            %w2 = arith.addi %w1, %ic : index
            %w3 = arith.muli %w2, %c3 : index
            %w4 = arith.addi %w3, %kh : index
            %w5 = arith.muli %w4, %c3 : index
            %wi = arith.addi %w5, %kw : index
            %xv = memref.load %x[%xi] : memref<32xf32>
            %wv = memref.load %w[%wi] : memref<36xf32>
            %nx = math.fma %xv, %wv, %a2 : f32
            scf.yield %nx : f32
          }
          scf.yield %s2 : f32
        }
        scf.yield %s1 : f32
      }
      memref.store %sum, %y[%idx] : memref<8xf32>
    }
    return
  }
  func.func @act(%y: memref<8xf32>, %out: memref<8xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c8 = arith.constant 8 : index
    %two = arith.constant 2.0 : f32
    scf.for %i = %c0 to %c8 step %c1 {
      %v = memref.load %y[%i] : memref<8xf32>
      %r = arith.mulf %v, %two : f32
      memref.store %r, %out[%i] : memref<8xf32>
    }
    return
  }
}
"""

NHWC_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "element": "f32", "extent": 32, "writable": False},
        {"argument": 1, "element": "f32", "extent": 36, "writable": False},
        {"argument": 2, "element": "f32", "extent": 8, "writable": True},
    ],
    "scalars": [],
    "separations": [[0, 1], [0, 2], [1, 2]],
}


# BatchNorm stats (C=2, D=8 -> x[16], mean[2], invstd[2])
BN_STATS_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %mean: memref<2xf32>, %invstd: memref<2xf32>) {
    func.call @stats(%x, %mean, %invstd) {kcert.stage = "stats"} : (memref<16xf32>, memref<2xf32>, memref<2xf32>) -> ()
    return
  }
  func.func @stats(%x: memref<16xf32>, %mean: memref<2xf32>, %invstd: memref<2xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c8 = arith.constant 8 : index
    %f0 = arith.constant 0.0 : f32
    %f1 = arith.constant 1.0 : f32
    %fd = arith.constant 8.0 : f32
    %eps = arith.constant 1.0e-5 : f32
    scf.for %ch = %c0 to %c2 step %c1 {
      %base = arith.muli %ch, %c8 : index
      %sum = scf.for %i = %c0 to %c8 step %c1 iter_args(%a = %f0) -> (f32) {
        %xi = arith.addi %base, %i : index
        %v = memref.load %x[%xi] : memref<16xf32>
        %n = arith.addf %a, %v : f32
        scf.yield %n : f32
      }
      %mn = arith.divf %sum, %fd : f32
      memref.store %mn, %mean[%ch] : memref<2xf32>
      %vsum = scf.for %i = %c0 to %c8 step %c1 iter_args(%a = %f0) -> (f32) {
        %xi = arith.addi %base, %i : index
        %v = memref.load %x[%xi] : memref<16xf32>
        %df = arith.subf %v, %mn : f32
        %n = math.fma %df, %df, %a : f32
        scf.yield %n : f32
      }
      %vr = arith.divf %vsum, %fd : f32
      %ve = arith.addf %vr, %eps : f32
      %sq = math.sqrt %ve : f32
      %is = arith.divf %f1, %sq : f32
      memref.store %is, %invstd[%ch] : memref<2xf32>
    }
    return
  }
}
"""

BN_STATS_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "element": "f32", "extent": 16, "writable": False},
        {"argument": 1, "element": "f32", "extent": 2, "writable": True},
        {"argument": 2, "element": "f32", "extent": 2, "writable": True},
    ],
    "scalars": [],
    "separations": [[0, 1], [0, 2], [1, 2]],
}


# Strided Conv2D for space_to_depth (B=1, IC=1, OC=2, H=4, W=4, KH=2, KW=2, S=2 -> OH=2, OW=2)
S2D_CONV_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %w: memref<8xf32>, %y: memref<8xf32>) {
    func.call @conv(%x, %w, %y) {kcert.stage = "conv"} : (memref<16xf32>, memref<8xf32>, memref<8xf32>) -> ()
    return
  }
  func.func @conv(%x: memref<16xf32>, %w: memref<8xf32>, %y: memref<8xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c4 = arith.constant 4 : index
    %c8 = arith.constant 8 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %idx = %c0 to %c8 step %c1 {
      %ow = arith.remui %idx, %c2 : index
      %r1 = arith.divui %idx, %c2 : index
      %oh = arith.remui %r1, %c2 : index
      %oc = arith.divui %r1, %c2 : index
      %h0 = arith.muli %oh, %c2 : index
      %w0 = arith.muli %ow, %c2 : index
      %sum = scf.for %kh = %c0 to %c2 step %c1 iter_args(%a1 = %f0) -> (f32) {
        %ih = arith.addi %h0, %kh : index
        %s2 = scf.for %kw = %c0 to %c2 step %c1 iter_args(%a2 = %a1) -> (f32) {
          %iw = arith.addi %w0, %kw : index
          %xi = arith.addi %iw, %ih : index
          %xh = arith.muli %ih, %c4 : index
          %xidx = arith.addi %xh, %iw : index
          %w1 = arith.muli %oc, %c4 : index
          %w2 = arith.muli %kh, %c2 : index
          %w3 = arith.addi %w1, %w2 : index
          %widx = arith.addi %w3, %kw : index
          %xv = memref.load %x[%xidx] : memref<16xf32>
          %wv = memref.load %w[%widx] : memref<8xf32>
          %nx = math.fma %xv, %wv, %a2 : f32
          scf.yield %nx : f32
        }
        scf.yield %s2 : f32
      }
      memref.store %sum, %y[%idx] : memref<8xf32>
    }
    return
  }
}
"""

S2D_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "element": "f32", "extent": 16, "writable": False},
        {"argument": 1, "element": "f32", "extent": 8, "writable": False},
        {"argument": 2, "element": "f32", "extent": 8, "writable": True},
    ],
    "scalars": [],
    "separations": [[0, 1], [0, 2], [1, 2]],
}


# 3x3 Conv2D for winograd_f2x2 mode="gemm" (B=1, IC=1, OC=1, H=4, W=4 -> OH=2, OW=2)
WINOGRAD_CONV_MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%x: memref<16xf32>, %w: memref<9xf32>, %y: memref<4xf32>) {
    func.call @conv(%x, %w, %y) {kcert.stage = "conv"} : (memref<16xf32>, memref<9xf32>, memref<4xf32>) -> ()
    return
  }
  func.func @conv(%x: memref<16xf32>, %w: memref<9xf32>, %y: memref<4xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c2 = arith.constant 2 : index
    %c3 = arith.constant 3 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %idx = %c0 to %c4 step %c1 {
      %ow = arith.remui %idx, %c2 : index
      %oh = arith.divui %idx, %c2 : index
      %sum = scf.for %kh = %c0 to %c3 step %c1 iter_args(%a1 = %f0) -> (f32) {
        %ih = arith.addi %oh, %kh : index
        %s2 = scf.for %kw = %c0 to %c3 step %c1 iter_args(%a2 = %a1) -> (f32) {
          %iw = arith.addi %ow, %kw : index
          %xh = arith.muli %ih, %c4 : index
          %xi = arith.addi %xh, %iw : index
          %wh = arith.muli %kh, %c3 : index
          %wi = arith.addi %wh, %kw : index
          %xv = memref.load %x[%xi] : memref<16xf32>
          %wv = memref.load %w[%wi] : memref<9xf32>
          %nx = math.fma %xv, %wv, %a2 : f32
          scf.yield %nx : f32
        }
        scf.yield %s2 : f32
      }
      memref.store %sum, %y[%idx] : memref<4xf32>
    }
    return
  }
}
"""

WINOGRAD_CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "element": "f32", "extent": 16, "writable": False},
        {"argument": 1, "element": "f32", "extent": 9, "writable": False},
        {"argument": 2, "element": "f32", "extent": 4, "writable": True},
    ],
    "scalars": [],
    "separations": [[0, 1], [0, 2], [1, 2]],
}


@unittest.skipUnless(NATIVE_CORE.is_file(), "requires built native source_core")
class Phase3SubgraphsAndExpandTests(unittest.TestCase):
    def test_stable_row_scalar_and_vector_hybrid_mlir_dag_safety_and_build(self):
        s = Session(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, executable=NATIVE_CORE)
        reg = s.registry()
        self.assertIn("expand", reg["graph_rewrites"])
        self.assertIn("split_k", reg["expand_families"])
        self.assertIn("cta.stable_row", reg["subgraph_lowerings"])

        # Discovery reports cta.stable_row match
        matches = discover_subgraphs(s)
        self.assertTrue(any(m.family == "cta.stable_row" and len(m.stages) == 5 for m in matches))

        tail = ["rowmax_partial", "rowmax_final", "rowsum_partial", "rowsum_final", "normalize"]
        s_scalar = s.lower(tail, "cta.stable_row", names=["softmax_row"], vector_width=1)
        s_vec = s.lower(tail, "cta.stable_row", names=["softmax_row"], vector_width=4)

        # Immutable parent unchanged, distinct stage identities between vw=1 and vw=4
        self.assertEqual(len(s.stages()), 7)
        self.assertEqual([st.id for st in s_vec.stages()], ["side", "scale", "softmax_row"])
        self.assertEqual(s_vec.stages()[2].state, "lowered")
        self.assertNotEqual(s_scalar.candidate_identity, s_vec.candidate_identity)

        # Emitted GPU MLIR: vw=4 uses vector.load / vector.store, vw=1 does not
        vec_stage_mlir = s_vec.mlir("softmax_row")
        scalar_stage_mlir = s_scalar.mlir("softmax_row")
        self.assertIn("vector.load", vec_stage_mlir)
        self.assertIn("vector.store", vec_stage_mlir)
        self.assertNotIn("vector.load", scalar_stage_mlir)

        # Hybrid program MLIR shows both serial func.call and lowered gpu.launch_func + gpu.module
        hybrid_mlir = s_vec.mlir()
        self.assertIn("gpu.container_module", hybrid_mlir)
        self.assertIn("func.call @scale(", hybrid_mlir)
        self.assertIn("gpu.launch_func @device::@stable_row_reduce", hybrid_mlir)
        self.assertIn("gpu.module @device {", hybrid_mlir)
        self.assertNotIn("%rowmax_p = memref.alloc", hybrid_mlir)

        # Execute: original=False refuses native_launch cleanly; original=True runs serial reference
        u_vals = [float(i) for i in range(16)]
        x_vals = [((i % 13) - 6) * 0.125 for i in range(256)]
        caller = _make_caller(
            [
                (_f32_bytes(u_vals), 16),
                (_f32_bytes([0.0] * 16), 16),
                (_f32_bytes(x_vals), 256),
                (_f32_bytes([0.0] * 256), 256),
            ],
            scalars=[2],
        )
        with self.assertRaises(Rejected) as ctx:
            s_vec.execute(caller, original=False)
        self.assertEqual(ctx.exception.code, "native_execution_requires_gpu")

        orig_obs = s_vec.execute(caller, original=True)
        out_f32 = _bytes_to_f32(orig_obs["allocations"][3]["bytes"])
        for row in range(2):
            row_x = x_vals[row * 128 : (row + 1) * 128]
            rmax = max(row_x)
            exps = [math.exp(v - rmax) for v in row_x]
            rsum = sum(exps)
            for col in range(128):
                self.assertAlmostEqual(out_f32[row * 128 + col], exps[col] / rsum, places=5)

        # Deployment caller verification succeeds
        self.assertTrue(s_vec.validate_caller(caller))

        # Replay reproduces exact candidate_identity
        replayed = Session.replay(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, s_vec.recipe(), executable=NATIVE_CORE)
        self.assertEqual(replayed.candidate_identity, s_vec.candidate_identity)
        self.assertEqual(replayed.mlir(), s_vec.mlir())

        # Incremental build writes manifest.json with argument_abi & bindings
        with tempfile.TemporaryDirectory() as tmp:
            receipt = s_vec.build(Path(tmp) / "out", allow_serial=True)
            manifest = json.loads(receipt.manifest_path.read_text(encoding="utf-8"))
            nl_rec = next(st for st in manifest["stages"] if st["id"] == "softmax_row")
            self.assertEqual(nl_rec["kind"], "native_launch")
            self.assertEqual(nl_rec["argument_abi"], ["pointer", "pointer", "index64"])
            self.assertEqual(len(nl_rec["bindings"]), 3)

        # Hybrid DAG barrier safety:
        # 1) prune_dead refuses to drop `scale` because retained native_launch reads `dropped`
        with self.assertRaises(Rejected) as pctx:
            s_vec.prune_dead(["scale"])
        self.assertEqual(pctx.exception.code, "live_intermediate")

        # 2) reorder refuses moving `scale` past `softmax_row` (RAW on `dropped`)
        with self.assertRaises(Rejected) as rctx:
            s_vec.reorder("scale", "softmax_row")
        self.assertEqual(rctx.exception.code, "aliasing_conflict")

        # 3) independent `side` stage CAN reorder past `scale` and past `softmax_row`
        s_moved = s_vec.reorder("side", "scale").reorder("side", "softmax_row")
        self.assertEqual([st.id for st in s_moved.stages()], ["scale", "softmax_row", "side"])

    def test_contraction_strided_leaf_direct_rne_and_manifest_tensor_maps(self):
        s = Session(
            DIRECT_RNE_GEMM_MLIR,
            DIRECT_RNE_CONTRACT,
            allowed_policies=("exact", "tf32-rne/v1"),
            executable=NATIVE_CORE,
        )
        s_tiled = s.lower(
            "gemm",
            "contraction.ordered_fp32_tiles",
            integers=[128, 128, 16, 32, 64, 4, 2],
        )
        s_low = s_tiled.lower("gemm", "contraction.strided_leaf", variant="direct_rne", grid=16)
        self.assertEqual(s_low.stages()[0].state, "lowered")
        self.assertEqual(s_low.stages()[0].policy, "tf32-rne/v1")
        self.assertIn("h100_mma_tf32_numerical_conformance", s_low.summary()["device_premises"])
        self.assertIn("gpu.launch_func @device::@", s_low.mlir())

        with tempfile.TemporaryDirectory() as tmp:
            receipt = s_low.build(Path(tmp) / "out")
            manifest = json.loads(receipt.manifest_path.read_text(encoding="utf-8"))
            rec = manifest["stages"][0]
            self.assertEqual(rec["kind"], "native_launch")
            self.assertIn("tensormap", rec["argument_abi"])
            self.assertIn("tensor_maps", rec)
            self.assertTrue(len(rec["tensor_maps"]["maps"]) >= 2)

        replayed = Session.replay(DIRECT_RNE_GEMM_MLIR, DIRECT_RNE_CONTRACT, s_low.recipe(), executable=NATIVE_CORE)
        self.assertEqual(replayed.candidate_identity, s_low.candidate_identity)

    def test_direct_rne_tn_split_k_private_workspace(self):
        source = DIRECT_RNE_GEMM_MLIR.replace(
            "    func.call @gemm", "    %partials = memref.alloc() : memref<131072xf32>\n    func.call @gemm",
        )
        session = Session(source, DIRECT_RNE_CONTRACT, target="h100@v0",
                          allowed_policies=("exact", "tf32-rne/v1"), executable=NATIVE_CORE)
        tiled = session.lower("gemm", "contraction.ordered_fp32_tiles", integers=[128, 128, 16, 32, 64, 4, 2])
        kwargs = {"variant": "direct_rne", "workspace": "partials", "grid": 16}
        split = tiled.lower("gemm", "contraction.strided_leaf", split_k=2, **kwargs)
        self.assertEqual([s.id for s in split.stages()], ["tn_split_partials", "gemm"])
        partials = split.emit_one("tn_split_partials", argument_metadata="none")
        self.assertTrue(b"gpu.block_id z" in partials or b"#gpu<dim z>" in partials)
        self.assertIn(b"known_grid_size = array<i32: 16, 1, 2>", partials)
        self.assertIn(b"memref<131072xf32>", partials)
        self.assertIn(b"arith.addf", split.emit_one("gemm", argument_metadata="none"))
        self.assertEqual(split._program["stages"][0]["launch"]["grid"], [16, 1, 2])
        self.assertEqual(Session.replay(source, DIRECT_RNE_CONTRACT, split.recipe(), executable=NATIVE_CORE).candidate_identity,
                         split.candidate_identity)
        for count in (1, 3, 4):
            with self.subTest(count=count), self.assertRaises(Rejected):
                tiled.lower("gemm", "contraction.strided_leaf", split_k=count, **kwargs)
        with self.assertRaises(Rejected):
            tiled.lower("gemm", "contraction.strided_leaf", variant="direct_rne", split_k=2, workspace="c")

    def test_direct_rne_fuses_bias_relu_and_residual(self):
        # An output-index load and a column load must bind different coordinates.
        source = DIRECT_RNE_GEMM_MLIR.replace(
            "%active_m: index", "%bias: memref<256xf32>, %res: memref<65536xf32>, %active_m: index",
        ).replace("%c, %active_m,", "%c, %bias, %res, %active_m,").replace(
            "memref<65536xf32>, index, index, index) ->",
            "memref<65536xf32>, memref<256xf32>, memref<65536xf32>, index, index, index) ->",
        ).replace("    scf.for %row", "    %fzero = arith.constant 0x00000000 : f32\n    scf.for %row").replace(
            "        %c_index =", """        %bval = memref.load %bias[%column] : memref<256xf32>
        %biased = arith.addf %dot, %bval : f32
        %ri = arith.addi %c_base, %column : index
        %rval = memref.load %res[%ri] : memref<65536xf32>
        %sum = arith.addf %biased, %rval : f32
        %mask = arith.cmpf ole, %sum, %fzero : f32
        %out = arith.select %mask, %fzero, %sum : f32
        %c_index =""",
        ).replace("memref.store %dot", "memref.store %out")
        contract = copy.deepcopy(DIRECT_RNE_CONTRACT)
        contract["buffers"] += [{"argument": i, "element": "f32", "extent": count, "writable": False}
                                for i, count in ((3, 256), (4, 65536))]
        contract["separations"] += [[2, 3], [2, 4]]
        for scalar in contract["scalars"]:
            scalar["argument"] += 2
        tiled = Session(source, contract, target="h100@v0", allowed_policies=("exact", "tf32-rne/v1"),
                        executable=NATIVE_CORE).lower("gemm", "contraction.ordered_fp32_tiles_epilogue",
                                                      integers=[128, 128, 16, 32, 64, 4, 2])
        fused = tiled.lower("gemm", "contraction.strided_leaf", variant="direct_rne_epilogue", grid=16)
        self.assertEqual(len(fused.stages()), 1)
        emitted = fused.emit_one("gemm", argument_metadata="none")
        for op in (b"nvvm.wgmma.mma_async", b"memref.load", b"arith.addf", b"arith.cmpf", b"arith.select"):
            self.assertIn(op, emitted)
        self.assertTrue(b"arith.cmpf ole" in emitted or b"predicate = 5 : i64" in emitted)
        self.assertEqual(Session.replay(source, contract, fused.recipe(), executable=NATIVE_CORE).candidate_identity,
                         fused.candidate_identity)

        split_source = source.replace(
            "    func.call @gemm", "    %partials = memref.alloc() : memref<131072xf32>\n    func.call @gemm")
        original = Session(split_source, contract, target="h100@v0", allowed_policies=("exact", "tf32-rne/v1"),
                           executable=NATIVE_CORE)
        tile = original.lower("gemm", "contraction.ordered_fp32_tiles_epilogue", integers=[128, 128, 16, 32, 64, 4, 2])
        kwargs = {"variant": "direct_rne_epilogue", "grid": 16, "split_k": 2}
        split = tile.lower("gemm", "contraction.strided_leaf", workspace="partials", **kwargs)
        self.assertEqual([s.id for s in split.stages()], ["tn_split_partials", "gemm"])
        reduce = split.emit_one("gemm", argument_metadata="none")
        self.assertEqual(split.emission_assurance("gemm")["label"], "async-sync-proved")
        self.assertIn(b"vector.extract", reduce)
        self.assertEqual(reduce.count(b"arith.cmpf ole") + reduce.count(b"predicate = 5 : i64"), 4)
        self.assertEqual(reduce.count(b"arith.select"), 4)
        self.assertNotIn(b"arith.cmpf ole", split.emit_one("tn_split_partials", argument_metadata="none"))
        self.assertEqual(Session.replay(split_source, contract, split.recipe(),
                                        executable=NATIVE_CORE).candidate_identity, split.candidate_identity)
        with self.assertRaises(Rejected):
            tile.lower("gemm", "contraction.strided_leaf", workspace="c", **kwargs)

    def test_direct_rne_fuses_software_gelu_and_tanh(self):
        from bench.kernelbench.l3.lower import unary_body

        for name, marker in (("gelu", b"%__kcert_erfa_"), ("tanh", b"%__kcert_expa_")):
            with self.subTest(activation=name):
                body, constants = unary_body(name, ())
                literals = "".join(f"    {k} = arith.constant 0x{v:08X} : f32\n" for k, v in constants.items())
                source = DIRECT_RNE_GEMM_MLIR.replace("    scf.for %row", literals + "    scf.for %row")
                scalar = "\n".join("        " + line.replace("%x0", "%dot") for line in body)
                source = source.replace("        %c_index =", scalar + "\n        %c_index =").replace(
                    "memref.store %dot", "memref.store %r")
                session = Session(source, DIRECT_RNE_CONTRACT, target="h100@v0", executable=NATIVE_CORE,
                                  allowed_policies=("exact", "tf32-rne/v1"))
                tile = session.lower("gemm", "contraction.ordered_fp32_tiles_epilogue",
                                     integers=[128, 128, 16, 32, 64, 4, 2])
                fused = tile.lower("gemm", "contraction.strided_leaf", variant="direct_rne_epilogue", grid=16)
                tile_text = tile.emit_one("gemm", argument_metadata="none")
                self.assertIn(marker, tile_text)
                self.assertIn(b"%__kcert_software_true", tile_text)
                fused_text = fused.emit_one("gemm", argument_metadata="none")
                self.assertEqual(fused.emission_assurance("gemm")["label"], "async-sync-proved")
                for op in (b"nvvm.wgmma.mma_async", b"math.fma", b"arith.bitcast", b"arith.select"):
                    self.assertIn(op, fused_text)
                for hw_op in (b"math.erf", b"math.tanh", b"math.exp"):
                    self.assertNotIn(hw_op, fused_text)

    def test_small_direct_tn_tiles_and_batched_b(self):
        from bench.export.l1 import export_l1_kernel
        from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape

        for batch_rows in (0, 128):
            layout = LayoutShape(256, 256, 256, "bmm", b_transposed=True, batch_rows=batch_rows)
            contract = layout.contract()
            contract["values"] = DIRECT_RNE_CONTRACT["values"]
            exported = export_l1_kernel(layout.source(), contract, stage_id="gemm")
            session = Session(exported.mlir, exported.contract, target="h100@v0",
                              allowed_policies=("exact", "tf32-rne/v1"), executable=NATIVE_CORE)
            tiled = session.lower("gemm", "contraction.ordered_fp32_tiles", integers=[128, 128, 16, 32, 64, 4, 2])
            for bm, bn in ((64, 64), (64, 128), (128, 64)):
                with self.subTest(batch_rows=batch_rows, bm=bm, bn=bn):
                    lowered = tiled.lower("gemm", "contraction.strided_leaf", variant="direct_rne",
                                          tile_rows=bm, tile_columns=bn, grid=16)
                    stage, = lowered.stages()
                    assur = lowered.emission_assurance(stage.id)
                    self.assertEqual(assur["label"], "async-sync-proved")
                    self.assertEqual(
                        assur["theorem"],
                        "Kcert.Core.WgmmaDirectRneCompositeEmission.small_tn_labelled_native_proved",
                    )
            with self.assertRaises(Rejected):
                tiled.lower("gemm", "contraction.strided_leaf", variant="direct_rne", tile_rows=32, tile_columns=64)
            with self.assertRaises(Rejected):
                tiled.lower("gemm", "contraction.strided_leaf", variant="direct_rne", tile_rows=64, tile_columns=64, grid=3)

    def test_small_direct_tn_refuses_cross_batch_clusters_and_unpremised_operands(self):
        from bench.export.l1 import export_l1_kernel
        from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape

        for name, columns, tn, batch_rows, bm, omit_domain in (
            ("tile straddles batches", 64, True, 64, 128, False),
            ("NN layout", 256, False, 128, 64, False),
            ("missing B normal-or-zero premise", 256, True, 128, 64, True),
        ):
            with self.subTest(case=name):
                layout = LayoutShape(256, columns, 256, "bmm", b_transposed=tn, batch_rows=batch_rows)
                contract = layout.contract()
                contract["values"] = [
                    clause for i in (0, 1) for clause in (
                        {"argument": i, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
                        {"argument": i, "kind": "no-subnormal", "format": "f32"},
                    ) if not (omit_domain and i == 1 and clause["kind"] == "no-subnormal")
                ]
                program = export_l1_kernel(layout.source(), contract, stage_id="gemm")
                original = program.open_session(target="h100@v0", executable=NATIVE_CORE,
                                                allowed_policies=("exact", "tf32-rne/v1"))
                tiled = original.lower("gemm", "contraction.ordered_fp32_tiles", integers=[64, 64, 16, 32, 32, 4, 2])
                with self.assertRaises(Rejected):
                    tiled.lower("gemm", "contraction.strided_leaf", variant="direct_rne",
                                tile_rows=bm, tile_columns=64, grid=16)

    def test_cta_norm_column_batchnorm_retired(self):
        mlir, contract = _build_column_batchnorm_program()
        tail = ["mean_partial", "mean_final", "var_partial", "var_final", "normalize"]
        # column_batchnorm used an unverified per-thread printer and has been retired.
        s = Session(mlir, contract, executable=NATIVE_CORE)
        with self.assertRaises(Rejected) as ctx:
            s.lower(tail, "cta.norm", kind="column_batchnorm", rows=64, columns=256)
        self.assertEqual(ctx.exception.code, "retired_variant")

    def test_attention_online_softmax_row_mode_and_phase4_gate(self):
        s = Session(
            STABLE_ROW_TAIL_MLIR,
            STABLE_ROW_CONTRACT,
            allowed_policies=("exact", "fp32-online-softmax/v1"),
            executable=NATIVE_CORE,
        )
        # The five-stage partial tail is not the three-pass form the source matcher knows (#1686).
        tail = ["rowmax_partial", "rowmax_final", "rowsum_partial", "rowsum_final", "normalize"]
        with self.assertRaises(Rejected) as ctx:
            s.lower(tail, "attention.online_softmax", mode="row", kind="softmax", rows=2, width=128,
                    steps=1, lanes=32, rows2=1)
        self.assertEqual(ctx.exception.code, "template_refused")
        self.assertEqual(ctx.exception.diagnostic["reason"], "source-slice")

        # mode="attention" cleanly rejected in Phase 3
        with self.assertRaises(Rejected) as ctx:
            s.lower(tail, "attention.online_softmax", mode="attention")
        self.assertEqual(ctx.exception.code, "unsupported_variant")

    def test_expand_all_five_strategies_execute_replay_and_monotonic_alloc_ids(self):
        # 1. split_k (and monotonic alloc_id check across expand -> fuse -> prune_dead -> expand)
        s_sk = Session(
            SPLIT_K_GEMM_MLIR,
            SPLIT_K_CONTRACT,
            allowed_policies=("exact", "fp32-split-k/v1"),
            executable=NATIVE_CORE,
        )
        s_sk_exp = s_sk.expand("gemm", via="split_k", slices=2, m=4, n=4, k=8)
        self.assertEqual([st.id for st in s_sk_exp.stages()], ["gemm_partials", "gemm_reduce"])
        a_vals = [((i % 7) - 3) * 0.25 for i in range(32)]
        b_vals = [((i % 5) - 2) * 0.5 for i in range(32)]
        sk_caller = _make_caller([(_f32_bytes(a_vals), 32), (_f32_bytes(b_vals), 32), (_f32_bytes([0.0] * 16), 16)])
        orig_c = _bytes_to_f32(s_sk_exp.execute(sk_caller, original=True)["allocations"][2]["bytes"])
        exp_c = _bytes_to_f32(s_sk_exp.execute(sk_caller, original=False)["allocations"][2]["bytes"])
        for x, y in zip(orig_c, exp_c):
            self.assertAlmostEqual(x, y, places=5)
        rep_sk = Session.replay(SPLIT_K_GEMM_MLIR, SPLIT_K_CONTRACT, s_sk_exp.recipe(), executable=NATIVE_CORE)
        self.assertEqual(rep_sk.candidate_identity, s_sk_exp.candidate_identity)

        # 2. nhwc_layout + fuse(["y_nchw", "act"]) + monotonic alloc_ids
        s_nhwc = Session(
            NHWC_CONV_ACT_MLIR,
            NHWC_CONTRACT,
            allowed_policies=("exact", "fp32-reassociated-conv/v1"),
            executable=NATIVE_CORE,
        )
        s_nhwc_exp = s_nhwc.expand(
            "conv",
            via="nhwc_layout",
            names=["x_nhwc", "w_ohwi", "conv_nhwc", "y_nchw"],
            b=1,
            ic=2,
            oc=2,
            h=4,
            w=4,
            kh=3,
            kw=3,
        )
        # Fuse y_nchw -> act (drops intermediate `y`!)
        s_nhwc_fused = s_nhwc_exp.fuse(["y_nchw", "act"], via="same_index", name="y_act").prune_dead()
        # Verify strictly monotonic NoDup alloc_ids across all internal buffers
        int_aids = [b["alloc_id"] for b in s_nhwc_fused._program["buffers"] if b["kind"] == "internal"]
        self.assertEqual(len(int_aids), len(set(int_aids)))
        self.assertEqual(int_aids, sorted(int_aids))
        x_nh = [((i % 9) - 4) * 0.25 for i in range(32)]
        w_nh = [((i % 5) - 2) * 0.25 for i in range(36)]
        nh_caller = _make_caller([(_f32_bytes(x_nh), 32), (_f32_bytes(w_nh), 36), (_f32_bytes([0.0] * 8), 8)])
        orig_nh = _bytes_to_f32(s_nhwc_fused.execute(nh_caller, original=True)["allocations"][2]["bytes"])
        exp_nh = _bytes_to_f32(s_nhwc_fused.execute(nh_caller, original=False)["allocations"][2]["bytes"])
        for x, y in zip(orig_nh, exp_nh):
            self.assertAlmostEqual(x, y, places=5)
        rep_nh = Session.replay(NHWC_CONV_ACT_MLIR, NHWC_CONTRACT, s_nhwc_fused.recipe(), executable=NATIVE_CORE)
        self.assertEqual(rep_nh.candidate_identity, s_nhwc_fused.candidate_identity)

        # 3. bn_split_stats
        s_bn = Session(
            BN_STATS_MLIR,
            BN_STATS_CONTRACT,
            allowed_policies=("exact", "fp32-reassociated-stats/v1"),
            executable=NATIVE_CORE,
        )
        s_bn_exp = s_bn.expand("stats", via="bn_split_stats", split=2, c=2, d=8, chunking="contiguous", moments="two_pass")
        self.assertEqual(len(s_bn_exp.stages()), 4)
        x_bn = [0.5 * i - 3.0 for i in range(16)]
        bn_caller = _make_caller([(_f32_bytes(x_bn), 16), (_f32_bytes([0.0, 0.0]), 2), (_f32_bytes([0.0, 0.0]), 2)])
        orig_bn = s_bn_exp.execute(bn_caller, original=True)["allocations"]
        exp_bn = s_bn_exp.execute(bn_caller, original=False)["allocations"]
        for slot in (1, 2):
            for x, y in zip(_bytes_to_f32(orig_bn[slot]["bytes"]), _bytes_to_f32(exp_bn[slot]["bytes"])):
                self.assertAlmostEqual(x, y, places=5)
        rep_bn = Session.replay(BN_STATS_MLIR, BN_STATS_CONTRACT, s_bn_exp.recipe(), executable=NATIVE_CORE)
        self.assertEqual(rep_bn.candidate_identity, s_bn_exp.candidate_identity)

        # 4. space_to_depth
        s_s2d = Session(
            S2D_CONV_MLIR,
            S2D_CONTRACT,
            allowed_policies=("exact", "fp32-reassociated-conv/v1"),
            executable=NATIVE_CORE,
        )
        s_s2d_exp = s_s2d.expand("conv", via="space_to_depth", b=1, ic=1, oc=2, h=4, w=4, kh=2, kw=2, s=2)
        self.assertEqual(len(s_s2d_exp.stages()), 3)
        x_s2d = [float(i + 1) * 0.25 for i in range(16)]
        w_s2d = [float((i % 4) - 1) * 0.5 for i in range(8)]
        s2d_caller = _make_caller([(_f32_bytes(x_s2d), 16), (_f32_bytes(w_s2d), 8), (_f32_bytes([0.0] * 8), 8)])
        orig_s2d = _bytes_to_f32(s_s2d_exp.execute(s2d_caller, original=True)["allocations"][2]["bytes"])
        exp_s2d = _bytes_to_f32(s_s2d_exp.execute(s2d_caller, original=False)["allocations"][2]["bytes"])
        for x, y in zip(orig_s2d, exp_s2d):
            self.assertAlmostEqual(x, y, places=5)
        rep_s2d = Session.replay(S2D_CONV_MLIR, S2D_CONTRACT, s_s2d_exp.recipe(), executable=NATIVE_CORE)
        self.assertEqual(rep_s2d.candidate_identity, s_s2d_exp.candidate_identity)

        # 5. winograd_f2x2 (mode="gemm")
        s_wg = Session(
            WINOGRAD_CONV_MLIR,
            WINOGRAD_CONTRACT,
            allowed_policies=("exact", "fp32-winograd-f2x2/v1"),
            executable=NATIVE_CORE,
        )
        s_wg_exp = s_wg.expand("conv", via="winograd_f2x2", mode="gemm", b=1, ic=1, oc=1, h=4, w=4)
        self.assertEqual(len(s_wg_exp.stages()), 4)
        x_wg = [float((i % 7) - 3) * 0.5 for i in range(16)]
        w_wg = [float((i % 5) - 2) * 0.25 for i in range(9)]
        wg_caller = _make_caller([(_f32_bytes(x_wg), 16), (_f32_bytes(w_wg), 9), (_f32_bytes([0.0] * 4), 4)])
        orig_wg = _bytes_to_f32(s_wg_exp.execute(wg_caller, original=True)["allocations"][2]["bytes"])
        exp_wg = _bytes_to_f32(s_wg_exp.execute(wg_caller, original=False)["allocations"][2]["bytes"])
        for x, y in zip(orig_wg, exp_wg):
            self.assertAlmostEqual(x, y, places=4)
        rep_wg = Session.replay(WINOGRAD_CONV_MLIR, WINOGRAD_CONTRACT, s_wg_exp.recipe(), executable=NATIVE_CORE)
        self.assertEqual(rep_wg.candidate_identity, s_wg_exp.candidate_identity)

    def test_external_reduction_placement_session_helpers(self):
        from runtime.search.reduction_placement import (
            SessionPlacementCandidate,
            apply_session_placement,
            discover_session_placements,
        )

        s = Session(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, executable=NATIVE_CORE)
        candidates = discover_session_placements(s, families=("cta.stable_row",))
        self.assertEqual(len(candidates), 1)
        cand = candidates[0]
        self.assertIsInstance(cand, SessionPlacementCandidate)
        self.assertEqual(cand.family, "cta.stable_row")
        self.assertEqual(cand.variant, "tail")
        self.assertEqual(len(cand.stages), 5)
        self.assertEqual(cand.default_policy, "exact")

        s_lowered = apply_session_placement(s, cand, names=["softmax_placed"], vector_width=4)
        self.assertEqual(len(s.stages()), 7)
        self.assertEqual([st.id for st in s_lowered.stages()], ["side", "scale", "softmax_placed"])
        self.assertEqual(s_lowered.stages()[2].state, "lowered")
        self.assertIn("vector.load", s_lowered.mlir("softmax_placed"))

        recipe = s_lowered.recipe()
        self.assertEqual(recipe["steps"][-1]["op"], "lower")
        self.assertEqual(recipe["steps"][-1]["family"], "cta.stable_row")
        replayed = Session.replay(STABLE_ROW_TAIL_MLIR, STABLE_ROW_CONTRACT, recipe, executable=NATIVE_CORE)
        self.assertEqual(replayed.candidate_identity, s_lowered.candidate_identity)

    def test_split_k_rejects_dynamic_bounds_in_synthesizer_and_coq_checker(self):
        from kcert.synthesize.expand import synthesize_split_k

        dyn_mlir = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16xf32>, %b: memref<16xf32>, %c: memref<16xf32>,
                      %active_m: index, %active_k: index) {
    func.call @gemm(%a, %b, %c, %active_m, %active_k) {kcert.stage = "gemm"} :
      (memref<16xf32>, memref<16xf32>, memref<16xf32>, index, index) -> ()
    return
  }
  func.func @gemm(%a: memref<16xf32>, %b: memref<16xf32>, %c: memref<16xf32>,
                  %active_m: index, %active_k: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %i = %c0 to %active_m step %c1 {
      %ab = arith.muli %i, %c4 : index
      %cb = arith.muli %i, %c4 : index
      scf.for %j = %c0 to %c4 step %c1 {
        %acc = scf.for %k = %c0 to %active_k step %c1 iter_args(%s = %f0) -> (f32) {
          %ai = arith.addi %ab, %k : index
          %kb = arith.muli %k, %c4 : index
          %bi = arith.addi %kb, %j : index
          %av = memref.load %a[%ai] : memref<16xf32>
          %bv = memref.load %b[%bi] : memref<16xf32>
          %nx = math.fma %av, %bv, %s : f32
          scf.yield %nx : f32
        }
        %ci = arith.addi %cb, %j : index
        memref.store %acc, %c[%ci] : memref<16xf32>
      }
    }
    return
  }
}
"""
        dyn_contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input"},
                {"argument": 1, "role": "input"},
                {"argument": 2, "role": "output"},
            ],
            "scalars": [
                {"argument": 3, "lower": 0, "upper": 4},
                {"argument": 4, "lower": 0, "upper": 4},
            ],
            "separations": [[0, 1], [0, 2], [1, 2]],
        }
        s_dyn = Session(
            dyn_mlir,
            dyn_contract,
            allowed_policies=("exact", "fp32-split-k/v1"),
            executable=NATIVE_CORE,
        )

        # 1. Python synthesizer refuses dynamic-bound split_k (both inferred and explicit m/n/k)
        for kwargs in ({"slices": 2}, {"slices": 2, "m": 4, "n": 4, "k": 4}):
            with self.assertRaises(Rejected) as ctx:
                s_dyn.expand("gemm", via="split_k", **kwargs)
            self.assertEqual(ctx.exception.code, "template_refused")

        # 2. Direct Coq checker soundness test: craft valid static 4x4x4 split_k candidates from
        #    a static 4x4x4 GEMM and submit them directly to source_core against s_dyn (bypassing
        #    the Python synthesizer). The sealed Coq program_expand_split_k_check MUST reject them.
        static_444_mlir = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<16xf32>, %b: memref<16xf32>, %c: memref<16xf32>) {
    func.call @gemm(%a, %b, %c) {kcert.stage = "gemm"} : (memref<16xf32>, memref<16xf32>, memref<16xf32>) -> ()
    return
  }
  func.func @gemm(%a: memref<16xf32>, %b: memref<16xf32>, %c: memref<16xf32>) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    %c4 = arith.constant 4 : index
    %f0 = arith.constant 0.0 : f32
    scf.for %i = %c0 to %c4 step %c1 {
      %ab = arith.muli %i, %c4 : index
      %cb = arith.muli %i, %c4 : index
      scf.for %j = %c0 to %c4 step %c1 {
        %acc = scf.for %k = %c0 to %c4 step %c1 iter_args(%s = %f0) -> (f32) {
          %ai = arith.addi %ab, %k : index
          %kb = arith.muli %k, %c4 : index
          %bi = arith.addi %kb, %j : index
          %av = memref.load %a[%ai] : memref<16xf32>
          %bv = memref.load %b[%bi] : memref<16xf32>
          %nx = math.fma %av, %bv, %s : f32
          scf.yield %nx : f32
        }
        %ci = arith.addi %cb, %j : index
        memref.store %acc, %c[%ci] : memref<16xf32>
      }
    }
    return
  }
}
"""
        static_444_contract = {
            "schema": "kcert.program-contract/v1",
            "buffers": [
                {"argument": 0, "role": "input"},
                {"argument": 1, "role": "input"},
                {"argument": 2, "role": "output"},
            ],
            "scalars": [],
            "separations": [[0, 1], [0, 2], [1, 2]],
        }
        s_static = Session(
            static_444_mlir,
            static_444_contract,
            allowed_policies=("exact", "fp32-split-k/v1"),
            executable=NATIVE_CORE,
        )
        new_bufs, cands, checked_params, eff_pol = synthesize_split_k(
            s_static._program["stages"][0],
            s_static._program,
            slices=2,
            m=4,
            n=4,
            k=4,
            contract=s_static._contract,
        )
        with self.assertRaises(Rejected) as adv_ctx:
            s_dyn._expand_checked(
                stage="gemm",
                via="split_k",
                policy=eff_pol,
                checked_params=checked_params,
                new_buffers=new_bufs,
                candidates=cands,
            )
        self.assertEqual(adv_ctx.exception.code, "template_refused")
        self.assertEqual(adv_ctx.exception.diagnostic.get("reason"), "split_k_check_refused")

        # 3. Direct Coq checker soundness test for mismatched static loop bounds (no scalar params:
        #    memrefs are 4x4=16, but loops only iterate 0..2, 0..4, 0..2; adversarial m=4,n=4,k=4).
        partial_static_mlir = static_444_mlir.replace(
            "%c4 = arith.constant 4 : index",
            "%c2 = arith.constant 2 : index\n    %c4 = arith.constant 4 : index",
        ).replace(
            "scf.for %i = %c0 to %c4 step %c1",
            "scf.for %i = %c0 to %c2 step %c1",
        ).replace(
            "scf.for %k = %c0 to %c4 step %c1",
            "scf.for %k = %c0 to %c2 step %c1",
        )
        s_partial = Session(
            partial_static_mlir,
            static_444_contract,
            allowed_policies=("exact", "fp32-split-k/v1"),
            executable=NATIVE_CORE,
        )
        with self.assertRaises(Rejected) as mismatch_ctx:
            s_partial._expand_checked(
                stage="gemm",
                via="split_k",
                policy=eff_pol,
                checked_params=checked_params,
                new_buffers=new_bufs,
                candidates=cands,
            )
        self.assertEqual(mismatch_ctx.exception.code, "template_refused")
        self.assertEqual(mismatch_ctx.exception.diagnostic.get("reason"), "split_k_check_refused")


if __name__ == "__main__":
    unittest.main()
