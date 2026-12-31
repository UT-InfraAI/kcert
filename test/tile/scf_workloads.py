"""Canonical sequential ``scf.for`` multi-stage ``@pipeline`` MLIR + contract builders.

Generates real, executable, sequential ``kcert.program/v1`` MLIR modules and
``kcert.program-contract/v1`` contracts covering:
  - Single-stage contractions: GEMM (standard, transposed LHS/RHS, FMA, BF16,
    FP8 E4M3FN, FP32), batched BMM, and unseen contraction + bias/activation
    epilogue (ReLU, SiLU, tanh).
  - Single-stage row reductions: RMSNorm (with/without residual add), 2-pass
    Softmax (with optional pre-scaling).
  - Single-stage elementwise / multi-store DAGs: SiLU, split-half RoPE,
    3-output AdamW, and unseen generic elementwise DAGs (including a pure FP32
    ``"exact"``-eligible affine variant).
  - Single-stage 1D affine scan: Mamba selective scan (single-state and
    multi-state).
  - Multi-stage ``@pipeline`` programs with real intermediate ``memref.alloc()``
    buffers ready for ``tile.compile`` multi-stage scratchpad fusion:
    RMSNorm+Matmul (2-stage) & Add+RMSNorm+Matmul (3-stage), Matmul+Add+RMSNorm
    (3-stage), BMM+Softmax (2-stage), SwiGLU (3-stage & 4-stage with down-proj),
    LoRA (3-stage), and SDPA / GQA causal SDPA (3-stage).

Every generated stage body literally matches the loop nests, affine index
expressions, ``iter_args`` folds, float operations, and ``kcert.arithmetic``
profiles expected by ``src/analyses/tile/TileSourceBinders.v`` and admitted by
KCert's ``source_core`` across ``trn1@v0``, ``trn2@v0``, ``tpu_v5e@v0``, and
``tpu_v6e@v0``.
"""
from __future__ import annotations

import math
from typing import Any

SUPPORTED_DTYPES = ("f32", "bf16", "f16", "f8E4M3FN", "f8E5M2")
FP8_DTYPES = ("f8E4M3FN", "f8E5M2")
EXP_ATTR = '{kcert.arithmetic = "fp32-exp-approx/v1"}'
FP8_TRUNC_ATTR = '{kcert.arithmetic = "fp8-satfinite/v1"}'
NEG_INF_HEX = "0xFF800000"


def _check_pos_int(name: str, value: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value <= 0:
        raise ValueError(f"{name} must be a positive integer, got {value!r}")
    return value


def _check_dtype(name: str, dtype: str) -> str:
    if dtype not in SUPPORTED_DTYPES:
        raise ValueError(f"{name} must be one of {SUPPORTED_DTYPES!r}, got {dtype!r}")
    return dtype


def _fmt_f32(value: float) -> str:
    if math.isnan(value) or math.isinf(value):
        raise ValueError(f"Expected finite float constant, got {value!r}")
    return f"{float(value):.12e}"


def make_program_contract(
    roles: list[str],
    *,
    alignment: int = 16,
) -> dict[str, Any]:
    """Build a ``kcert.program-contract/v1`` dict with pairwise output separations.

    Supported roles: ``"input"``, ``"output"``, ``"state"`` (read+write).
    """
    valid_roles = {"input", "output", "state"}
    for idx, role in enumerate(roles):
        if role not in valid_roles:
            raise ValueError(f"roles[{idx}] must be in {sorted(valid_roles)}, got {role!r}")

    seps: list[list[int]] = []
    for i in range(len(roles)):
        for j in range(i + 1, len(roles)):
            if roles[i] in ("output", "state") or roles[j] in ("output", "state"):
                seps.append([i, j])
    return {
        "schema": "kcert.program-contract/v1",
        "buffers": [
            {"argument": i, "role": role, "alignment": alignment}
            for i, role in enumerate(roles)
        ],
        "scalars": [],
        "separations": seps,
    }


def _load_as_f32(
    val_name: str,
    buf_name: str,
    idx_name: str,
    extent: int,
    dtype: str,
    indent: str,
) -> list[str]:
    if dtype == "f32":
        return [f"{indent}{val_name} = memref.load {buf_name}[{idx_name}] : memref<{extent}xf32>"]
    raw = f"{val_name}_raw"
    return [
        f"{indent}{raw} = memref.load {buf_name}[{idx_name}] : memref<{extent}x{dtype}>",
        f"{indent}{val_name} = arith.extf {raw} : {dtype} to f32",
    ]


def _store_from_f32(
    val_name: str,
    buf_name: str,
    idx_name: str,
    extent: int,
    dtype: str,
    indent: str,
    tmp_name: str = "%out_cast",
) -> list[str]:
    if dtype == "f32":
        return [f"{indent}memref.store {val_name}, {buf_name}[{idx_name}] : memref<{extent}xf32>"]
    if dtype in FP8_DTYPES:
        return [
            f"{indent}{tmp_name} = arith.truncf {val_name} {FP8_TRUNC_ATTR} : f32 to {dtype}",
            f"{indent}memref.store {tmp_name}, {buf_name}[{idx_name}] : memref<{extent}x{dtype}>",
        ]
    return [
        f"{indent}{tmp_name} = arith.truncf {val_name} : f32 to {dtype}",
        f"{indent}memref.store {tmp_name}, {buf_name}[{idx_name}] : memref<{extent}x{dtype}>",
    ]


def _wrap_pipeline(
    pipeline_params: list[tuple[str, str]],
    allocs: list[tuple[str, str]],
    calls: list[tuple[str, str, list[tuple[str, str]]]],
    stage_funcs: list[str],
) -> str:
    """Assemble a ``module attributes {kcert.schema = "kcert.program/v1"}`` module."""
    p_sig = ", ".join(f"{name}: {ty}" for name, ty in pipeline_params)
    lines: list[str] = [
        'module attributes {kcert.schema = "kcert.program/v1"} {',
        f"  func.func @pipeline({p_sig}) {{",
    ]
    for aname, aty in allocs:
        lines.append(f"    {aname} = memref.alloc() : {aty}")
    for stage_id, callee, args in calls:
        a_names = ", ".join(name for name, _ in args)
        a_tys = ", ".join(ty for _, ty in args)
        lines.append(
            f'    func.call @{callee}({a_names}) {{kcert.stage = "{stage_id}"}} : ({a_tys}) -> ()'
        )
    lines.append("    return")
    lines.append("  }")
    for fn_src in stage_funcs:
        lines.append(fn_src)
    lines.append("}")
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Reusable Stage Function Builders (each literally matches TileSourceBinders.v)
# ---------------------------------------------------------------------------

def _gemm_stage_fn(
    fn_name: str,
    m: int,
    n: int,
    k: int,
    *,
    in_dtype: str = "bf16",
    out_dtype: str = "f32",
    lhs_transposed: bool = False,
    rhs_transposed: bool = False,
    use_fma: bool = False,
    extra_add_buf: bool = False,
    extra_add_dtype: str = "f32",
    has_bias: bool = False,
    activation: str | None = None,
) -> str:
    """Emit a 2-loop + K-fold contraction stage (``BoundContraction``)."""
    mk, kn, mn = m * k, k * n, m * n
    params = [
        f"%a: memref<{mk}x{in_dtype}>",
        f"%b: memref<{kn}x{in_dtype}>",
    ]
    if has_bias:
        params.append(f"%bias: memref<{n}xf32>")
    if extra_add_buf:
        params.append(f"%add_buf: memref<{mn}x{extra_add_dtype}>")
    params.append(f"%c: memref<{mn}x{out_dtype}>")

    lines = [
        f"  func.func @{fn_name}({', '.join(params)}) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        f"    %ck = arith.constant {k} : index",
        "    %zero = arith.constant 0.0 : f32",
    ]
    if activation in ("silu", "tanh"):
        lines.append("    %one = arith.constant 1.0 : f32")
    if activation == "tanh":
        lines.append("    %two = arith.constant 2.0 : f32")

    lines.append("    scf.for %i = %c0 to %cm step %c1 {")
    if not lhs_transposed:
        lines.append("      %row_a = arith.muli %i, %ck : index")
    lines.append("      %row_c = arith.muli %i, %cn : index")
    lines.append("      scf.for %j = %c0 to %cn step %c1 {")
    if rhs_transposed:
        lines.append("        %col_b = arith.muli %j, %ck : index")
    lines.append("        %dot = scf.for %p = %c0 to %ck step %c1 iter_args(%acc = %zero) -> (f32) {")
    if lhs_transposed:
        lines.append("          %pm = arith.muli %p, %cm : index")
        lines.append("          %ia = arith.addi %pm, %i : index")
    else:
        lines.append("          %ia = arith.addi %row_a, %p : index")
    if rhs_transposed:
        lines.append("          %ib = arith.addi %col_b, %p : index")
    else:
        lines.append("          %pn = arith.muli %p, %cn : index")
        lines.append("          %ib = arith.addi %pn, %j : index")
    lines.extend(_load_as_f32("%va", "%a", "%ia", mk, in_dtype, "          "))
    lines.extend(_load_as_f32("%vb", "%b", "%ib", kn, in_dtype, "          "))
    if use_fma:
        lines.append("          %next = math.fma %va, %vb, %acc : f32")
    else:
        lines.append("          %prod = arith.mulf %va, %vb : f32")
        lines.append("          %next = arith.addf %acc, %prod : f32")
    lines.append("          scf.yield %next : f32")
    lines.append("        }")

    lines.append("        %ic = arith.addi %row_c, %j : index")
    cur_val = "%dot"
    if has_bias:
        lines.append(f"        %vbias = memref.load %bias[%j] : memref<{n}xf32>")
        lines.append(f"        %biased = arith.addf {cur_val}, %vbias : f32")
        cur_val = "%biased"
    if extra_add_buf:
        lines.extend(_load_as_f32("%vadd", "%add_buf", "%ic", mn, extra_add_dtype, "        "))
        lines.append(f"        %added = arith.addf {cur_val}, %vadd : f32")
        cur_val = "%added"

    if activation == "relu":
        lines.append(f"        %gt = arith.cmpf ogt, {cur_val}, %zero : f32")
        lines.append(f"        %act = arith.select %gt, {cur_val}, %zero : f32")
        cur_val = "%act"
    elif activation == "silu":
        lines.append(f"        %neg = arith.subf %zero, {cur_val} : f32")
        lines.append(f"        %ex = math.exp %neg {EXP_ATTR} : f32")
        lines.append("        %den = arith.addf %one, %ex : f32")
        lines.append(f"        %act = arith.divf {cur_val}, %den : f32")
        cur_val = "%act"
    elif activation == "tanh":
        # Portable algebraic tanh(x) = (exp(2x) - 1) / (exp(2x) + 1) admitted on all 4 tile targets.
        lines.append(f"        %two_x = arith.mulf %two, {cur_val} : f32")
        lines.append(f"        %e2x = math.exp %two_x {EXP_ATTR} : f32")
        lines.append("        %num = arith.subf %e2x, %one : f32")
        lines.append("        %den = arith.addf %e2x, %one : f32")
        lines.append("        %act = arith.divf %num, %den : f32")
        cur_val = "%act"
    elif activation is not None:
        raise ValueError(f"Unsupported activation {activation!r}; expected 'relu', 'tanh', 'silu', or None")

    lines.extend(_store_from_f32(cur_val, "%c", "%ic", mn, out_dtype, "        "))
    lines.append("      }")
    lines.append("    }")
    lines.append("    return")
    lines.append("  }")
    return "\n".join(lines)


def _bmm_stage_fn(
    fn_name: str,
    batch: int,
    m: int,
    n: int,
    k: int,
    *,
    lhs_dtype: str = "bf16",
    rhs_dtype: str = "bf16",
    out_dtype: str = "f32",
    rhs_transposed: bool = False,
    use_fma: bool = False,
    scale: float | None = None,
    causal: bool = False,
) -> str:
    """Emit a 3-loop batched contraction stage (``match_3d_contraction_indices``)."""
    mk, kn, mn = m * k, k * n, m * n
    bmk, bkn, bmn = batch * mk, batch * kn, batch * mn
    lines = [
        f"  func.func @{fn_name}(%a: memref<{bmk}x{lhs_dtype}>, %b: memref<{bkn}x{rhs_dtype}>, %c: memref<{bmn}x{out_dtype}>) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cb = arith.constant {batch} : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        f"    %ck = arith.constant {k} : index",
        f"    %str_mk = arith.constant {mk} : index",
        f"    %str_kn = arith.constant {kn} : index",
        f"    %str_mn = arith.constant {mn} : index",
        "    %zero = arith.constant 0.0 : f32",
    ]
    if scale is not None:
        lines.append(f"    %scale = arith.constant {_fmt_f32(scale)} : f32")
    if causal:
        lines.append(f"    %ninf = arith.constant {NEG_INF_HEX} : f32")

    lines.extend([
        "    scf.for %bi = %c0 to %cb step %c1 {",
        "      %ba = arith.muli %bi, %str_mk : index",
        "      %bb = arith.muli %bi, %str_kn : index",
        "      %bc = arith.muli %bi, %str_mn : index",
        "      scf.for %i = %c0 to %cm step %c1 {",
        "        %ik = arith.muli %i, %ck : index",
        "        %row_a = arith.addi %ba, %ik : index",
        "        %in_off = arith.muli %i, %cn : index",
        "        %row_c = arith.addi %bc, %in_off : index",
        "        scf.for %j = %c0 to %cn step %c1 {",
    ])
    if rhs_transposed:
        lines.append("          %jk = arith.muli %j, %ck : index")
        lines.append("          %col_b = arith.addi %bb, %jk : index")
    lines.append("          %dot = scf.for %p = %c0 to %ck step %c1 iter_args(%acc = %zero) -> (f32) {")
    lines.append("            %ia = arith.addi %row_a, %p : index")
    if rhs_transposed:
        lines.append("            %ib = arith.addi %col_b, %p : index")
    else:
        lines.append("            %pn = arith.muli %p, %cn : index")
        lines.append("            %pnj = arith.addi %pn, %j : index")
        lines.append("            %ib = arith.addi %bb, %pnj : index")
    lines.extend(_load_as_f32("%va", "%a", "%ia", bmk, lhs_dtype, "            "))
    lines.extend(_load_as_f32("%vb", "%b", "%ib", bkn, rhs_dtype, "            "))
    if use_fma:
        lines.append("            %next = math.fma %va, %vb, %acc : f32")
    else:
        lines.append("            %prod = arith.mulf %va, %vb : f32")
        lines.append("            %next = arith.addf %acc, %prod : f32")
    lines.append("            scf.yield %next : f32")
    lines.append("          }")

    cur = "%dot"
    if scale is not None:
        lines.append(f"          %scaled = arith.mulf {cur}, %scale : f32")
        cur = "%scaled"
    if causal:
        lines.append("          %cond = arith.cmpi ule, %j, %i : index")
        lines.append(f"          %masked = arith.select %cond, {cur}, %ninf : f32")
        cur = "%masked"
    lines.append("          %ic = arith.addi %row_c, %j : index")
    lines.extend(_store_from_f32(cur, "%c", "%ic", bmn, out_dtype, "          "))
    lines.extend([
        "        }",
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    return "\n".join(lines)


def _gqa_4d_contraction_stage_fn(
    fn_name: str,
    batch: int,
    n_q_heads: int,
    n_kv_heads: int,
    m: int,
    n: int,
    k: int,
    *,
    lhs_dtype: str = "bf16",
    rhs_dtype: str = "bf16",
    out_dtype: str = "f32",
    rhs_transposed: bool = False,
    scale: float | None = None,
    causal: bool = False,
) -> str:
    """Emit a 4-loop GQA/MHA contraction stage (``match_4d_gqa_indices``)."""
    group_ratio = n_q_heads // n_kv_heads
    mk, kn, mn = m * k, k * n, m * n
    a_ext = batch * n_q_heads * mk
    b_ext = batch * n_kv_heads * kn
    c_ext = batch * n_q_heads * mn

    lines = [
        f"  func.func @{fn_name}(%a: memref<{a_ext}x{lhs_dtype}>, %b: memref<{b_ext}x{rhs_dtype}>, %c: memref<{c_ext}x{out_dtype}>) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cb = arith.constant {batch} : index",
        f"    %cqh = arith.constant {n_q_heads} : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        f"    %ck = arith.constant {k} : index",
        f"    %str_ab = arith.constant {n_q_heads * mk} : index",
        f"    %str_ah = arith.constant {mk} : index",
        f"    %str_bb = arith.constant {n_kv_heads * kn} : index",
        f"    %str_bh = arith.constant {kn} : index",
        f"    %str_cb = arith.constant {n_q_heads * mn} : index",
        f"    %str_ch = arith.constant {mn} : index",
        "    %zero = arith.constant 0.0 : f32",
    ]
    if group_ratio > 1:
        lines.append(f"    %cg = arith.constant {group_ratio} : index")
    if scale is not None:
        lines.append(f"    %scale = arith.constant {_fmt_f32(scale)} : f32")
    if causal:
        lines.append(f"    %ninf = arith.constant {NEG_INF_HEX} : f32")

    lines.extend([
        "    scf.for %bi = %c0 to %cb step %c1 {",
        "      %ab = arith.muli %bi, %str_ab : index",
        "      %bb = arith.muli %bi, %str_bb : index",
        "      %cb_off = arith.muli %bi, %str_cb : index",
        "      scf.for %qh = %c0 to %cqh step %c1 {",
    ])
    if group_ratio > 1:
        lines.append("        %kvh = arith.divui %qh, %cg : index")
        kvh_var = "%kvh"
    else:
        kvh_var = "%qh"
    lines.extend([
        "        %ah_off = arith.muli %qh, %str_ah : index",
        "        %abh = arith.addi %ab, %ah_off : index",
        f"        %bh_off = arith.muli {kvh_var}, %str_bh : index",
        "        %bbh = arith.addi %bb, %bh_off : index",
        "        %ch_off = arith.muli %qh, %str_ch : index",
        "        %cbh = arith.addi %cb_off, %ch_off : index",
        "        scf.for %r = %c0 to %cm step %c1 {",
        "          %rk = arith.muli %r, %ck : index",
        "          %a_row = arith.addi %abh, %rk : index",
        "          %rn = arith.muli %r, %cn : index",
        "          %c_row = arith.addi %cbh, %rn : index",
        "          scf.for %col = %c0 to %cn step %c1 {",
    ])
    if rhs_transposed:
        lines.append("            %col_k = arith.muli %col, %ck : index")
        lines.append("            %b_col = arith.addi %bbh, %col_k : index")
    lines.append("            %dot = scf.for %p = %c0 to %ck step %c1 iter_args(%acc = %zero) -> (f32) {")
    lines.append("              %ia = arith.addi %a_row, %p : index")
    if rhs_transposed:
        lines.append("              %ib = arith.addi %b_col, %p : index")
    else:
        lines.append("              %pn = arith.muli %p, %cn : index")
        lines.append("              %pnc = arith.addi %pn, %col : index")
        lines.append("              %ib = arith.addi %bbh, %pnc : index")
    lines.extend(_load_as_f32("%va", "%a", "%ia", a_ext, lhs_dtype, "              "))
    lines.extend(_load_as_f32("%vb", "%b", "%ib", b_ext, rhs_dtype, "              "))
    lines.append("              %next = math.fma %va, %vb, %acc : f32")
    lines.append("              scf.yield %next : f32")
    lines.append("            }")

    cur = "%dot"
    if scale is not None:
        lines.append(f"            %scaled = arith.mulf {cur}, %scale : f32")
        cur = "%scaled"
    if causal:
        lines.append("            %cond = arith.cmpi ule, %col, %r : index")
        lines.append(f"            %masked = arith.select %cond, {cur}, %ninf : f32")
        cur = "%masked"
    lines.append("            %ic = arith.addi %c_row, %col : index")
    lines.extend(_store_from_f32(cur, "%c", "%ic", c_ext, out_dtype, "            "))
    lines.extend([
        "          }",
        "        }",
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    return "\n".join(lines)


def _rmsnorm_stage_fn(
    fn_name: str,
    m: int,
    n: int,
    *,
    eps: float = 1e-6,
    in_dtype: str = "f32",
    out_dtype: str = "f32",
    has_residual: bool = False,
) -> str:
    """Emit a 2-pass row RMSNorm stage (``BoundRowReduce / RowNormSumSq``)."""
    mn = m * n
    inv_n = 1.0 / float(n)
    if has_residual:
        sig = (
            f"%x: memref<{mn}x{in_dtype}>, %res: memref<{mn}x{in_dtype}>, "
            f"%w: memref<{n}x{in_dtype}>, %out: memref<{mn}x{out_dtype}>"
        )
    else:
        sig = f"%x: memref<{mn}x{in_dtype}>, %w: memref<{n}x{in_dtype}>, %out: memref<{mn}x{out_dtype}>"

    lines = [
        f"  func.func @{fn_name}({sig}) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        "    %zero = arith.constant 0.0 : f32",
        "    %one = arith.constant 1.0 : f32",
        f"    %inv_n = arith.constant {_fmt_f32(inv_n)} : f32",
        f"    %eps = arith.constant {_fmt_f32(eps)} : f32",
        "    scf.for %i = %c0 to %cm step %c1 {",
        "      %row = arith.muli %i, %cn : index",
        "      %ss = scf.for %j = %c0 to %cn step %c1 iter_args(%s = %zero) -> (f32) {",
        "        %idx = arith.addi %row, %j : index",
    ]
    lines.extend(_load_as_f32("%vx", "%x", "%idx", mn, in_dtype, "        "))
    if has_residual:
        lines.extend(_load_as_f32("%vr", "%res", "%idx", mn, in_dtype, "        "))
        lines.append("        %val = arith.addf %vx, %vr : f32")
        val1 = "%val"
    else:
        val1 = "%vx"
    lines.extend([
        f"        %sq = arith.mulf {val1}, {val1} : f32",
        "        %next = arith.addf %s, %sq : f32",
        "        scf.yield %next : f32",
        "      }",
        "      %mean = arith.mulf %ss, %inv_n : f32",
        "      %var = arith.addf %mean, %eps : f32",
        "      %rms = math.sqrt %var : f32",
        "      %inv_rms = arith.divf %one, %rms : f32",
        "      scf.for %j2 = %c0 to %cn step %c1 {",
        "        %idx2 = arith.addi %row, %j2 : index",
    ])
    lines.extend(_load_as_f32("%vx2", "%x", "%idx2", mn, in_dtype, "        "))
    if has_residual:
        lines.extend(_load_as_f32("%vr2", "%res", "%idx2", mn, in_dtype, "        "))
        lines.append("        %val2 = arith.addf %vx2, %vr2 : f32")
        val2 = "%val2"
    else:
        val2 = "%vx2"
    lines.extend(_load_as_f32("%vw", "%w", "%j2", n, in_dtype, "        "))
    lines.append(f"        %scaled = arith.mulf {val2}, %inv_rms : f32")
    lines.append("        %normed = arith.mulf %scaled, %vw : f32")
    lines.extend(_store_from_f32("%normed", "%out", "%idx2", mn, out_dtype, "        "))
    lines.extend([
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    return "\n".join(lines)


def _softmax_stage_fn(
    fn_name: str,
    m: int,
    n: int,
    *,
    scale: float = 1.0,
    in_dtype: str = "f32",
    out_dtype: str = "f32",
) -> str:
    """Emit a 2-pass row Softmax stage (``BoundRowReduce / RowSoftmax``)."""
    mn = m * n
    use_scale = scale != 1.0
    lines = [
        f"  func.func @{fn_name}(%x: memref<{mn}x{in_dtype}>, %out: memref<{mn}x{out_dtype}>) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        "    %zero = arith.constant 0.0 : f32",
        f"    %ninf = arith.constant {NEG_INF_HEX} : f32",
    ]
    if use_scale:
        lines.append(f"    %scale = arith.constant {_fmt_f32(scale)} : f32")

    lines.extend([
        "    scf.for %i = %c0 to %cm step %c1 {",
        "      %row = arith.muli %i, %cn : index",
        "      %rmax = scf.for %j1 = %c0 to %cn step %c1 iter_args(%cur = %ninf) -> (f32) {",
        "        %idx1 = arith.addi %row, %j1 : index",
    ])
    lines.extend(_load_as_f32("%v1", "%x", "%idx1", mn, in_dtype, "        "))
    if use_scale:
        lines.append("        %s1 = arith.mulf %v1, %scale : f32")
        v1 = "%s1"
    else:
        v1 = "%v1"
    lines.extend([
        f"        %gt = arith.cmpf ogt, {v1}, %cur : f32",
        f"        %nx = arith.select %gt, {v1}, %cur : f32",
        "        scf.yield %nx : f32",
        "      }",
        "      %rsum = scf.for %j2 = %c0 to %cn step %c1 iter_args(%s = %zero) -> (f32) {",
        "        %idx2 = arith.addi %row, %j2 : index",
    ])
    lines.extend(_load_as_f32("%v2", "%x", "%idx2", mn, in_dtype, "        "))
    if use_scale:
        lines.append("        %s2 = arith.mulf %v2, %scale : f32")
        v2 = "%s2"
    else:
        v2 = "%v2"
    lines.extend([
        f"        %d2 = arith.subf {v2}, %rmax : f32",
        f"        %e2 = math.exp %d2 {EXP_ATTR} : f32",
        "        %ns = arith.addf %s, %e2 : f32",
        "        scf.yield %ns : f32",
        "      }",
        "      scf.for %j3 = %c0 to %cn step %c1 {",
        "        %idx3 = arith.addi %row, %j3 : index",
    ])
    lines.extend(_load_as_f32("%v3", "%x", "%idx3", mn, in_dtype, "        "))
    if use_scale:
        lines.append("        %s3 = arith.mulf %v3, %scale : f32")
        v3 = "%s3"
    else:
        v3 = "%v3"
    lines.extend([
        f"        %d3 = arith.subf {v3}, %rmax : f32",
        f"        %e3 = math.exp %d3 {EXP_ATTR} : f32",
        "        %p = arith.divf %e3, %rsum : f32",
    ])
    lines.extend(_store_from_f32("%p", "%out", "%idx3", mn, out_dtype, "        "))
    lines.extend([
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    return "\n".join(lines)


def _add_stage_fn(
    fn_name: str,
    m: int,
    n: int,
    *,
    lhs_dtype: str = "f32",
    rhs_dtype: str = "f32",
    out_dtype: str = "f32",
) -> str:
    """Emit a 2D elementwise add stage (``BoundElementwiseDag``)."""
    mn = m * n
    lines = [
        f"  func.func @{fn_name}(%a: memref<{mn}x{lhs_dtype}>, %b: memref<{mn}x{rhs_dtype}>, %out: memref<{mn}x{out_dtype}>) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        "    scf.for %i = %c0 to %cm step %c1 {",
        "      %row = arith.muli %i, %cn : index",
        "      scf.for %j = %c0 to %cn step %c1 {",
        "        %idx = arith.addi %row, %j : index",
    ]
    lines.extend(_load_as_f32("%va", "%a", "%idx", mn, lhs_dtype, "        "))
    lines.extend(_load_as_f32("%vb", "%b", "%idx", mn, rhs_dtype, "        "))
    lines.append("        %sum = arith.addf %va, %vb : f32")
    lines.extend(_store_from_f32("%sum", "%out", "%idx", mn, out_dtype, "        "))
    lines.extend([
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    return "\n".join(lines)


def _silu_mul_stage_fn(
    fn_name: str,
    m: int,
    n: int,
    *,
    in_dtype: str = "f32",
    out_dtype: str = "bf16",
) -> str:
    """Emit a 2D elementwise ``silu(gate) * up`` stage (``BoundElementwiseDag``)."""
    mn = m * n
    lines = [
        f"  func.func @{fn_name}(%gate: memref<{mn}x{in_dtype}>, %up: memref<{mn}x{in_dtype}>, %out: memref<{mn}x{out_dtype}>) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        "    %zero = arith.constant 0.0 : f32",
        "    %one = arith.constant 1.0 : f32",
        "    scf.for %i = %c0 to %cm step %c1 {",
        "      %row = arith.muli %i, %cn : index",
        "      scf.for %j = %c0 to %cn step %c1 {",
        "        %idx = arith.addi %row, %j : index",
    ]
    lines.extend(_load_as_f32("%vg", "%gate", "%idx", mn, in_dtype, "        "))
    lines.extend(_load_as_f32("%vu", "%up", "%idx", mn, in_dtype, "        "))
    lines.extend([
        "        %neg = arith.subf %zero, %vg : f32",
        f"        %ex = math.exp %neg {EXP_ATTR} : f32",
        "        %den = arith.addf %one, %ex : f32",
        "        %sg = arith.divf %vg, %den : f32",
        "        %res = arith.mulf %sg, %vu : f32",
    ])
    lines.extend(_store_from_f32("%res", "%out", "%idx", mn, out_dtype, "        "))
    lines.extend([
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# 1. Single-Stage Contractions
# ---------------------------------------------------------------------------

def make_gemm_program(
    m: int,
    n: int,
    k: int,
    *,
    in_dtype: str = "bf16",
    out_dtype: str = "f32",
    lhs_transposed: bool = False,
    rhs_transposed: bool = False,
    use_fma: bool = False,
) -> tuple[str, dict[str, Any]]:
    """Build a single-stage ``scf.for`` GEMM ``@pipeline`` program.

    Covers standard BF16/FP32 GEMM, ``transpose_matmul`` (``lhs_transposed=True``),
    ``lnc2_bf16_gemm``, and ``fp8_double_row_gemm`` (``in_dtype="f8E4M3FN"``).
    """
    m = _check_pos_int("m", m)
    n = _check_pos_int("n", n)
    k = _check_pos_int("k", k)
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)

    a_ty = f"memref<{m * k}x{in_dtype}>"
    b_ty = f"memref<{k * n}x{in_dtype}>"
    c_ty = f"memref<{m * n}x{out_dtype}>"
    mlir = _wrap_pipeline(
        [("%a", a_ty), ("%b", b_ty), ("%c", c_ty)],
        [],
        [("gemm", "gemm", [("%a", a_ty), ("%b", b_ty), ("%c", c_ty)])],
        [
            _gemm_stage_fn(
                "gemm",
                m,
                n,
                k,
                in_dtype=in_dtype,
                out_dtype=out_dtype,
                lhs_transposed=lhs_transposed,
                rhs_transposed=rhs_transposed,
                use_fma=use_fma,
            )
        ],
    )
    return mlir, make_program_contract(["input", "input", "output"])


def make_bmm_program(
    batch: int,
    m: int,
    n: int,
    k: int,
    *,
    in_dtype: str = "bf16",
    out_dtype: str = "f32",
) -> tuple[str, dict[str, Any]]:
    """Build a single-stage 3D batched matrix multiplication ``@pipeline`` program."""
    batch = _check_pos_int("batch", batch)
    m = _check_pos_int("m", m)
    n = _check_pos_int("n", n)
    k = _check_pos_int("k", k)
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)

    a_ty = f"memref<{batch * m * k}x{in_dtype}>"
    b_ty = f"memref<{batch * k * n}x{in_dtype}>"
    c_ty = f"memref<{batch * m * n}x{out_dtype}>"
    mlir = _wrap_pipeline(
        [("%a", a_ty), ("%b", b_ty), ("%c", c_ty)],
        [],
        [("bmm", "bmm", [("%a", a_ty), ("%b", b_ty), ("%c", c_ty)])],
        [
            _bmm_stage_fn(
                "bmm",
                batch,
                m,
                n,
                k,
                lhs_dtype=in_dtype,
                rhs_dtype=in_dtype,
                out_dtype=out_dtype,
            )
        ],
    )
    return mlir, make_program_contract(["input", "input", "output"])


def make_gemm_epilogue_program(
    m: int,
    n: int,
    k: int,
    *,
    has_bias: bool = True,
    activation: str = "relu",
    in_dtype: str = "bf16",
    out_dtype: str = "f32",
) -> tuple[str, dict[str, Any]]:
    """Build an unseen generic contraction + optional bias + activation epilogue program.

    ``activation`` may be ``"relu"``, ``"tanh"``, or ``"silu"``.
    """
    m = _check_pos_int("m", m)
    n = _check_pos_int("n", n)
    k = _check_pos_int("k", k)
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)
    if activation not in ("relu", "tanh", "silu"):
        raise ValueError(f"activation must be 'relu', 'tanh', or 'silu', got {activation!r}")

    a_ty = f"memref<{m * k}x{in_dtype}>"
    b_ty = f"memref<{k * n}x{in_dtype}>"
    bias_ty = f"memref<{n}xf32>"
    c_ty = f"memref<{m * n}x{out_dtype}>"

    if has_bias:
        params = [("%a", a_ty), ("%b", b_ty), ("%bias", bias_ty), ("%c", c_ty)]
        roles = ["input", "input", "input", "output"]
    else:
        params = [("%a", a_ty), ("%b", b_ty), ("%c", c_ty)]
        roles = ["input", "input", "output"]

    mlir = _wrap_pipeline(
        params,
        [],
        [("gemm_epilogue", "gemm_epilogue", params)],
        [
            _gemm_stage_fn(
                "gemm_epilogue",
                m,
                n,
                k,
                in_dtype=in_dtype,
                out_dtype=out_dtype,
                has_bias=has_bias,
                activation=activation,
            )
        ],
    )
    return mlir, make_program_contract(roles)


# ---------------------------------------------------------------------------
# 2. Single-Stage Row Reductions
# ---------------------------------------------------------------------------

def make_rmsnorm_program(
    m: int,
    n: int,
    *,
    eps: float = 1e-6,
    in_dtype: str = "f32",
    out_dtype: str = "f32",
    has_residual: bool = False,
) -> tuple[str, dict[str, Any]]:
    """Build a single-stage sequential ``scf.for`` RMSNorm ``@pipeline`` program."""
    m = _check_pos_int("m", m)
    n = _check_pos_int("n", n)
    if eps <= 0.0:
        raise ValueError(f"eps must be > 0, got {eps!r}")
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)

    x_ty = f"memref<{m * n}x{in_dtype}>"
    w_ty = f"memref<{n}x{in_dtype}>"
    out_ty = f"memref<{m * n}x{out_dtype}>"
    if has_residual:
        params = [("%x", x_ty), ("%res", x_ty), ("%w", w_ty), ("%out", out_ty)]
        roles = ["input", "input", "input", "output"]
    else:
        params = [("%x", x_ty), ("%w", w_ty), ("%out", out_ty)]
        roles = ["input", "input", "output"]

    mlir = _wrap_pipeline(
        params,
        [],
        [("rmsnorm", "rmsnorm", params)],
        [
            _rmsnorm_stage_fn(
                "rmsnorm",
                m,
                n,
                eps=eps,
                in_dtype=in_dtype,
                out_dtype=out_dtype,
                has_residual=has_residual,
            )
        ],
    )
    return mlir, make_program_contract(roles)


def make_softmax_program(
    m: int,
    n: int,
    *,
    scale: float = 1.0,
    in_dtype: str = "f32",
    out_dtype: str = "f32",
) -> tuple[str, dict[str, Any]]:
    """Build a single-stage 2-pass row Softmax ``@pipeline`` program."""
    m = _check_pos_int("m", m)
    n = _check_pos_int("n", n)
    if scale <= 0.0 or math.isnan(scale) or math.isinf(scale):
        raise ValueError(f"scale must be finite and > 0, got {scale!r}")
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)

    x_ty = f"memref<{m * n}x{in_dtype}>"
    out_ty = f"memref<{m * n}x{out_dtype}>"
    params = [("%x", x_ty), ("%out", out_ty)]
    mlir = _wrap_pipeline(
        params,
        [],
        [("softmax", "softmax", params)],
        [
            _softmax_stage_fn(
                "softmax",
                m,
                n,
                scale=scale,
                in_dtype=in_dtype,
                out_dtype=out_dtype,
            )
        ],
    )
    return mlir, make_program_contract(["input", "output"])


# ---------------------------------------------------------------------------
# 3. Single-Stage Elementwise / Multi-Store DAGs
# ---------------------------------------------------------------------------

def make_silu_program(
    m: int,
    n: int,
    *,
    dtype: str = "bf16",
) -> tuple[str, dict[str, Any]]:
    """Build a single-stage 2D SiLU (``x / (1 + exp(-x))``) ``@pipeline`` program."""
    m = _check_pos_int("m", m)
    n = _check_pos_int("n", n)
    dtype = _check_dtype("dtype", dtype)
    mn = m * n

    x_ty = f"memref<{mn}x{dtype}>"
    out_ty = f"memref<{mn}x{dtype}>"
    lines = [
        f"  func.func @silu(%x: {x_ty}, %out: {out_ty}) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        "    %zero = arith.constant 0.0 : f32",
        "    %one = arith.constant 1.0 : f32",
        "    scf.for %i = %c0 to %cm step %c1 {",
        "      %row = arith.muli %i, %cn : index",
        "      scf.for %j = %c0 to %cn step %c1 {",
        "        %idx = arith.addi %row, %j : index",
    ]
    lines.extend(_load_as_f32("%vx", "%x", "%idx", mn, dtype, "        "))
    lines.extend([
        "        %neg = arith.subf %zero, %vx : f32",
        f"        %ex = math.exp %neg {EXP_ATTR} : f32",
        "        %den = arith.addf %one, %ex : f32",
        "        %res = arith.divf %vx, %den : f32",
    ])
    lines.extend(_store_from_f32("%res", "%out", "%idx", mn, dtype, "        "))
    lines.extend([
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    params = [("%x", x_ty), ("%out", out_ty)]
    mlir = _wrap_pipeline(params, [], [("silu", "silu", params)], ["\n".join(lines)])
    return mlir, make_program_contract(["input", "output"])


def make_rope_program(
    m: int,
    n: int,
    *,
    dtype: str = "bf16",
) -> tuple[str, dict[str, Any]]:
    """Build a single-stage split-half 2D Givens rotation RoPE ``@pipeline`` program.

    Stores disjoint halves ``[0..H)`` and ``[H..2H)`` where ``H = n // 2``,
    matching ``EwAddrSplitLo`` / ``EwAddrSplitHi`` in ``TileSourceBinders.v``.
    """
    m = _check_pos_int("m", m)
    n = _check_pos_int("n", n)
    if n % 2 != 0:
        raise ValueError(f"RoPE head dimension n must be even, got {n}")
    dtype = _check_dtype("dtype", dtype)
    half = n // 2
    mn = m * n
    mh = m * half

    x_ty = f"memref<{mn}x{dtype}>"
    cs_ty = f"memref<{mh}x{dtype}>"
    out_ty = f"memref<{mn}x{dtype}>"
    lines = [
        f"  func.func @rope(%x: {x_ty}, %cos: {cs_ty}, %sin: {cs_ty}, %out: {out_ty}) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        f"    %ch = arith.constant {half} : index",
        "    scf.for %r = %c0 to %cm step %c1 {",
        "      %row_x = arith.muli %r, %cn : index",
        "      %row_cs = arith.muli %r, %ch : index",
        "      scf.for %j = %c0 to %ch step %c1 {",
        "        %idx_lo = arith.addi %row_x, %j : index",
        "        %idx_hi = arith.addi %idx_lo, %ch : index",
        "        %idx_cs = arith.addi %row_cs, %j : index",
    ]
    lines.extend(_load_as_f32("%x_lo", "%x", "%idx_lo", mn, dtype, "        "))
    lines.extend(_load_as_f32("%x_hi", "%x", "%idx_hi", mn, dtype, "        "))
    lines.extend(_load_as_f32("%vc", "%cos", "%idx_cs", mh, dtype, "        "))
    lines.extend(_load_as_f32("%vs", "%sin", "%idx_cs", mh, dtype, "        "))
    lines.extend([
        "        %t1 = arith.mulf %x_lo, %vc : f32",
        "        %t2 = arith.mulf %x_hi, %vs : f32",
        "        %y_lo = arith.subf %t1, %t2 : f32",
        "        %t3 = arith.mulf %x_lo, %vs : f32",
        "        %t4 = arith.mulf %x_hi, %vc : f32",
        "        %y_hi = arith.addf %t3, %t4 : f32",
    ])
    lines.extend(_store_from_f32("%y_lo", "%out", "%idx_lo", mn, dtype, "        ", tmp_name="%ylo_cast"))
    lines.extend(_store_from_f32("%y_hi", "%out", "%idx_hi", mn, dtype, "        ", tmp_name="%yhi_cast"))
    lines.extend([
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    params = [("%x", x_ty), ("%cos", cs_ty), ("%sin", cs_ty), ("%out", out_ty)]
    mlir = _wrap_pipeline(params, [], [("rope", "rope", params)], ["\n".join(lines)])
    return mlir, make_program_contract(["input", "input", "input", "output"])


def make_adamw_program(
    m: int,
    n: int,
    *,
    lr: float = 1e-3,
    beta1: float = 0.9,
    beta2: float = 0.999,
    eps: float = 1e-8,
    wd: float = 0.01,
    bc1: float = 0.9,
    bc2: float = 0.999,
    dtype: str = "f32",
) -> tuple[str, dict[str, Any]]:
    """Build a single-stage 3-output AdamW ``@pipeline`` program.

    Writes 3 disjoint output buffers: ``%p_out``, ``%m_out``, ``%v_out``.
    """
    m = _check_pos_int("m", m)
    n = _check_pos_int("n", n)
    dtype = _check_dtype("dtype", dtype)
    if eps <= 0.0 or bc1 <= 0.0 or bc2 <= 0.0:
        raise ValueError("eps, bc1, and bc2 must be > 0")
    mn = m * n
    ty = f"memref<{mn}x{dtype}>"
    decay = 1.0 - lr * wd
    one_m_b1 = 1.0 - beta1
    one_m_b2 = 1.0 - beta2
    inv_bc1 = 1.0 / bc1
    inv_bc2 = 1.0 / bc2

    lines = [
        f"  func.func @adamw(%p: {ty}, %g: {ty}, %m_in: {ty}, %v_in: {ty}, %p_out: {ty}, %m_out: {ty}, %v_out: {ty}) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
        f"    %lr = arith.constant {_fmt_f32(lr)} : f32",
        f"    %b1 = arith.constant {_fmt_f32(beta1)} : f32",
        f"    %omb1 = arith.constant {_fmt_f32(one_m_b1)} : f32",
        f"    %b2 = arith.constant {_fmt_f32(beta2)} : f32",
        f"    %omb2 = arith.constant {_fmt_f32(one_m_b2)} : f32",
        f"    %inv_bc1 = arith.constant {_fmt_f32(inv_bc1)} : f32",
        f"    %inv_bc2 = arith.constant {_fmt_f32(inv_bc2)} : f32",
        f"    %eps = arith.constant {_fmt_f32(eps)} : f32",
        f"    %decay = arith.constant {_fmt_f32(decay)} : f32",
        "    scf.for %i = %c0 to %cm step %c1 {",
        "      %row = arith.muli %i, %cn : index",
        "      scf.for %j = %c0 to %cn step %c1 {",
        "        %idx = arith.addi %row, %j : index",
    ]
    lines.extend(_load_as_f32("%vp", "%p", "%idx", mn, dtype, "        "))
    lines.extend(_load_as_f32("%vg", "%g", "%idx", mn, dtype, "        "))
    lines.extend(_load_as_f32("%vm", "%m_in", "%idx", mn, dtype, "        "))
    lines.extend(_load_as_f32("%vv", "%v_in", "%idx", mn, dtype, "        "))
    lines.extend([
        "        %bm = arith.mulf %b1, %vm : f32",
        "        %bg = arith.mulf %omb1, %vg : f32",
        "        %m_new = arith.addf %bm, %bg : f32",
        "        %g2 = arith.mulf %vg, %vg : f32",
        "        %bv = arith.mulf %b2, %vv : f32",
        "        %bg2 = arith.mulf %omb2, %g2 : f32",
        "        %v_new = arith.addf %bv, %bg2 : f32",
        "        %m_hat = arith.mulf %m_new, %inv_bc1 : f32",
        "        %v_hat = arith.mulf %v_new, %inv_bc2 : f32",
        "        %v_eps = arith.addf %v_hat, %eps : f32",
        "        %denom = math.sqrt %v_eps : f32",
        "        %step_ratio = arith.divf %m_hat, %denom : f32",
        "        %upd = arith.mulf %lr, %step_ratio : f32",
        "        %p_dec = arith.mulf %decay, %vp : f32",
        "        %p_new = arith.subf %p_dec, %upd : f32",
    ])
    lines.extend(_store_from_f32("%p_new", "%p_out", "%idx", mn, dtype, "        ", tmp_name="%p_cast"))
    lines.extend(_store_from_f32("%m_new", "%m_out", "%idx", mn, dtype, "        ", tmp_name="%m_cast"))
    lines.extend(_store_from_f32("%v_new", "%v_out", "%idx", mn, dtype, "        ", tmp_name="%v_cast"))
    lines.extend([
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    params = [
        ("%p", ty),
        ("%g", ty),
        ("%m_in", ty),
        ("%v_in", ty),
        ("%p_out", ty),
        ("%m_out", ty),
        ("%v_out", ty),
    ]
    mlir = _wrap_pipeline(params, [], [("adamw", "adamw", params)], ["\n".join(lines)])
    return mlir, make_program_contract(
        ["input", "input", "input", "input", "output", "output", "output"]
    )


def make_generic_elementwise_program(
    m: int,
    n: int,
    *,
    variant: str = "tanh_affine",
    dtype: str = "f32",
) -> tuple[str, dict[str, Any]]:
    """Build an unseen generic 2D elementwise DAG ``@pipeline`` program.

    Variants:
      - ``"tanh_affine"`` (default): ``y = tanh(a * x + b)`` (portable algebraic tanh)
      - ``"affine_exact"``: pure FP32 ``y = a * x + b`` (zero LUTs/contractions,
        eligible for ``policy="exact"``)
    """
    m = _check_pos_int("m", m)
    n = _check_pos_int("n", n)
    dtype = _check_dtype("dtype", dtype)
    if variant not in ("tanh_affine", "affine_exact"):
        raise ValueError(f"variant must be 'tanh_affine' or 'affine_exact', got {variant!r}")
    if variant == "affine_exact" and dtype != "f32":
        raise ValueError(f"variant='affine_exact' requires dtype='f32', got {dtype!r}")

    mn = m * n
    ty = f"memref<{mn}x{dtype}>"
    lines = [
        f"  func.func @elemwise(%a: {ty}, %x: {ty}, %b: {ty}, %y: {ty}) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cm = arith.constant {m} : index",
        f"    %cn = arith.constant {n} : index",
    ]
    if variant == "tanh_affine":
        lines.append("    %one = arith.constant 1.0 : f32")
        lines.append("    %two = arith.constant 2.0 : f32")
    lines.extend([
        "    scf.for %i = %c0 to %cm step %c1 {",
        "      %row = arith.muli %i, %cn : index",
        "      scf.for %j = %c0 to %cn step %c1 {",
        "        %idx = arith.addi %row, %j : index",
    ])
    lines.extend(_load_as_f32("%va", "%a", "%idx", mn, dtype, "        "))
    lines.extend(_load_as_f32("%vx", "%x", "%idx", mn, dtype, "        "))
    lines.extend(_load_as_f32("%vb", "%b", "%idx", mn, dtype, "        "))
    lines.extend([
        "        %ax = arith.mulf %va, %vx : f32",
        "        %z = arith.addf %ax, %vb : f32",
    ])
    if variant == "tanh_affine":
        lines.extend([
            "        %two_z = arith.mulf %two, %z : f32",
            f"        %e2z = math.exp %two_z {EXP_ATTR} : f32",
            "        %num = arith.subf %e2z, %one : f32",
            "        %den = arith.addf %e2z, %one : f32",
            "        %res = arith.divf %num, %den : f32",
        ])
        out_val = "%res"
    else:
        out_val = "%z"
    lines.extend(_store_from_f32(out_val, "%y", "%idx", mn, dtype, "        "))
    lines.extend([
        "      }",
        "    }",
        "    return",
        "  }",
    ])
    params = [("%a", ty), ("%x", ty), ("%b", ty), ("%y", ty)]
    mlir = _wrap_pipeline(params, [], [("elemwise", "elemwise", params)], ["\n".join(lines)])
    return mlir, make_program_contract(["input", "input", "input", "output"])


# ---------------------------------------------------------------------------
# 4. Single-Stage 1D Affine Scan (Mamba Selective Scan)
# ---------------------------------------------------------------------------

def make_mamba_scan_program(
    d: int,
    seq_len: int,
    state_dim: int = 16,
    *,
    dtype: str = "f32",
    out_dtype: str | None = None,
    exp_scale: float | None = None,
    zero_init: bool = True,
) -> tuple[str, dict[str, Any]]:
    """Build a single-stage Mamba selective affine scan ``@pipeline`` program.

    Matches ``BoundAffineScan`` in ``TileSourceBinders.v``:
      - ``state_dim > 1`` and ``zero_init=True`` (default): leading 2D zero-init
        loop followed by the 3-loop ``(d, s, t)`` scan (UB-free and semantically
        independent of initial ``%y``; contract role ``"state"`` because the
        subsequent scan reads ``%y``).
      - ``state_dim > 1`` and ``zero_init=False``: 3-loop ``(d, s, t)`` scan
        accumulating into caller's initial ``%y`` (contract role ``"state"``).
      - ``state_dim == 1``: 2-loop ``(d, t)`` scan writing directly into ``%y``
        (contract role ``"output"``).
    When ``exp_scale`` is given, computes ``dA = exp(exp_scale * delta * a)``,
    which normalizes to ``UnaryExpScaled`` and enables ``TileSchedule(fuse_exp_scale=True)``.
    """
    d = _check_pos_int("d", d)
    seq_len = _check_pos_int("seq_len", seq_len)
    state_dim = _check_pos_int("state_dim", state_dim)
    dtype = _check_dtype("dtype", dtype)
    eff_out_dtype = dtype if out_dtype is None else _check_dtype("out_dtype", out_dtype)

    dl = d * seq_len
    ds = d * state_dim
    sl = state_dim * seq_len

    delta_ty = f"memref<{dl}x{dtype}>"
    u_ty = f"memref<{dl}x{dtype}>"
    a_ty = f"memref<{ds}x{dtype}>"
    b_ty = f"memref<{sl}x{dtype}>"
    c_ty = f"memref<{sl}x{dtype}>"
    y_ty = f"memref<{dl}x{eff_out_dtype}>"

    lines = [
        f"  func.func @mamba_scan(%delta: {delta_ty}, %u: {u_ty}, %a: {a_ty}, %b: {b_ty}, %c: {c_ty}, %y: {y_ty}) {{",
        "    %c0 = arith.constant 0 : index",
        "    %c1 = arith.constant 1 : index",
        f"    %cd = arith.constant {d} : index",
        f"    %cl = arith.constant {seq_len} : index",
    ]
    if state_dim > 1:
        lines.append(f"    %cs = arith.constant {state_dim} : index")
    lines.append("    %zero = arith.constant 0.0 : f32")
    if exp_scale is not None:
        lines.append(f"    %exp_scale = arith.constant {_fmt_f32(exp_scale)} : f32")

    if state_dim > 1:
        if zero_init:
            lines.extend([
                "    scf.for %diz = %c0 to %cd step %c1 {",
                "      %d_lz = arith.muli %diz, %cl : index",
                "      scf.for %tz = %c0 to %cl step %c1 {",
                "        %dtz = arith.addi %d_lz, %tz : index",
            ])
            lines.extend(_store_from_f32("%zero", "%y", "%dtz", dl, eff_out_dtype, "        "))
            lines.extend([
                "      }",
                "    }",
            ])
        lines.extend([
            "    scf.for %di = %c0 to %cd step %c1 {",
            "      %d_l = arith.muli %di, %cl : index",
            "      %d_s = arith.muli %di, %cs : index",
            "      scf.for %si = %c0 to %cs step %c1 {",
            "        %idx_a = arith.addi %d_s, %si : index",
            "        %s_l = arith.muli %si, %cl : index",
        ])
        lines.extend(_load_as_f32("%va", "%a", "%idx_a", ds, dtype, "        "))
        lines.extend([
            "        %_h = scf.for %t = %c0 to %cl step %c1 iter_args(%h = %zero) -> (f32) {",
            "          %dt = arith.addi %d_l, %t : index",
            "          %st = arith.addi %s_l, %t : index",
        ])
        lines.extend(_load_as_f32("%vd", "%delta", "%dt", dl, dtype, "          "))
        lines.extend(_load_as_f32("%vu", "%u", "%dt", dl, dtype, "          "))
        lines.extend(_load_as_f32("%vb", "%b", "%st", sl, dtype, "          "))
        lines.extend(_load_as_f32("%vc", "%c", "%st", sl, dtype, "          "))
        if exp_scale is not None:
            lines.extend([
                "          %da_base = arith.mulf %vd, %va : f32",
                "          %da_arg = arith.mulf %da_base, %exp_scale : f32",
            ])
        else:
            lines.append("          %da_arg = arith.mulf %vd, %va : f32")
        lines.extend([
            f"          %da = math.exp %da_arg {EXP_ATTR} : f32",
            "          %db = arith.mulf %vd, %vb : f32",
            "          %dbu = arith.mulf %db, %vu : f32",
            "          %ah = arith.mulf %da, %h : f32",
            "          %h_next = arith.addf %ah, %dbu : f32",
        ])
        lines.extend(_load_as_f32("%y_old", "%y", "%dt", dl, eff_out_dtype, "          "))
        lines.extend([
            "          %hc = arith.mulf %h_next, %vc : f32",
            "          %y_new = arith.addf %y_old, %hc : f32",
        ])
        lines.extend(_store_from_f32("%y_new", "%y", "%dt", dl, eff_out_dtype, "          "))
        lines.extend([
            "          scf.yield %h_next : f32",
            "        }",
            "      }",
            "    }",
        ])
        y_role = "state"
    else:
        lines.extend([
            "    scf.for %di = %c0 to %cd step %c1 {",
            "      %d_l = arith.muli %di, %cl : index",
        ])
        lines.extend(_load_as_f32("%va", "%a", "%di", ds, dtype, "      "))
        lines.extend([
            "      %_h = scf.for %t = %c0 to %cl step %c1 iter_args(%h = %zero) -> (f32) {",
            "        %dt = arith.addi %d_l, %t : index",
        ])
        lines.extend(_load_as_f32("%vd", "%delta", "%dt", dl, dtype, "        "))
        lines.extend(_load_as_f32("%vu", "%u", "%dt", dl, dtype, "        "))
        lines.extend(_load_as_f32("%vb", "%b", "%t", sl, dtype, "        "))
        lines.extend(_load_as_f32("%vc", "%c", "%t", sl, dtype, "        "))
        if exp_scale is not None:
            lines.extend([
                "        %da_base = arith.mulf %vd, %va : f32",
                "        %da_arg = arith.mulf %da_base, %exp_scale : f32",
            ])
        else:
            lines.append("        %da_arg = arith.mulf %vd, %va : f32")
        lines.extend([
            f"        %da = math.exp %da_arg {EXP_ATTR} : f32",
            "        %db = arith.mulf %vd, %vb : f32",
            "        %dbu = arith.mulf %db, %vu : f32",
            "        %ah = arith.mulf %da, %h : f32",
            "        %h_next = arith.addf %ah, %dbu : f32",
            "        %y_new = arith.mulf %h_next, %vc : f32",
        ])
        lines.extend(_store_from_f32("%y_new", "%y", "%dt", dl, eff_out_dtype, "        "))
        lines.extend([
            "        scf.yield %h_next : f32",
            "      }",
            "    }",
        ])
        y_role = "output"

    lines.extend(["    return", "  }"])
    params = [
        ("%delta", delta_ty),
        ("%u", u_ty),
        ("%a", a_ty),
        ("%b", b_ty),
        ("%c", c_ty),
        ("%y", y_ty),
    ]
    mlir = _wrap_pipeline(params, [], [("mamba_scan", "mamba_scan", params)], ["\n".join(lines)])
    return mlir, make_program_contract(["input", "input", "input", "input", "input", y_role])


# ---------------------------------------------------------------------------
# 5. Multi-Stage @pipeline Programs (with intermediate memref.alloc buffers)
# ---------------------------------------------------------------------------

def make_rmsnorm_matmul_pipeline(
    m: int,
    k: int,
    n: int,
    *,
    has_residual_add: bool = False,
    eps: float = 1e-6,
    in_dtype: str = "bf16",
    out_dtype: str = "bf16",
    weight_dtype: str | None = None,
) -> tuple[str, dict[str, Any]]:
    """Build a 2-stage ``[rmsnorm, gemm]`` or 3-stage ``[add, rmsnorm, gemm]`` pipeline."""
    m = _check_pos_int("m", m)
    k = _check_pos_int("k", k)
    n = _check_pos_int("n", n)
    if eps <= 0.0:
        raise ValueError(f"eps must be > 0, got {eps!r}")
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)
    eff_w_dtype = (
        ("bf16" if in_dtype == "f32" else in_dtype)
        if weight_dtype is None
        else _check_dtype("weight_dtype", weight_dtype)
    )

    x_ty = f"memref<{m * k}x{in_dtype}>"
    w_rms_ty = f"memref<{k}x{in_dtype}>"
    t_norm_ty = f"memref<{m * k}x{eff_w_dtype}>"
    w_mat_ty = f"memref<{k * n}x{eff_w_dtype}>"
    out_ty = f"memref<{m * n}x{out_dtype}>"

    if has_residual_add:
        params = [
            ("%a", x_ty),
            ("%b", x_ty),
            ("%w_rms", w_rms_ty),
            ("%w_mat", w_mat_ty),
            ("%out", out_ty),
        ]
        allocs = [("%t_sum", x_ty), ("%t_norm", t_norm_ty)]
        calls = [
            ("add", "stage_add", [("%a", x_ty), ("%b", x_ty), ("%t_sum", x_ty)]),
            ("rmsnorm", "stage_rmsnorm", [("%t_sum", x_ty), ("%w_rms", w_rms_ty), ("%t_norm", t_norm_ty)]),
            ("gemm", "stage_gemm", [("%t_norm", t_norm_ty), ("%w_mat", w_mat_ty), ("%out", out_ty)]),
        ]
        funcs = [
            _add_stage_fn("stage_add", m, k, lhs_dtype=in_dtype, rhs_dtype=in_dtype, out_dtype=in_dtype),
            _rmsnorm_stage_fn("stage_rmsnorm", m, k, eps=eps, in_dtype=in_dtype, out_dtype=eff_w_dtype),
            _gemm_stage_fn("stage_gemm", m, n, k, in_dtype=eff_w_dtype, out_dtype=out_dtype),
        ]
        roles = ["input", "input", "input", "input", "output"]
    else:
        params = [
            ("%x", x_ty),
            ("%w_rms", w_rms_ty),
            ("%w_mat", w_mat_ty),
            ("%out", out_ty),
        ]
        allocs = [("%t_norm", t_norm_ty)]
        calls = [
            ("rmsnorm", "stage_rmsnorm", [("%x", x_ty), ("%w_rms", w_rms_ty), ("%t_norm", t_norm_ty)]),
            ("gemm", "stage_gemm", [("%t_norm", t_norm_ty), ("%w_mat", w_mat_ty), ("%out", out_ty)]),
        ]
        funcs = [
            _rmsnorm_stage_fn("stage_rmsnorm", m, k, eps=eps, in_dtype=in_dtype, out_dtype=eff_w_dtype),
            _gemm_stage_fn("stage_gemm", m, n, k, in_dtype=eff_w_dtype, out_dtype=out_dtype),
        ]
        roles = ["input", "input", "input", "output"]

    mlir = _wrap_pipeline(params, allocs, calls, funcs)
    return mlir, make_program_contract(roles)


def make_matmul_add_rmsnorm_pipeline(
    m: int,
    k: int,
    n: int,
    *,
    eps: float = 1e-6,
    in_dtype: str = "bf16",
    out_dtype: str = "bf16",
) -> tuple[str, dict[str, Any]]:
    """Build a 3-stage ``[gemm, add, rmsnorm]`` pipeline with intermediate ``memref.alloc``s."""
    m = _check_pos_int("m", m)
    k = _check_pos_int("k", k)
    n = _check_pos_int("n", n)
    if eps <= 0.0:
        raise ValueError(f"eps must be > 0, got {eps!r}")
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)

    a_ty = f"memref<{m * k}x{in_dtype}>"
    b_ty = f"memref<{k * n}x{in_dtype}>"
    res_ty = f"memref<{m * n}xf32>"
    w_ty = f"memref<{n}xf32>"
    out_ty = f"memref<{m * n}x{out_dtype}>"

    params = [("%a", a_ty), ("%b", b_ty), ("%res", res_ty), ("%w_rms", w_ty), ("%out", out_ty)]
    allocs = [("%t_mm", res_ty), ("%t_add", res_ty)]
    calls = [
        ("gemm", "stage_gemm", [("%a", a_ty), ("%b", b_ty), ("%t_mm", res_ty)]),
        ("add", "stage_add", [("%t_mm", res_ty), ("%res", res_ty), ("%t_add", res_ty)]),
        ("rmsnorm", "stage_rmsnorm", [("%t_add", res_ty), ("%w_rms", w_ty), ("%out", out_ty)]),
    ]
    funcs = [
        _gemm_stage_fn("stage_gemm", m, n, k, in_dtype=in_dtype, out_dtype="f32"),
        _add_stage_fn("stage_add", m, n, lhs_dtype="f32", rhs_dtype="f32", out_dtype="f32"),
        _rmsnorm_stage_fn("stage_rmsnorm", m, n, eps=eps, in_dtype="f32", out_dtype=out_dtype),
    ]
    mlir = _wrap_pipeline(params, allocs, calls, funcs)
    return mlir, make_program_contract(["input", "input", "input", "input", "output"])


def make_bmm_softmax_pipeline(
    batch: int,
    m: int,
    k: int,
    n: int,
    *,
    scale: float = 1.0,
    in_dtype: str = "bf16",
    out_dtype: str = "f32",
) -> tuple[str, dict[str, Any]]:
    """Build a 2-stage ``[bmm, softmax]`` pipeline connected by an intermediate ``memref.alloc``."""
    batch = _check_pos_int("batch", batch)
    m = _check_pos_int("m", m)
    k = _check_pos_int("k", k)
    n = _check_pos_int("n", n)
    if scale <= 0.0 or math.isnan(scale) or math.isinf(scale):
        raise ValueError(f"scale must be finite and > 0, got {scale!r}")
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)

    q_ty = f"memref<{batch * m * k}x{in_dtype}>"
    k_ty = f"memref<{batch * k * n}x{in_dtype}>"
    scores_ty = f"memref<{batch * m * n}xf32>"
    out_ty = f"memref<{batch * m * n}x{out_dtype}>"

    params = [("%q", q_ty), ("%k_mat", k_ty), ("%out", out_ty)]
    allocs = [("%t_scores", scores_ty)]
    calls = [
        ("bmm", "stage_bmm", [("%q", q_ty), ("%k_mat", k_ty), ("%t_scores", scores_ty)]),
        ("softmax", "stage_softmax", [("%t_scores", scores_ty), ("%out", out_ty)]),
    ]
    funcs = [
        _bmm_stage_fn("stage_bmm", batch, m, n, k, lhs_dtype=in_dtype, rhs_dtype=in_dtype, out_dtype="f32"),
        _softmax_stage_fn("stage_softmax", batch * m, n, scale=scale, in_dtype="f32", out_dtype=out_dtype),
    ]
    mlir = _wrap_pipeline(params, allocs, calls, funcs)
    return mlir, make_program_contract(["input", "input", "output"])


def make_swiglu_pipeline(
    m: int,
    k: int,
    inter_n: int,
    *,
    with_down_proj: bool = False,
    out_n: int | None = None,
    in_dtype: str = "bf16",
    out_dtype: str = "bf16",
) -> tuple[str, dict[str, Any]]:
    """Build a 3-stage ``[gemm_gate, gemm_up, silu_mul]`` or 4-stage ``[..., gemm_down]`` SwiGLU pipeline."""
    m = _check_pos_int("m", m)
    k = _check_pos_int("k", k)
    inter_n = _check_pos_int("inter_n", inter_n)
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)

    x_ty = f"memref<{m * k}x{in_dtype}>"
    w_proj_ty = f"memref<{k * inter_n}x{in_dtype}>"
    inter_f32_ty = f"memref<{m * inter_n}xf32>"

    if with_down_proj:
        down_n = k if out_n is None else _check_pos_int("out_n", out_n)
        w_down_ty = f"memref<{inter_n * down_n}x{in_dtype}>"
        act_ty = f"memref<{m * inter_n}x{in_dtype}>"
        out_ty = f"memref<{m * down_n}x{out_dtype}>"
        params = [
            ("%x", x_ty),
            ("%w_gate", w_proj_ty),
            ("%w_up", w_proj_ty),
            ("%w_down", w_down_ty),
            ("%out", out_ty),
        ]
        allocs = [("%t_gate", inter_f32_ty), ("%t_up", inter_f32_ty), ("%t_act", act_ty)]
        calls = [
            ("gemm_gate", "stage_gemm_gate", [("%x", x_ty), ("%w_gate", w_proj_ty), ("%t_gate", inter_f32_ty)]),
            ("gemm_up", "stage_gemm_up", [("%x", x_ty), ("%w_up", w_proj_ty), ("%t_up", inter_f32_ty)]),
            ("silu_mul", "stage_silu_mul", [("%t_gate", inter_f32_ty), ("%t_up", inter_f32_ty), ("%t_act", act_ty)]),
            ("gemm_down", "stage_gemm_down", [("%t_act", act_ty), ("%w_down", w_down_ty), ("%out", out_ty)]),
        ]
        funcs = [
            _gemm_stage_fn("stage_gemm_gate", m, inter_n, k, in_dtype=in_dtype, out_dtype="f32"),
            _gemm_stage_fn("stage_gemm_up", m, inter_n, k, in_dtype=in_dtype, out_dtype="f32"),
            _silu_mul_stage_fn("stage_silu_mul", m, inter_n, in_dtype="f32", out_dtype=in_dtype),
            _gemm_stage_fn("stage_gemm_down", m, down_n, inter_n, in_dtype=in_dtype, out_dtype=out_dtype),
        ]
        roles = ["input", "input", "input", "input", "output"]
    else:
        out_ty = f"memref<{m * inter_n}x{out_dtype}>"
        params = [("%x", x_ty), ("%w_gate", w_proj_ty), ("%w_up", w_proj_ty), ("%out", out_ty)]
        allocs = [("%t_gate", inter_f32_ty), ("%t_up", inter_f32_ty)]
        calls = [
            ("gemm_gate", "stage_gemm_gate", [("%x", x_ty), ("%w_gate", w_proj_ty), ("%t_gate", inter_f32_ty)]),
            ("gemm_up", "stage_gemm_up", [("%x", x_ty), ("%w_up", w_proj_ty), ("%t_up", inter_f32_ty)]),
            ("silu_mul", "stage_silu_mul", [("%t_gate", inter_f32_ty), ("%t_up", inter_f32_ty), ("%out", out_ty)]),
        ]
        funcs = [
            _gemm_stage_fn("stage_gemm_gate", m, inter_n, k, in_dtype=in_dtype, out_dtype="f32"),
            _gemm_stage_fn("stage_gemm_up", m, inter_n, k, in_dtype=in_dtype, out_dtype="f32"),
            _silu_mul_stage_fn("stage_silu_mul", m, inter_n, in_dtype="f32", out_dtype=out_dtype),
        ]
        roles = ["input", "input", "input", "output"]

    mlir = _wrap_pipeline(params, allocs, calls, funcs)
    return mlir, make_program_contract(roles)


def make_lora_pipeline(
    m: int,
    k: int,
    n: int,
    rank: int = 16,
    *,
    in_dtype: str = "bf16",
    out_dtype: str = "bf16",
) -> tuple[str, dict[str, Any]]:
    """Build a 3-stage ``[gemm_w, gemm_a, gemm_b_add]`` low-rank LoRA pipeline."""
    m = _check_pos_int("m", m)
    k = _check_pos_int("k", k)
    n = _check_pos_int("n", n)
    rank = _check_pos_int("rank", rank)
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)

    x_ty = f"memref<{m * k}x{in_dtype}>"
    w_ty = f"memref<{k * n}x{in_dtype}>"
    a_ty = f"memref<{k * rank}x{in_dtype}>"
    b_ty = f"memref<{rank * n}x{in_dtype}>"
    base_ty = f"memref<{m * n}xf32>"
    mid_ty = f"memref<{m * rank}x{in_dtype}>"
    out_ty = f"memref<{m * n}x{out_dtype}>"

    params = [("%x", x_ty), ("%w", w_ty), ("%a", a_ty), ("%b", b_ty), ("%out", out_ty)]
    allocs = [("%t_base", base_ty), ("%t_mid", mid_ty)]
    calls = [
        ("gemm_w", "stage_gemm_w", [("%x", x_ty), ("%w", w_ty), ("%t_base", base_ty)]),
        ("gemm_a", "stage_gemm_a", [("%x", x_ty), ("%a", a_ty), ("%t_mid", mid_ty)]),
        ("gemm_b_add", "stage_gemm_b_add", [("%t_mid", mid_ty), ("%b", b_ty), ("%t_base", base_ty), ("%out", out_ty)]),
    ]
    funcs = [
        _gemm_stage_fn("stage_gemm_w", m, n, k, in_dtype=in_dtype, out_dtype="f32"),
        _gemm_stage_fn("stage_gemm_a", m, rank, k, in_dtype=in_dtype, out_dtype=in_dtype),
        _gemm_stage_fn(
            "stage_gemm_b_add",
            m,
            n,
            rank,
            in_dtype=in_dtype,
            out_dtype=out_dtype,
            extra_add_buf=True,
            extra_add_dtype="f32",
        ),
    ]
    mlir = _wrap_pipeline(params, allocs, calls, funcs)
    return mlir, make_program_contract(["input", "input", "input", "input", "output"])


def make_sdpa_pipeline(
    batch: int,
    n_q_heads: int,
    n_kv_heads: int,
    seq_q: int,
    seq_kv: int,
    head_dim: int,
    *,
    causal: bool = False,
    scale: float | None = None,
    in_dtype: str = "bf16",
    out_dtype: str = "f32",
) -> tuple[str, dict[str, Any]]:
    """Build a 3-stage ``[bmm_qk, softmax, bmm_pv]`` SDPA / GQA causal SDPA pipeline.

    Supports both single-head anchor SDPA (``batch=1, n_q_heads=1, n_kv_heads=1``)
    and grouped-query causal SDPA (``n_q_heads = ratio * n_kv_heads``).
    """
    batch = _check_pos_int("batch", batch)
    n_q_heads = _check_pos_int("n_q_heads", n_q_heads)
    n_kv_heads = _check_pos_int("n_kv_heads", n_kv_heads)
    seq_q = _check_pos_int("seq_q", seq_q)
    seq_kv = _check_pos_int("seq_kv", seq_kv)
    head_dim = _check_pos_int("head_dim", head_dim)
    if n_q_heads % n_kv_heads != 0:
        raise ValueError(
            f"n_q_heads ({n_q_heads}) must be divisible by n_kv_heads ({n_kv_heads})"
        )
    in_dtype = _check_dtype("in_dtype", in_dtype)
    out_dtype = _check_dtype("out_dtype", out_dtype)

    eff_scale = (1.0 / math.sqrt(float(head_dim))) if scale is None else float(scale)
    if eff_scale <= 0.0 or math.isnan(eff_scale) or math.isinf(eff_scale):
        raise ValueError(f"scale must be finite and > 0, got {eff_scale!r}")

    q_ext = batch * n_q_heads * seq_q * head_dim
    kv_ext = batch * n_kv_heads * seq_kv * head_dim
    scores_ext = batch * n_q_heads * seq_q * seq_kv

    q_ty = f"memref<{q_ext}x{in_dtype}>"
    k_ty = f"memref<{kv_ext}x{in_dtype}>"
    v_ty = f"memref<{kv_ext}x{in_dtype}>"
    scores_ty = f"memref<{scores_ext}xf32>"
    out_ty = f"memref<{q_ext}x{out_dtype}>"

    params = [("%q", q_ty), ("%k", k_ty), ("%v", v_ty), ("%out", out_ty)]
    allocs = [("%t_scores", scores_ty), ("%t_probs", scores_ty)]
    calls = [
        ("bmm_qk", "stage_bmm_qk", [("%q", q_ty), ("%k", k_ty), ("%t_scores", scores_ty)]),
        ("softmax", "stage_softmax", [("%t_scores", scores_ty), ("%t_probs", scores_ty)]),
        ("bmm_pv", "stage_bmm_pv", [("%t_probs", scores_ty), ("%v", v_ty), ("%out", out_ty)]),
    ]

    if batch == 1 and n_q_heads == 1 and n_kv_heads == 1:
        # 2D plain contraction for single-head anchor SDPA
        qk_fn = _bmm_stage_fn(
            "stage_bmm_qk",
            1,
            seq_q,
            seq_kv,
            head_dim,
            lhs_dtype=in_dtype,
            rhs_dtype=in_dtype,
            out_dtype="f32",
            rhs_transposed=True,
            use_fma=True,
            scale=eff_scale,
            causal=causal,
        )
        pv_fn = _bmm_stage_fn(
            "stage_bmm_pv",
            1,
            seq_q,
            head_dim,
            seq_kv,
            lhs_dtype="f32",
            rhs_dtype=in_dtype,
            out_dtype=out_dtype,
            rhs_transposed=False,
            use_fma=True,
        )
    else:
        qk_fn = _gqa_4d_contraction_stage_fn(
            "stage_bmm_qk",
            batch,
            n_q_heads,
            n_kv_heads,
            seq_q,
            seq_kv,
            head_dim,
            lhs_dtype=in_dtype,
            rhs_dtype=in_dtype,
            out_dtype="f32",
            rhs_transposed=True,
            scale=eff_scale,
            causal=causal,
        )
        pv_fn = _gqa_4d_contraction_stage_fn(
            "stage_bmm_pv",
            batch,
            n_q_heads,
            n_kv_heads,
            seq_q,
            head_dim,
            seq_kv,
            lhs_dtype="f32",
            rhs_dtype=in_dtype,
            out_dtype=out_dtype,
            rhs_transposed=False,
        )

    sm_fn = _softmax_stage_fn(
        "stage_softmax",
        batch * n_q_heads * seq_q,
        seq_kv,
        scale=1.0,
        in_dtype="f32",
        out_dtype="f32",
    )
    mlir = _wrap_pipeline(params, allocs, calls, [qk_fn, sm_fn, pv_fn])
    return mlir, make_program_contract(["input", "input", "input", "output"])


__all__ = [
    "make_program_contract",
    "make_gemm_program",
    "make_bmm_program",
    "make_gemm_epilogue_program",
    "make_rmsnorm_program",
    "make_softmax_program",
    "make_silu_program",
    "make_rope_program",
    "make_adamw_program",
    "make_generic_elementwise_program",
    "make_mamba_scan_program",
    "make_rmsnorm_matmul_pipeline",
    "make_matmul_add_rmsnorm_pipeline",
    "make_bmm_softmax_pipeline",
    "make_swiglu_pipeline",
    "make_lora_pipeline",
    "make_sdpa_pipeline",
]
