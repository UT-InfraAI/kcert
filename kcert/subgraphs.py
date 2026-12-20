"""Declarative SubgraphRegistry for K -> M and 1 -> 1 certified native lowerings.

Replaces the 17 bespoke SourcePipeline.*_artifact() methods and ad-hoc AST
pattern matchers with clean family names:
  - `cta.stable_row`
  - `cta.norm`
  - `contraction.strided_leaf`
  - `attention.online_softmax`
  - `reduction.cta_row_reduce`

Geometry and default inference here is strictly UNTRUSTED; the sealed Coq
core (`SubgraphRegistry.v` + `OnlineSoftmaxKernel.v`) is the sole
acceptor.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Callable, TYPE_CHECKING

from kcert.diagnostics import Rejected

if TYPE_CHECKING:
    from kcert.session import Session


@dataclass(frozen=True)
class SubgraphSpec:
    family: str
    variants: tuple[str, ...]
    stage_arity: tuple[int, ...]
    default_policy: str
    allowed_params: frozenset[str]
    infer_defaults: Callable[
        [dict[str, Any], list[dict[str, Any]], dict[str, Any]],
        tuple[str, dict[str, Any], str],
    ]
    # Retired variant names and why. They are refused with code "retired_variant"; the worker
    # refuses them again with the reason of the core's [sg_retired_norm] (core/SubgraphRegistry.v).
    retired_variants: tuple[tuple[str, str], ...] = ()


# Legacy norm variants retired with their unverified printers.
_RETIRED_GROUPNORM = "an unused legacy GroupNorm variant of cta.norm; it was retired with its printer"
_RETIRED_UNVERIFIED_NORM = "an unused unverified per-thread variant of cta.norm; it was retired"
RETIRED_NORM_VARIANTS = (
    ("groupnorm_rna", _RETIRED_GROUPNORM),
    ("groupnorm_vector", _RETIRED_GROUPNORM),
    ("groupnorm_packed32", _RETIRED_GROUPNORM),
    ("groupnorm16", _RETIRED_UNVERIFIED_NORM),
    ("column_batchnorm", _RETIRED_UNVERIFIED_NORM),
)


@dataclass(frozen=True)
class SubgraphMatch:
    stages: tuple[str, ...]
    family: str
    variant: str
    inferred_params: dict[str, Any]


# ---------------------------------------------------------------------------
# Untrusted AST inspection helpers (pure JSON AST, zero regex)
# ---------------------------------------------------------------------------

def _iter_ops(region: dict[str, Any]):
    for op in region.get("operations", []):
        yield op
        for sub in op.get("regions", []):
            yield from _iter_ops(sub)


def _max_loop_depth(region: dict[str, Any]) -> int:
    best = 0
    for op in region.get("operations", []):
        if op.get("name") == "scf.for":
            d = 1 + _max_loop_depth(op["regions"][0])
            if d > best:
                best = d
        else:
            for sub in op.get("regions", []):
                d = _max_loop_depth(sub)
                if d > best:
                    best = d
    return best


def _stage_ops_names(prog_ir: dict[str, Any], st: dict[str, Any]) -> set[str]:
    norm = prog_ir["symbols"].get(st["symbol"])
    if norm is None:
        return set()
    return {op["name"] for op in _iter_ops(norm["body"])}


def _find_exp_profile(prog_ir: dict[str, Any], stages: list[dict[str, Any]]) -> str:
    for st in stages:
        norm = prog_ir["symbols"].get(st["symbol"])
        if norm is None:
            continue
        for op in _iter_ops(norm["body"]):
            if op["name"] == "math.exp":
                attr = op.get("attributes", {}).get("kcert.arithmetic")
                if isinstance(attr, dict) and attr.get("kind") == "string":
                    return str(attr["value"])
    return "fp32-exp-approx/v1"


def _buf_extent(prog_ir: dict[str, Any], buf_idx: int) -> int:
    b = prog_ir["buffers"][buf_idx]
    if b["kind"] == "subview":
        return int(b["len"])
    return int(b["extent"])


def _stage_read_buf_indices(st: dict[str, Any]) -> list[int]:
    return [
        int(st["args"][p]["buf"])
        for p in st["reads"]
        if p < len(st["args"]) and st["args"][p]["kind"] == "buffer"
    ]


def _stage_write_buf_indices(st: dict[str, Any]) -> list[int]:
    return [
        int(st["args"][p]["buf"])
        for p in st["writes"]
        if p < len(st["args"]) and st["args"][p]["kind"] == "buffer"
    ]


def _stage_const_indices(norm: dict[str, Any]) -> list[int]:
    out = []
    for op in _iter_ops(norm["body"]):
        if op["name"] == "arith.constant":
            val = op.get("attributes", {}).get("value", {})
            if val.get("kind") == "integer" and val.get("type") == "index":
                out.append(int(val["value"]))
    return out


def _single_scf_for(operations: list[dict[str, Any]]) -> dict[str, Any] | None:
    loops = [op for op in operations if op.get("name") == "scf.for"]
    return loops[0] if len(loops) == 1 else None


def _infer_fold_shape(norm: dict[str, Any] | None) -> tuple[int, int] | None:
    """Infer `(mid_upper, inner_upper)` from a 3-nested `scf.for` fold body.

    Mirrors `_fold_shape` in `runtime/search/reduction_placement.py`.
    """
    if norm is None:
        return None
    root = norm.get("body", {}).get("operations", [])
    constants: dict[int, int] = {}

    def _collect_consts(ops: list[dict[str, Any]]) -> None:
        for op in ops:
            if op.get("name") == "arith.constant":
                res = op.get("results", [])
                val = op.get("attributes", {}).get("value", {})
                if res and res[0][1] == "index" and val.get("kind") == "integer":
                    constants[int(res[0][0])] = int(val["value"])

    _collect_consts(root)
    outer = _single_scf_for(root)
    if outer is None or not outer.get("regions"):
        return None
    outer_ops = outer["regions"][0].get("operations", [])
    _collect_consts(outer_ops)
    columns = _single_scf_for(outer_ops)
    if columns is None or not columns.get("regions"):
        return None
    col_ops = columns["regions"][0].get("operations", [])
    _collect_consts(col_ops)
    fold = _single_scf_for(col_ops)
    col_operands = columns.get("operands", [])
    col_ub = constants.get(int(col_operands[1][0])) if len(col_operands) >= 2 else None
    if fold is None:
        return (col_ub, 0) if isinstance(col_ub, int) else None
    if len(fold.get("results", [])) == 1 and fold["results"][0][1] == "f32" and not columns.get("results"):
        fold_operands = fold.get("operands", [])
        steps = constants.get(int(fold_operands[1][0])) if len(fold_operands) >= 2 else None
        if isinstance(col_ub, int) and isinstance(steps, int):
            return (col_ub, steps)
    return (col_ub, 0) if isinstance(col_ub, int) else None


# ---------------------------------------------------------------------------
# Family 1: cta.stable_row
# ---------------------------------------------------------------------------

def _infer_stable_row(
    prog_ir: dict[str, Any],
    slice_stages: list[dict[str, Any]],
    params: dict[str, Any],
) -> tuple[str, dict[str, Any], str]:
    out = dict(params)
    k = len(slice_stages)
    with_gemm = bool(out.pop("with_gemm", False))
    variant = out.pop("variant", None)

    if variant is None:
        if with_gemm or k == 6:
            variant = "pipeline"
        elif k == 3:
            variant = "pooled_max"
        elif k == 5:
            # Distinguish 5-stage softmax tail (starts with 2-nested row max fold)
            # from 5-stage GEMM+LSE pipeline (starts with 3-nested GEMM).
            norm0 = prog_ir["symbols"].get(slice_stages[0]["symbol"])
            depth0 = _max_loop_depth(norm0["body"]) if norm0 else 0
            ops0 = _stage_ops_names(prog_ir, slice_stages[0])
            if depth0 >= 3 and "math.fma" in ops0 and "arith.cmpf" not in ops0:
                variant = "pipeline"
            else:
                variant = "tail"
        elif k == 4:
            ops2 = _stage_ops_names(prog_ir, slice_stages[2])
            if "math.exp" in ops2:
                variant = "tail"
            else:
                variant = "ordered_tree"
        else:
            variant = "tail"

    if "vector_width" in out:
        vw = int(out["vector_width"])
        if vw not in (1, 4):
            raise Rejected(
                f"cta.stable_row vector_width must be 1 or 4 (got {vw})",
                code="invalid_params",
                diagnostic={"code": "invalid_params", "detail": f"Invalid vector_width={vw}"},
            )
        out["vector_width"] = vw
    else:
        out["vector_width"] = 1

    if "warps" in out and "leaf_columns" not in out:
        out["leaf_columns"] = 32 * int(out["warps"])

    if "exp_profile" not in out:
        out["exp_profile"] = _find_exp_profile(prog_ir, slice_stages)

    if variant == "tail":
        # Infer capacity, width, matrix, leaf_columns, row_tile from the 4 or 5 tail stages:
        # [max_partial, max_final, exp_partial, exp_final (, normalize)]
        st_ml, st_mf = slice_stages[0], slice_stages[1]
        mf_writes = _stage_write_buf_indices(st_mf)
        ml_reads = _stage_read_buf_indices(st_ml)
        ml_writes = _stage_write_buf_indices(st_ml)
        cap = int(out.get("capacity", 0))
        if cap <= 0 and mf_writes:
            cap = _buf_extent(prog_ir, mf_writes[0])
        if cap > 0:
            out["capacity"] = cap

        matrix = out.get("matrix")
        if matrix is None and ml_reads:
            # Largest read buffer is the [M * N] matrix
            matrix = max(ml_reads, key=lambda b: _buf_extent(prog_ir, b))
            out["matrix"] = int(matrix)

        width = int(out.get("width", 0))
        if width <= 0 and matrix is not None and cap > 0:
            mat_ext = _buf_extent(prog_ir, int(matrix))
            if mat_ext % cap == 0:
                width = mat_ext // cap
                out["width"] = width

        if "leaf_columns" not in out and ml_writes and cap > 0:
            ml_ext = _buf_extent(prog_ir, ml_writes[0])
            if ml_ext % cap == 0:
                out["leaf_columns"] = ml_ext // cap

        if "row_tile" not in out:
            tile = 1
            mf_shape = _infer_fold_shape(prog_ir["symbols"].get(st_mf["symbol"]))
            if mf_shape is not None and 1 <= mf_shape[0] <= 32:
                tile = mf_shape[0]
            elif cap > 0:
                # Fallback 1: check st_mf's index constant arguments
                mf_idx_consts = [
                    int(a["value"])
                    for a in st_mf["args"]
                    if a["kind"] == "index" and a["index_kind"] == "const" and int(a["value"]) > 0
                ]
                outer_cnt: int | None = mf_idx_consts[0] if mf_idx_consts else None
                # Fallback 2: check public scalar upper bounds if st_mf takes a scalar arg
                if outer_cnt is None:
                    scalar_uppers = out.get("_scalar_uppers") or {}
                    for a in st_mf["args"]:
                        if a["kind"] == "index" and a["index_kind"] == "arg":
                            u = scalar_uppers.get(int(a["param"]))
                            if isinstance(u, int) and u > 0:
                                outer_cnt = u
                                break
                if outer_cnt is not None and outer_cnt > 0 and cap % outer_cnt == 0:
                    cand_tile = cap // outer_cnt
                    if 1 <= cand_tile <= 32:
                        tile = cand_tile
            out["row_tile"] = tile
        out.pop("_scalar_uppers", None)

        return variant, out, "exact"

    if variant == "pipeline":
        out.setdefault("grid", 132)
        out.setdefault("row_tile", 1)
        out.setdefault("leaf_columns", 256)
        return variant, out, "tf32-rne/v1"

    if variant in ("ordered_tree", "serial_residual"):
        out.setdefault("grid", 132)
        out.setdefault("leaf_columns", 128)
        out.setdefault("step_order", [])
        if variant == "ordered_tree":
            out.setdefault("physical_warps", 8)
        else:
            out.setdefault("threads", 128)
        return variant, out, "tf32-rne/v1"

    if variant == "pooled_max":
        out.setdefault("grid", 132)
        return variant, out, "tf32-rne/v1"

    return variant, out, "exact"


# ---------------------------------------------------------------------------
# Family 2: cta.norm
# ---------------------------------------------------------------------------

def _infer_norm(
    prog_ir: dict[str, Any],
    slice_stages: list[dict[str, Any]],
    params: dict[str, Any],
) -> tuple[str, dict[str, Any], str]:
    out = dict(params)
    kind = out.pop("kind", None) or out.pop("variant", None)
    k = len(slice_stages)
    if kind is None:
        if k == 5:
            kind = "instance_norm"
        elif k == 6:
            kind = "instance_norm" if out.get("with_gemm") else "groupnorm512"
        else:
            kind = "groupnorm512"

    out["kind"] = kind
    if kind in ("nhwc_bn_stats", "krsc_pack", "stem_im2col"):
        return kind, out, "exact"
    if kind == "instance_norm" and bool(out.get("with_gemm", False)):
        out.setdefault("grid", 132)
        return kind, out, "tf32-rne/v1"
    return kind, out, "exact"


# ---------------------------------------------------------------------------
# Family 3: contraction.strided_leaf
# ---------------------------------------------------------------------------

def _infer_contraction_leaf(
    prog_ir: dict[str, Any],
    slice_stages: list[dict[str, Any]],
    params: dict[str, Any],
) -> tuple[str, dict[str, Any], str]:
    out = dict(params)
    k = len(slice_stages)
    variant = out.pop("variant", None)
    if variant is None:
        if k == 1:
            variant = "direct_rne"
        elif k >= 9:
            variant = "compact_volume"
        elif "leaf_columns" in out or "step_order" in out:
            variant = "fused_leaf"
        elif any(key in out for key in ("grid", "wide_store", "tile_rows", "k_unroll", "raster", "operand_stages", "local_publication")):
            variant = "wide_tma_rne"
        else:
            variant = "wide_pointwise"

    if "operand_path" in out and variant != "direct_rne_epilogue":
        raise Rejected("operand_path requires a source-bound direct RNE epilogue", code="invalid_params")
    if "split_k" in out:
        min_splits = 1 if variant == "conv_nhwc_splitk" else 2
        if variant not in ("direct_rne", "direct_rne_epilogue", "conv_nhwc_splitk") or k != 1 or type(out["split_k"]) is not int or out["split_k"] < min_splits:
            raise Rejected("split_k requires one direct_rne GEMM or conv_nhwc_splitk and an integer slice count",
                           code="invalid_params")
        if out["split_k"] >= 2:
            allowed_sk = {"grid", "workspace", "split_k"} | ({"tile_m", "tile_oc", "stride_w", "bn_chunks", "bn_partial", "bn_partial2"} if variant == "conv_nhwc_splitk" else set())
            if not isinstance(out.get("workspace"), str) or not out["workspace"] or set(out) - allowed_sk:
                raise Rejected("TN split-K requires an internal workspace and only the grid selector", code="invalid_params")
        else:
            if set(out) - {"grid", "split_k", "tile_m", "tile_oc", "stride_w"}:
                raise Rejected("Direct OC-tiled conv_nhwc_splitk allows only grid, split_k, tile_m, tile_oc, stride_w selectors", code="invalid_params")

    elif variant == "direct_rne_epilogue" and (
        k != 1 or set(out) - {"grid", "operand_path", "tile_rows"} or
        ("operand_path" in out and out["operand_path"] != "register-a") or
        ("tile_rows" in out and out["tile_rows"] not in (64, 128))
    ):
        raise Rejected("direct_rne_epilogue requires one GEMM with an in-loop tail and a grid selector",
                       code="invalid_params")
    if "tile_columns" in out:
        if (k != 1 or variant != "direct_rne" or (out.get("tile_rows"), out["tile_columns"]) not in
                ((64, 64), (64, 128), (128, 64)) or set(out) - {"grid", "tile_columns", "tile_rows"}):
            raise Rejected("Small direct TN tiles require one GEMM and one of (64,64), (64,128), (128,64)",
                           code="invalid_params")
    if variant in ("direct_rne", "direct_rne_epilogue", "weight_stream_rne", "wide_tma_rne", "fused_leaf"):
        out.setdefault("grid", 132)
        return variant, out, "tf32-rne/v1"
    if variant in ("wide_pointwise", "compact_volume", "conv_nhwc_splitk"):
        out.setdefault("grid", 132)
        return variant, out, "a100-tf32-mma/v1"
    return variant, out, "tf32-rne/v1"


def _infer_tf32_mma_bmm(
    prog_ir: dict[str, Any],
    slice_stages: list[dict[str, Any]],
    params: dict[str, Any],
) -> tuple[str, dict[str, Any], str]:
    """One batched TF32 product stage on A100 (#1688); Coq reads every size from the source."""
    out = dict(params)
    return out.setdefault("variant", "guarded"), out, "a100-tf32-mma/v1"


# ---------------------------------------------------------------------------
# Family 4: attention.online_softmax
# ---------------------------------------------------------------------------

def _online_softmax_tree(width: int, given: dict[str, Any]) -> dict[str, int]:
    """Propose online-tree factors `width = steps * lanes * rows2 * 2^k` the kernel emitter supports.

    Prefers at most 256 threads, then the fewest elements per thread (at least four, in whole 16-byte
    packets where possible), then the fewest steps.
    Factors in `given` are kept. The sealed core re-checks the choice and its error envelope."""
    software = given.get("exp_profile") == "fp32-exp-software/v2"
    best = None
    for k in range(6):
        for rows2 in (range(1, 33) if k == 5 else (1,)):
            threads = rows2 << k
            for lanes in range(1, 65):
                steps, rest = divmod(width, threads * lanes)
                tree = {"steps": steps, "lanes": lanes, "rows2": rows2}
                if rest or not steps or any(given.get(key, value) != value for key, value in tree.items()):
                    continue
                adds = (1 << k) + rows2 + steps - 2 + lanes * steps
                load = 16 * (steps + 1) + adds
                if 10000 * (load - width + 1) > 16777216 if software else load > 15 + width:
                    continue
                score = (threads > 256, max(4, steps * lanes) * (1 if lanes % 4 == 0 else 2), steps)
                if best is None or score < best[0]:
                    best = (score, tree)
    return best[1] if best else {"steps": 1, "lanes": 32, "rows2": 1}


def _infer_online_softmax(
    prog_ir: dict[str, Any],
    slice_stages: list[dict[str, Any]],
    params: dict[str, Any],
) -> tuple[str, dict[str, Any], str]:
    out = {key: value for key, value in params.items() if value is not None}
    for key in ("rows", "width", "steps", "lanes", "rows2"):
        if key in out and type(out[key]) is not int:
            raise Rejected(f"attention.online_softmax {key} must be an integer, got {out[key]!r}", code="invalid_params")
    mode = out.get("mode") or out.pop("variant", None) or "row"
    out["mode"] = mode
    if mode != "row":
        return mode, out, "fp32-online-softmax/v1"

    all_ops: set[str] = set()
    for st in slice_stages:
        all_ops |= _stage_ops_names(prog_ir, st)

    if "kind" not in out:
        if "math.log" in all_ops and "arith.divf" not in all_ops:
            # Distinguish logsumexp (writes [rows]) vs log_softmax (writes [rows*width])
            in_reads = _stage_read_buf_indices(slice_stages[0])
            out_writes = _stage_write_buf_indices(slice_stages[-1])
            in_ext = _buf_extent(prog_ir, in_reads[0]) if in_reads else 0
            out_ext = _buf_extent(prog_ir, out_writes[0]) if out_writes else 0
            out["kind"] = "log_softmax" if (in_ext > 0 and out_ext == in_ext) else "logsumexp"
        else:
            out["kind"] = "softmax"

    if "exp_profile" not in out:
        out["exp_profile"] = _find_exp_profile(prog_ir, slice_stages)

    # Infer rows and width from input/intermediate buffer extents if omitted
    if "rows" not in out or "width" not in out:
        in_reads = _stage_read_buf_indices(slice_stages[0])
        w0 = _stage_write_buf_indices(slice_stages[0])
        total = _buf_extent(prog_ir, in_reads[0]) if in_reads else 0
        if "rows" not in out and w0:
            out["rows"] = _buf_extent(prog_ir, w0[0])
        rows = out.get("rows")
        if "width" not in out and rows is not None and rows > 0 and total % rows == 0:
            out["width"] = total // rows

    width = out.get("width", 0)
    for key, value in _online_softmax_tree(width if type(width) is int and width > 0 else 0, out).items():
        out.setdefault(key, value)
    return "row", out, "fp32-online-softmax/v1"


# ---------------------------------------------------------------------------
# Declarative Registry
# ---------------------------------------------------------------------------

def _infer_fused_sdpa(prog_ir, stages, params):
    params = dict(params)
    variant = params.pop("variant", "strict")
    args = stages[0]["args"]
    # The verified binder checks the actual QK and PV bodies and constant
    # activities. These scalar arguments merely supply a shape proposal.
    if len(args) == 6 and all(arg.get("index_kind") == "const" for arg in args[3:]):
        rows, length, dim = (int(arg["value"]) for arg in args[3:])
        if length > 0 and rows % length == 0:
            for name, value in (("pairs", rows // length), ("length", length), ("dim", dim)):
                params.setdefault(name, value)
    if len(stages) == 6:
        qk, pv = (prog_ir['symbols'][stages[i]['symbol']] for i in (0,5))
        if all(any(op['name'] == 'arith.bitcast' for op in _iter_ops(gemm['body'])) for gemm in (qk,pv)):
            params.setdefault('source_tf32', True)
        norm = prog_ir['symbols'][stages[2]['symbol']]
        words = [op.get('attributes', {}).get('value', {}) for op in _iter_ops(norm['body']) if op['name'] == 'arith.constant']
        floating = [int(a['raw']) for a in words if a.get('kind') == 'floating' and a.get('type') == 'f32']
        if len(floating) == 1:
            params.setdefault('causal', True)
            params.setdefault('scale_word', floating[0])
    policy = "fp32-fused-online-sdpa/v1"
    if variant in ("tf32_mma", "tf32_mma_pruned"):
        policy = "tf32-mma-fused-online-sdpa/v1"
    elif variant == "tf32_qk":
        policy = "tf32-rna-fused-online-sdpa-wide/v1" if params.get("wide_inputs") else "tf32-rna-fused-online-sdpa/v1"
    if params.get("norm_inputs"):
        policy = ("tf32-mma-norm-fused-online-sdpa/v1" if variant in ("tf32_mma", "tf32_mma_pruned")
                  else "fp32-norm-fused-online-sdpa/v1")
    return variant, params, policy


# ---------------------------------------------------------------------------
# Family: reduction.cta_row_reduce
# ---------------------------------------------------------------------------

def _infer_cta_row_reduce(
    prog_ir: dict[str, Any], slice_stages: list[dict[str, Any]], params: dict[str, Any],
) -> tuple[str, dict[str, Any], str]:
    """Schedule defaults only. Coq reads the row shape from the admitted source."""
    resolved = {k: v for k, v in params.items() if k != "version"}
    variant = resolved.pop("variant", None) or ("fused" if len(slice_stages) > 1 else "single")
    if (variant == "fused") != (len(slice_stages) > 1):
        raise Rejected(
            f"reduction.cta_row_reduce variant {variant!r} does not fit {len(slice_stages)} stage(s)",
            code="invalid_params",
            diagnostic={"code": "invalid_params", "family": "reduction.cta_row_reduce", "variant": variant},
        )
    for key in ("warps", "vector_width", "rows_per_block"):
        if key in resolved and (type(resolved[key]) is not int or resolved[key] < 1):
            raise Rejected(
                f"reduction.cta_row_reduce {key} must be a positive integer (got {resolved[key]!r})",
                code="invalid_params",
                diagnostic={"code": "invalid_params", "family": "reduction.cta_row_reduce", "parameter": key},
            )
    width = rows = 0
    for st in slice_stages:
        shape = _infer_fold_shape(prog_ir["symbols"].get(st["symbol"]))
        writes = _stage_write_buf_indices(st)
        if shape and shape[1] and writes:
            width, rows = shape[1], _buf_extent(prog_ir, writes[0])
            break
    if "warps" not in resolved:
        warps = 1
        if variant == "fused":
            # Keep at most 16 columns per thread in registers, or 64 (the Coq limit) past 8 warps.
            # The threads must divide the row, in whole vectors when the caller fixes the width.
            unit = 32 * resolved.get("vector_width", 1)
            while warps < 32 and width > (512 if warps < 8 else 2048) * warps and width % (2 * warps * unit) == 0:
                warps *= 2
        else:
            # One warp per row once the rows fill the device; few rows use a whole block each.
            while warps < 8 and rows * warps < 16384 and width >= 64 * warps:
                warps *= 2
        resolved["warps"] = warps
    warps = resolved["warps"]
    if "vector_width" not in resolved:
        unit = 128 * warps if variant == "fused" else 4
        resolved["vector_width"] = 4 if width and width % unit == 0 else 1
    resolved.setdefault("rows_per_block", 1 if warps > 1 else min(8, max(1, rows)))
    return variant, resolved, "fp32-reassociated-stats/v1"


def _make_trn_nki_infer(default_policy: str):
    def _infer(
        prog_ir: dict[str, Any],
        slice_stages: list[dict[str, Any]],
        params: dict[str, Any],
    ) -> tuple[str, dict[str, Any], str]:
        variant = str(params.get("variant", "nki_beta2"))
        resolved = {k: v for k, v in params.items() if k != "variant"}
        return variant, resolved, default_policy
    return _infer


def _make_tpu_mosaic_infer(default_policy: str):
    def _infer(
        prog_ir: dict[str, Any],
        slice_stages: list[dict[str, Any]],
        params: dict[str, Any],
    ) -> tuple[str, dict[str, Any], str]:
        variant = str(params.get("variant", "mosaic_mlir"))
        resolved = {k: v for k, v in params.items() if k != "variant"}
        return variant, resolved, default_policy
    return _infer


SUBGRAPH_REGISTRY: dict[str, SubgraphSpec] = {
    "attention.fused_online_sdpa": SubgraphSpec(
        family="attention.fused_online_sdpa", variants=("strict", "tf32_qk", "tf32_mma", "strict_warp", "tf32_mma_pruned"), stage_arity=(1, 4, 6),
        default_policy="fp32-fused-online-sdpa/v1", allowed_params=frozenset({"pairs", "length", "dim", "variant", "causal", "scale_word", "wide_inputs", "source_tf32", "norm_inputs"}),
        infer_defaults=_infer_fused_sdpa,
    ),
    "cta.stable_row": SubgraphSpec(
        family="cta.stable_row",
        variants=("tail", "pipeline", "ordered_tree", "serial_residual", "pooled_max"),
        stage_arity=(3, 4, 5, 6),
        default_policy="exact",
        allowed_params=frozenset({
            "variant", "with_gemm", "warps", "leaf_columns", "row_tile",
            "vector_width", "exp_profile", "grid", "step_order",
            "physical_warps", "threads", "capacity", "width", "matrix", "version",
        }),
        infer_defaults=_infer_stable_row,
    ),
    "cta.norm": SubgraphSpec(
        family="cta.norm",
        variants=(
            "groupnorm512", "instance_norm",
            "nhwc_bn_stats", "krsc_pack", "stem_im2col",
        ),
        stage_arity=(1, 2, 3, 4, 5, 6),
        default_policy="exact",
        allowed_params=frozenset({
            "kind", "variant", "grid", "rows", "columns",
            "ordered_fp32", "statistics", "with_gemm", "version",
            "d", "c", "block", "inv_d_hex", "eps_hex", "mom_hex", "omm_hex", "bessel_hex",
            "oc", "ic", "taps",
            "b", "h", "w", "oh", "ow", "kh", "kw", "sh", "sw", "ph", "pw", "kpad",
        }),
        infer_defaults=_infer_norm,
        retired_variants=RETIRED_NORM_VARIANTS,
    ),
    "contraction.strided_leaf": SubgraphSpec(
        family="contraction.strided_leaf",
        variants=("fused_leaf", "wide_pointwise", "wide_tma_rne", "direct_rne", "direct_rne_epilogue", "weight_stream_rne", "compact_volume", "conv_nhwc_splitk"),
        stage_arity=(1, 2, 9, 14),
        default_policy="tf32-rne/v1",
        allowed_params=frozenset({
            "variant", "grid", "leaf_columns", "step_order", "wide_store",
            "tile_rows", "tile_columns", "k_unroll", "raster", "operand_stages", "operand_path",
            "local_publication", "workspace", "split_k", "tile_m", "tile_oc", "stride_w", "bn_chunks", "bn_partial", "bn_partial2", "version",
        }),
        infer_defaults=_infer_contraction_leaf,
    ),
    "contraction.tf32_mma_bmm": SubgraphSpec(
        family="contraction.tf32_mma_bmm",
        variants=("guarded", "premised"),
        stage_arity=(1,),
        default_policy="a100-tf32-mma/v1",
        allowed_params=frozenset({"variant", "schedule", "grid", "version"}),
        infer_defaults=_infer_tf32_mma_bmm,
    ),
    "attention.online_softmax": SubgraphSpec(
        family="attention.online_softmax",
        variants=("row", "attention"),
        stage_arity=(1, 2, 3, 4, 5, 6),
        default_policy="fp32-online-softmax/v1",
        allowed_params=frozenset({
            "mode", "variant", "kind", "rows", "width", "steps",
            "lanes", "rows2", "exp_profile", "version",
        }),
        infer_defaults=_infer_online_softmax,
    ),
    "reduction.cta_row_reduce": SubgraphSpec(
        family="reduction.cta_row_reduce",
        variants=("single", "fused"),
        stage_arity=(1, 2, 3, 4, 5, 6, 7, 8),
        default_policy="fp32-reassociated-stats/v1",
        allowed_params=frozenset({"variant", "warps", "vector_width", "rows_per_block", "version"}),
        infer_defaults=_infer_cta_row_reduce,
    ),
    "trn.bf16_gemm": SubgraphSpec(
        family="trn.bf16_gemm",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-bf16-matmul/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "lhs_transposed", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-bf16-matmul/v1"),
    ),
    "trn.rmsnorm": SubgraphSpec(
        family="trn.rmsnorm",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-rmsnorm-lut/v1",
        allowed_params=frozenset({"variant", "m", "n", "eps_num", "eps_den", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-rmsnorm-lut/v1"),
    ),
    "trn.online_softmax": SubgraphSpec(
        family="trn.online_softmax",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-online-softmax-lut/v1",
        allowed_params=frozenset({"variant", "m", "n", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-online-softmax-lut/v1"),
    ),
    "trn.fused_online_sdpa": SubgraphSpec(
        family="trn.fused_online_sdpa",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-fused-sdpa/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "scale_num", "scale_den", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-fused-sdpa/v1"),
    ),
    "trn.lnc2_bf16_gemm": SubgraphSpec(
        family="trn.lnc2_bf16_gemm",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn2-lnc2-bf16-matmul/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn2-lnc2-bf16-matmul/v1"),
    ),
    "trn.fp8_double_row_gemm": SubgraphSpec(
        family="trn.fp8_double_row_gemm",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn2-fp8-double-row/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn2-fp8-double-row/v1"),
    ),
    "trn.add_rmsnorm_gemm": SubgraphSpec(
        family="trn.add_rmsnorm_gemm",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-add-rmsnorm-matmul/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "eps_num", "eps_den", "has_residual_add", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-add-rmsnorm-matmul/v1"),
    ),
    "trn.bmm_softmax": SubgraphSpec(
        family="trn.bmm_softmax",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-bmm-softmax/v1",
        allowed_params=frozenset({"variant", "batch", "m", "n", "k", "scale_num", "scale_den", "out_dtype", "symbol", "version", "sbuf_ssa_unpin", "roofline_v2"}),
        infer_defaults=_make_trn_nki_infer("trn1-bmm-softmax/v1"),
    ),
    "trn.transpose_matmul": SubgraphSpec(
        family="trn.transpose_matmul",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-transpose-matmul/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-transpose-matmul/v1"),
    ),
    "trn.bmm": SubgraphSpec(
        family="trn.bmm",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-bmm/v1",
        allowed_params=frozenset({"variant", "batch", "m", "n", "k", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-bmm/v1"),
    ),
    "trn.rmsnorm_matmul": SubgraphSpec(
        family="trn.rmsnorm_matmul",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-rmsnorm-matmul/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "eps_num", "eps_den", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-rmsnorm-matmul/v1"),
    ),
    "trn.matmul_add_rmsnorm": SubgraphSpec(
        family="trn.matmul_add_rmsnorm",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-matmul-add-rmsnorm/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "eps_num", "eps_den", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-matmul-add-rmsnorm/v1"),
    ),
    "trn.swiglu": SubgraphSpec(
        family="trn.swiglu",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-swiglu/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "out_dtype", "symbol", "version", "sbuf_ssa_unpin", "roofline_v2"}),
        infer_defaults=_make_trn_nki_infer("trn1-swiglu/v1"),
    ),
    "trn.lora": SubgraphSpec(
        family="trn.lora",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-lora/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "rank", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-lora/v1"),
    ),
    "trn.gqa_causal_sdpa": SubgraphSpec(
        family="trn.gqa_causal_sdpa",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-gqa-causal-sdpa/v1",
        allowed_params=frozenset({"variant", "batch", "m", "n", "k", "n_q_heads", "n_kv_heads", "kv_w", "causal", "scale_num", "scale_den", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-gqa-causal-sdpa/v1"),
    ),
    "trn.silu": SubgraphSpec(
        family="trn.silu",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-silu/v1",
        allowed_params=frozenset({"variant", "m", "n", "out_dtype", "symbol", "version", "sbuf_ssa_unpin"}),
        infer_defaults=_make_trn_nki_infer("trn1-silu/v1"),
    ),
    "trn.rope": SubgraphSpec(
        family="trn.rope",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-rope/v1",
        allowed_params=frozenset({"variant", "m", "n", "out_dtype", "symbol", "version", "sbuf_ssa_unpin", "roofline_v2"}),
        infer_defaults=_make_trn_nki_infer("trn1-rope/v1"),
    ),
    "trn.adamw": SubgraphSpec(
        family="trn.adamw",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-adamw/v1",
        allowed_params=frozenset({"variant", "m", "n", "eps_num", "eps_den", "out_dtype", "symbol", "version", "sbuf_ssa_unpin", "roofline_v2"}),
        infer_defaults=_make_trn_nki_infer("trn1-adamw/v1"),
    ),
    "trn.mamba_scan": SubgraphSpec(
        family="trn.mamba_scan",
        variants=("nki_beta2",),
        stage_arity=(1,),
        default_policy="trn1-mamba-scan/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "out_dtype", "symbol", "version", "sbuf_ssa_unpin", "roofline_v2"}),
        infer_defaults=_make_trn_nki_infer("trn1-mamba-scan/v1"),
    ),
    "tpu.bf16_gemm": SubgraphSpec(
        family="tpu.bf16_gemm",
        variants=("mosaic_mlir",),
        stage_arity=(1,),
        default_policy="tpu-bf16-matmul/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "symbol", "version"}),
        infer_defaults=_make_tpu_mosaic_infer("tpu-bf16-matmul/v1"),
    ),
    "tpu.rmsnorm": SubgraphSpec(
        family="tpu.rmsnorm",
        variants=("mosaic_mlir",),
        stage_arity=(1,),
        default_policy="tpu-rmsnorm-vpu/v1",
        allowed_params=frozenset({"variant", "m", "n", "eps_num", "eps_den", "symbol", "version"}),
        infer_defaults=_make_tpu_mosaic_infer("tpu-rmsnorm-vpu/v1"),
    ),
    "tpu.online_softmax": SubgraphSpec(
        family="tpu.online_softmax",
        variants=("mosaic_mlir",),
        stage_arity=(1,),
        default_policy="tpu-online-softmax-vpu/v1",
        allowed_params=frozenset({"variant", "m", "n", "symbol", "version"}),
        infer_defaults=_make_tpu_mosaic_infer("tpu-online-softmax-vpu/v1"),
    ),
    "tpu.fused_online_sdpa": SubgraphSpec(
        family="tpu.fused_online_sdpa",
        variants=("mosaic_mlir",),
        stage_arity=(1,),
        default_policy="tpu-fused-sdpa/v1",
        allowed_params=frozenset({"variant", "m", "n", "k", "scale_num", "scale_den", "symbol", "version"}),
        infer_defaults=_make_tpu_mosaic_infer("tpu-fused-sdpa/v1"),
    ),
}


def validate_and_resolve_subgraph(
    prog_ir: dict[str, Any],
    slice_stages: list[dict[str, Any]],
    family: str,
    params: dict[str, Any],
    *,
    contract: dict[str, Any] | None = None,
) -> tuple[str, dict[str, Any], str]:
    """Validate parameter names/arity and infer untrusted geometry defaults."""
    spec = SUBGRAPH_REGISTRY.get(family)
    if spec is None:
        raise Rejected(
            f"Unknown subgraph lowering family {family!r}",
            code="unknown_subgraph_family",
            diagnostic={"code": "unknown_subgraph_family", "family": family},
        )
    unknown = set(params) - spec.allowed_params
    if unknown:
        raise Rejected(
            f"Unsupported parameters for {family}: {sorted(unknown)}",
            code="invalid_params",
            diagnostic={
                "code": "invalid_params",
                "family": family,
                "detail": f"Unknown params {sorted(unknown)}; allowed: {sorted(spec.allowed_params)}",
            },
        )
    if len(slice_stages) not in spec.stage_arity:
        raise Rejected(
            f"{family} expects {spec.stage_arity} stages, got {len(slice_stages)}",
            code="invalid_params",
            diagnostic={
                "code": "invalid_params",
                "family": family,
                "detail": f"Expected arity in {list(spec.stage_arity)}, got {len(slice_stages)}",
            },
        )
    infer_params = dict(params)
    if family == "cta.stable_row" and contract is not None:
        infer_params["_scalar_uppers"] = {
            int(s["argument"]): int(s["upper"])
            for s in contract.get("scalars", [])
            if "argument" in s and "upper" in s
        }
    variant, resolved, eff_policy = spec.infer_defaults(prog_ir, slice_stages, infer_params)
    resolved.pop("_scalar_uppers", None)
    retired = dict(spec.retired_variants)
    if variant in retired:
        raise Rejected(
            f"Retired variant {variant!r} for {family}: {retired[variant]}",
            code="retired_variant",
            diagnostic={"code": "retired_variant", "family": family, "variant": variant,
                        "detail": retired[variant]},
        )
    if variant not in spec.variants:
        raise Rejected(
            f"Unsupported variant {variant!r} for {family}",
            code="unsupported_variant",
            diagnostic={"code": "unsupported_variant", "family": family, "variant": variant},
        )
    return variant, resolved, eff_policy


def discover_subgraphs(session: Session) -> list[SubgraphMatch]:
    """Read-only heuristic discovery of candidate multi-stage subgraphs in a Session.

    Intended strictly as an untrusted hint for external searchers / LLM agents;
    candidates must still pass `session.lower(match.stages, match.family, ...)`.
    """
    prog_ir = session._program
    stages = prog_ir["stages"]
    matches: list[SubgraphMatch] = []
    n = len(stages)

    for i in range(n - 3):
        window = stages[i:i + 4]
        if any(s.get("kind") == "native_launch" or s.get("schedule") for s in window):
            continue
        if [len(s["args"]) for s in window] != [6, 4, 5, 6]:
            continue
        qk, stats, apply, pv = (s["args"] for s in window)
        if (qk[2] == stats[0] == apply[0] and stats[1:3] == apply[1:3]
                and apply[3] == pv[0]):
            variant, inferred, _ = _infer_fused_sdpa(prog_ir, window, {})
            if inferred:
                matches.append(SubgraphMatch(tuple(s["id"] for s in window),
                                             "attention.fused_online_sdpa", variant, inferred))

    for i in range(n - 5):
        window = stages[i:i + 6]
        if any(s.get('kind') == 'native_launch' or s.get('schedule') for s in window):
            continue
        if [len(s['args']) for s in window] != [6, 3, 3, 4, 3, 6]:
            continue
        qk, mask, scale, fill, softmax, pv = (s['args'] for s in window)
        if qk[2] == scale[0] and scale[1] == fill[0] and mask[1] == fill[1] and fill[2] == softmax[0] and softmax[1] == pv[0]:
            variant, inferred, _ = _infer_fused_sdpa(prog_ir, window, {})
            if 'scale_word' in inferred:
                matches.append(SubgraphMatch(tuple(s['id'] for s in window), 'attention.fused_online_sdpa', variant, inferred))

    # 1. Look for 5-stage stable_row softmax tail: cmpf+select -> cmpf+select -> exp+addf -> addf -> divf
    for i in range(n - 4):
        window = stages[i : i + 5]
        if any(s.get("kind") == "native_launch" or s.get("schedule") for s in window):
            continue
        ops = [_stage_ops_names(prog_ir, s) for s in window]
        if (
            "arith.cmpf" in ops[0]
            and "arith.cmpf" in ops[1]
            and "math.exp" in ops[2]
            and "arith.addf" in ops[3]
            and "arith.divf" in ops[4]
        ):
            variant, inferred, _ = _infer_stable_row(prog_ir, window, {})
            matches.append(
                SubgraphMatch(
                    stages=tuple(s["id"] for s in window),
                    family="cta.stable_row",
                    variant=variant,
                    inferred_params=inferred,
                )
            )

    # 2. Look for 2- or 3-stage three-pass softmax / LSE for attention.online_softmax (row mode)
    for k in (3, 2):
        for i in range(n - k + 1):
            window = stages[i : i + k]
            if any(s.get("kind") == "native_launch" or s.get("schedule") for s in window):
                continue
            ops = [_stage_ops_names(prog_ir, s) for s in window]
            if (
                "arith.cmpf" in ops[0]
                and "math.exp" in ops[1]
                and ("math.log" in ops[1] if k == 2 else "arith.divf" in ops[2] or "math.log" in ops[2])
            ):
                variant, inferred, _ = _infer_online_softmax(prog_ir, window, {"mode": "row"})
                matches.append(
                    SubgraphMatch(
                        stages=tuple(s["id"] for s in window),
                        family="attention.online_softmax",
                        variant=variant,
                        inferred_params=inferred,
                    )
                )

    # 3. Look for single-stage GEMM candidates for contraction.strided_leaf (direct_rne)
    for i in range(n):
        st = stages[i]
        if st.get("kind") == "native_launch" or st.get("schedule"):
            continue
        norm = prog_ir["symbols"].get(st["symbol"])
        if norm is not None and _max_loop_depth(norm["body"]) == 3 and "math.fma" in _stage_ops_names(prog_ir, st):
            matches.append(
                SubgraphMatch(
                    stages=(st["id"],),
                    family="contraction.strided_leaf",
                    variant="direct_rne",
                    inferred_params={"grid": 132},
                )
            )

    return matches
