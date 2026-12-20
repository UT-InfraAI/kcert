"""AST intake, fusion precondition checking, and ShardedPipelineProgram builder.

Analyzes PyTorch distributed source code (including ParallelKernelBench programs)
using Python's ``ast`` module and classifies each program into KCert's Dual-Path
Architecture:

- **Path A (Static Certified Pipeline & Fusion)**:
  - ``path_a_fused``: Straight-line tensor pipeline matching a strictly verified
    KCert fused multi-GPU kernel precondition (``FsFusedGemmRS``,
    ``FsFusedAllGatherGemm``, ``FsFusedGemmAllReduceRMSNorm``,
    ``FsFusedReduceScatterRMSNorm``).
  - ``path_a_collective``: Straight-line static tensor collective pipeline with no
    dynamic loops/branches around collectives, no autograd, no non-WORLD
    subgroups, no variable split sizes, and no host-object collectives.
- **Path B (Dynamic Drop-In Certified Collective Backend)**:
  - ``path_b_dynamic_collective``: Programs with dynamic loops, rank branches,
    ``autograd.Function`` / ``torch.distributed.nn.functional``, ``P2POp`` /
    ``batch_isend_irecv``, ``async_op=True``, subgroups, or dynamic split sizes,
    served by ``kcert.distributed``.
- **Host-Object / Unsupported**:
  - ``host_object_or_unsupported``: Programs using Python host-object collectives
    (e.g., ``all_gather_object``) or containing no recognized distributed calls.
    (Note: Path B still accelerates tensor collectives in mixed programs while
    accounting for host-object fallbacks transparently.)
"""
from __future__ import annotations

import ast
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Sequence


SCHEMA = "kcert.sharded-pipeline/v1"

# Tensor-level torch.distributed collective APIs supported by KCert.
TENSOR_COLLECTIVE_APIS = frozenset(
    {
        "all_reduce",
        "all_gather_into_tensor",
        "all_gather",
        "reduce_scatter_tensor",
        "reduce_scatter",
        "all_to_all_single",
        "all_to_all",
        "broadcast",
        "reduce",
        "scatter",
        "gather",
        "batch_isend_irecv",
        "isend",
        "irecv",
        "send",
        "recv",
    }
)

HOST_OBJECT_COLLECTIVE_APIS = frozenset(
    {
        "all_gather_object",
        "broadcast_object_list",
        "gather_object",
        "scatter_object_list",
        "send_object_list",
        "recv_object_list",
    }
)

P2P_APIS = frozenset({"batch_isend_irecv", "isend", "irecv", "send", "recv"})

MATMUL_APIS = frozenset({"matmul", "mm", "linear"})


@dataclass(frozen=True)
class CollectiveCallInfo:
    """Single ``torch.distributed`` (or ``distributed.nn.functional``) call site."""

    api: str
    qualified_name: str
    line: int
    is_nn_functional: bool = False
    is_host_object: bool = False
    reduce_op: str | None = None
    async_op: bool = False
    in_loop: bool = False
    in_branch: bool = False
    uses_subgroup: bool = False
    variable_splits: bool = False
    output_var: str | None = None
    input_var: str | None = None
    assigned_var: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class FusionMatch:
    """A strictly precondition-checked Path A fused multi-GPU stage match."""

    kind: str
    stages: tuple[str, ...]
    lines: tuple[int, ...]
    params: dict[str, Any] = field(default_factory=dict)
    reason: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "stages": list(self.stages),
            "lines": list(self.lines),
            "params": dict(self.params),
            "reason": self.reason,
        }


@dataclass(frozen=True)
class FusionRefusal:
    """Diagnostic record explaining why a candidate fusion was strictly refused."""

    candidate_kind: str
    line: int
    reason: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class ShardedStageSpec:
    """Single stage in a ``ShardedPipelineProgram``."""

    id: str
    kind: str  # "compute", "collective", or "fused"
    op: str
    line: int
    params: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "kind": self.kind,
            "op": self.op,
            "line": self.line,
            "params": dict(self.params),
        }


@dataclass(frozen=True)
class ShardedPipelineProgram:
    """Structured multi-GPU pipeline IR produced by AST intake."""

    name: str
    classification: str
    stages: tuple[ShardedStageSpec, ...]
    collectives: tuple[CollectiveCallInfo, ...]
    fusions: tuple[FusionMatch, ...]
    fusion_refusals: tuple[FusionRefusal, ...]
    dynamic_reasons: tuple[str, ...]
    host_object_calls: tuple[str, ...]
    uses_autograd: bool = False
    uses_subgroups: bool = False
    uses_async_op: bool = False
    uses_p2p: bool = False
    uses_nn_functional: bool = False
    unfused_stages: tuple[ShardedStageSpec, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": SCHEMA,
            "name": self.name,
            "classification": self.classification,
            "stages": [s.to_dict() for s in self.stages],
            "unfused_stages": [s.to_dict() for s in self.unfused_stages],
            "collectives": [c.to_dict() for c in self.collectives],
            "fusions": [f.to_dict() for f in self.fusions],
            "fusion_refusals": [r.to_dict() for r in self.fusion_refusals],
            "dynamic_reasons": list(self.dynamic_reasons),
            "host_object_calls": list(self.host_object_calls),
            "uses_autograd": self.uses_autograd,
            "uses_subgroups": self.uses_subgroups,
            "uses_async_op": self.uses_async_op,
            "uses_p2p": self.uses_p2p,
            "uses_nn_functional": self.uses_nn_functional,
        }


# ---------------------------------------------------------------------------
# AST helper utilities
# ---------------------------------------------------------------------------


def _dotted_name(node: ast.AST) -> str | None:
    """Reconstruct dotted attribute chain like ``dist.all_reduce`` or ``torch.matmul``."""
    parts: list[str] = []
    cur: ast.AST = node
    while isinstance(cur, ast.Attribute):
        parts.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name):
        parts.append(cur.id)
        return ".".join(reversed(parts))
    return None


def _extract_var_name(node: ast.AST | None) -> str | None:
    """Best-effort extract base variable name through benign wrappers like ``.contiguous()``."""
    if node is None:
        return None
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
        if node.func.attr in ("contiguous", "clone", "detach", "float", "to", "view", "reshape"):
            return _extract_var_name(node.func.value)
    return None


def _const_int(node: ast.AST | None) -> int | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
        return int(node.value)
    if (
        isinstance(node, ast.UnaryOp)
        and isinstance(node.op, ast.USub)
        and isinstance(node.operand, ast.Constant)
        and isinstance(node.operand.value, int)
    ):
        return -int(node.operand.value)
    return None


def _const_bool(node: ast.AST | None) -> bool | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, bool):
        return bool(node.value)
    return None


def _kwarg(call: ast.Call, name: str) -> ast.AST | None:
    for kw in call.keywords:
        if kw.arg == name:
            return kw.value
    return None


def _extract_reduce_op(call: ast.Call, api: str) -> str | None:
    op_node = _kwarg(call, "op")
    if op_node is None:
        # Positional op indices in torch.distributed:
        # all_reduce(tensor, op=SUM), reduce_scatter_tensor(out, in, op=SUM),
        # reduce_scatter(out, in_list, op=SUM), reduce(tensor, dst, op=SUM)
        pos_idx = {
            "all_reduce": 1,
            "reduce_scatter_tensor": 2,
            "reduce_scatter": 2,
            "reduce": 2,
        }.get(api)
        if pos_idx is not None and len(call.args) > pos_idx:
            op_node = call.args[pos_idx]
    if op_node is None:
        if api in ("all_reduce", "reduce_scatter_tensor", "reduce_scatter", "reduce"):
            return "SUM"  # PyTorch default ReduceOp
        return None
    dotted = _dotted_name(op_node)
    if dotted:
        tail = dotted.rsplit(".", 1)[-1].upper()
        if tail in ("SUM", "AVG", "PRODUCT", "MIN", "MAX", "BAND", "BOR", "BXOR", "PREMUL_SUM"):
            return tail
    return "DYNAMIC"


def _collect_import_aliases(tree: ast.AST) -> tuple[set[str], set[str], set[str], set[str]]:
    """Return ``(dist_aliases, dist_nn_aliases, torch_aliases, direct_dist_imports)``."""
    dist_aliases: set[str] = {"dist", "torch.distributed"}
    dist_nn_aliases: set[str] = {"torch.distributed.nn.functional", "dist.nn.functional"}
    torch_aliases: set[str] = {"torch"}
    direct_dist_imports: set[str] = set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                asname = alias.asname or alias.name
                if alias.name == "torch":
                    torch_aliases.add(asname)
                elif alias.name == "torch.distributed":
                    dist_aliases.add(asname)
                elif alias.name == "torch.distributed.nn.functional":
                    dist_nn_aliases.add(asname)
                elif alias.name == "torch.distributed.nn":
                    dist_nn_aliases.add(f"{asname}.functional")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            for alias in node.names:
                asname = alias.asname or alias.name
                if mod == "torch" and alias.name == "distributed":
                    dist_aliases.add(asname)
                elif mod == "torch.distributed":
                    if alias.name == "nn":
                        dist_nn_aliases.add(f"{asname}.functional")
                    elif alias.name in TENSOR_COLLECTIVE_APIS or alias.name in HOST_OBJECT_COLLECTIVE_APIS:
                        direct_dist_imports.add(asname)
                elif mod == "torch.distributed.nn" and alias.name == "functional":
                    dist_nn_aliases.add(asname)
                elif mod == "torch.distributed.nn.functional":
                    direct_dist_imports.add(asname)
    return dist_aliases, dist_nn_aliases, torch_aliases, direct_dist_imports


def _classify_dist_call(
    call: ast.Call,
    dist_aliases: set[str],
    dist_nn_aliases: set[str],
    direct_dist_imports: set[str],
) -> tuple[str | None, str | None, bool, bool]:
    """Return ``(api, qualified_name, is_nn_functional, is_host_object)`` if call is a dist collective."""
    dotted = _dotted_name(call.func)
    if dotted is None:
        return None, None, False, False

    if dotted in direct_dist_imports:
        is_host = dotted in HOST_OBJECT_COLLECTIVE_APIS
        return dotted, dotted, False, is_host

    for prefix in dist_nn_aliases:
        if dotted.startswith(prefix + "."):
            api = dotted[len(prefix) + 1 :]
            if api in TENSOR_COLLECTIVE_APIS:
                return api, dotted, True, False

    for prefix in dist_aliases:
        if dotted.startswith(prefix + "."):
            api = dotted[len(prefix) + 1 :]
            if api in TENSOR_COLLECTIVE_APIS:
                return api, dotted, False, False
            if api in HOST_OBJECT_COLLECTIVE_APIS:
                return api, dotted, False, True

    return None, None, False, False


def _is_matmul_expr(expr: ast.AST, torch_aliases: set[str]) -> tuple[bool, ast.AST | None, ast.AST | None]:
    """Check if ``expr`` is 2D ``torch.matmul(A, B)``, ``torch.mm(A, B)``, ``A @ B``, or ``A.matmul(B)``.

    Explicitly excludes 3D batched ``torch.bmm`` / ``.bmm()`` from 2D fused GEMM matches.
    """
    if isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.MatMult):
        return True, expr.left, expr.right
    if isinstance(expr, ast.Call):
        dotted = _dotted_name(expr.func)
        if dotted:
            for t in torch_aliases:
                if dotted in (f"{t}.matmul", f"{t}.mm"):
                    lhs = expr.args[0] if len(expr.args) >= 1 else None
                    rhs = expr.args[1] if len(expr.args) >= 2 else None
                    return True, lhs, rhs
        if isinstance(expr.func, ast.Attribute) and expr.func.attr in ("matmul", "mm"):
            rhs = expr.args[0] if len(expr.args) >= 1 else None
            return True, expr.func.value, rhs
    return False, None, None


def _base_name_of_target(node: ast.AST) -> str | None:
    cur = node
    while isinstance(cur, (ast.Subscript, ast.Attribute)):
        cur = cur.value
    if isinstance(cur, ast.Name):
        return cur.id
    return None


def _stmt_mutated_vars(stmt: ast.stmt) -> list[tuple[str, str]]:
    """Return ``(var_name, mutation_kind)`` for in-place mutations inside ``stmt``."""
    mutated: list[tuple[str, str]] = []
    if isinstance(stmt, ast.AugAssign):
        base = _base_name_of_target(stmt.target)
        if base:
            mutated.append((base, f"aug_assign:{type(stmt.op).__name__}"))
    elif isinstance(stmt, ast.Assign):
        for tgt in stmt.targets:
            if isinstance(tgt, (ast.Subscript, ast.Attribute)):
                base = _base_name_of_target(tgt)
                if base:
                    mutated.append((base, "subscript_or_attr_assign"))

    for node in ast.walk(stmt):
        if isinstance(node, ast.Call):
            if (
                isinstance(node.func, ast.Attribute)
                and node.func.attr.endswith("_")
                and not node.func.attr.startswith("__")
            ):
                base = _extract_var_name(node.func.value)
                if base:
                    mutated.append((base, node.func.attr))
            out_kw = _kwarg(node, "out")
            if out_kw is not None:
                out_v = _extract_var_name(out_kw)
                if out_v:
                    mutated.append((out_v, "out_kwarg"))
    return mutated


def _is_cat_call(expr: ast.AST, torch_aliases: set[str]) -> tuple[bool, str | None, int | None]:
    """Check if ``expr`` is ``torch.cat(tensors, dim=D)``. Returns ``(matched, list_var, dim)``."""
    if not isinstance(expr, ast.Call):
        return False, None, None
    dotted = _dotted_name(expr.func)
    if not dotted:
        return False, None, None
    if not any(dotted in (f"{t}.cat", f"{t}.concat", f"{t}.concatenate") for t in torch_aliases):
        return False, None, None
    list_var = _extract_var_name(expr.args[0]) if expr.args else None
    dim_node = _kwarg(expr, "dim")
    if dim_node is None and len(expr.args) >= 2:
        dim_node = expr.args[1]
    dim_val = 0 if dim_node is None else _const_int(dim_node)
    return True, list_var, dim_val


def _expr_has_transpose(expr: ast.AST) -> bool:
    """Return True if ``expr`` contains ``.transpose(...)``, ``.t()``, ``.T``, or ``.mT``."""
    for sub in ast.walk(expr):
        if isinstance(sub, ast.Attribute) and sub.attr in ("transpose", "t", "T", "mT", "permute"):
            return True
    return False


def _expr_references_var(expr: ast.AST, var_name: str) -> bool:
    for sub in ast.walk(expr):
        if isinstance(sub, ast.Name) and sub.id == var_name:
            return True
    return False


def _stmt_assigns_target(stmt: ast.stmt) -> tuple[str | None, ast.AST | None]:
    if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
        return stmt.targets[0].id, stmt.value
    if isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
        return stmt.target.id, stmt.value
    return None, None


def _detect_world_size_vars(stmts: Sequence[ast.stmt], dist_aliases: set[str]) -> set[str]:
    ws_vars: set[str] = {"world_size", "ws"}
    for node in ast.walk(ast.Module(body=list(stmts), type_ignores=[])):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if isinstance(node.value, ast.Call):
                dotted = _dotted_name(node.value.func)
                if dotted and any(dotted == f"{a}.get_world_size" for a in dist_aliases):
                    ws_vars.add(node.targets[0].id)
    return ws_vars


def _is_div_by_world_size(stmt: ast.stmt, var_aliases: set[str], ws_vars: set[str]) -> tuple[bool, str | None]:
    """Detect ``x.div_(world_size)``, ``x /= world_size``, or ``y = x / world_size``."""
    # In-place x.div_(ws)
    if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
        call = stmt.value
        if isinstance(call.func, ast.Attribute) and call.func.attr == "div_":
            base = _extract_var_name(call.func.value)
            if base in var_aliases and call.args and _extract_var_name(call.args[0]) in ws_vars:
                return True, base
    # AugAssign: x /= ws
    if isinstance(stmt, ast.AugAssign) and isinstance(stmt.op, ast.Div):
        if isinstance(stmt.target, ast.Name) and stmt.target.id in var_aliases:
            if _extract_var_name(stmt.value) in ws_vars:
                return True, stmt.target.id
    # Assign: y = x / ws or y = x.div(ws)
    target, val = _stmt_assigns_target(stmt)
    if target is not None and val is not None:
        if isinstance(val, ast.BinOp) and isinstance(val.op, ast.Div):
            if _extract_var_name(val.left) in var_aliases and _extract_var_name(val.right) in ws_vars:
                return True, target
        if isinstance(val, ast.Call) and isinstance(val.func, ast.Attribute) and val.func.attr in ("div", "div_"):
            if _extract_var_name(val.func.value) in var_aliases and val.args:
                if _extract_var_name(val.args[0]) in ws_vars:
                    return True, target
    return False, None


def _block_has_rmsnorm_on(
    stmts: Sequence[ast.stmt],
    start_idx: int,
    seed_vars: set[str],
    torch_aliases: set[str],
    ws_vars: set[str],
) -> tuple[bool, int | None, bool]:
    """Scan subsequent straight-line statements for RMSNorm consuming ``seed_vars``.

    Returns ``(matched, rmsnorm_line, inv_w_scale)`` where ``inv_w_scale`` is True
    when the input was divided by ``world_size`` prior to RMSNorm (as in PKB #45).
    """
    aliases = set(seed_vars)
    inv_w_scale = False
    saw_sq_mean = False
    saw_rsqrt = False
    rms_line: int | None = None

    for stmt in stmts[start_idx:]:
        div_hit, new_alias = _is_div_by_world_size(stmt, aliases, ws_vars)
        if div_hit:
            inv_w_scale = True
            if new_alias:
                aliases.add(new_alias)
            continue

        # Reject intervening in-place mutations (e.g., x.add_(bias), x.relu_(), x += r) on aliases
        if not saw_sq_mean:
            for mvar, _mreason in _stmt_mutated_vars(stmt):
                if mvar in aliases:
                    return False, None, inv_w_scale

        target, val = _stmt_assigns_target(stmt)
        if target is not None and val is not None:
            # Track simple view / reshape / float / clone aliases of seed_vars
            if _extract_var_name(val) in aliases:
                aliases.add(target)

        # Look for rmsnorm ingredients referencing aliases (or variables derived from them)
        exprs = list(ast.walk(stmt))
        refs_alias = any(isinstance(n, ast.Name) and n.id in aliases for n in exprs)

        # Check F.rms_norm(...) or torch.nn.functional.rms_norm(...)
        for n in exprs:
            if isinstance(n, ast.Call):
                dotted = _dotted_name(n.func) or ""
                if dotted.endswith(".rms_norm") and refs_alias:
                    return True, getattr(stmt, "lineno", None), inv_w_scale

        # Check manual RMSNorm: pow(2)/square + mean + rsqrt
        has_pow2 = any(
            (
                isinstance(n, ast.Call)
                and isinstance(n.func, ast.Attribute)
                and n.func.attr == "pow"
                and n.args
                and _const_int(n.args[0]) == 2
            )
            or (
                isinstance(n, ast.Call)
                and isinstance(n.func, ast.Attribute)
                and n.func.attr == "square"
            )
            or (
                isinstance(n, ast.BinOp)
                and isinstance(n.op, ast.Pow)
                and _const_int(n.right) == 2
            )
            for n in exprs
        )
        has_mean = any(
            isinstance(n, ast.Call)
            and isinstance(n.func, ast.Attribute)
            and n.func.attr == "mean"
            for n in exprs
        )
        has_rsqrt = any(
            isinstance(n, ast.Call)
            and (
                (isinstance(n.func, ast.Attribute) and n.func.attr == "rsqrt")
                or any(_dotted_name(n.func) == f"{t}.rsqrt" for t in torch_aliases)
            )
            for n in exprs
        )

        # If target overwrites an alias with a non-RMSNorm, non-benign op (e.g. x = x + bias),
        # invalidate that alias so we do not fuse across intervening math ops.
        if (
            not saw_sq_mean
            and target is not None
            and target in aliases
            and val is not None
            and _extract_var_name(val) not in aliases
            and not (has_pow2 and has_mean)
            and not has_rsqrt
        ):
            aliases.discard(target)
            if not aliases:
                return False, None, inv_w_scale
            continue

        if refs_alias and has_pow2 and has_mean:
            saw_sq_mean = True
            if target:
                aliases.add(target)
        if has_rsqrt and (refs_alias or saw_sq_mean):
            saw_rsqrt = True
            rms_line = getattr(stmt, "lineno", None)
            if target:
                aliases.add(target)
        if saw_sq_mean and saw_rsqrt:
            return True, rms_line, inv_w_scale

    return False, None, inv_w_scale


# ---------------------------------------------------------------------------
# Main AST analyzer & ShardedPipelineProgram builder
# ---------------------------------------------------------------------------


class _DistVisitor(ast.NodeVisitor):
    """Collect all distributed calls and dynamic control-flow features."""

    def __init__(
        self,
        dist_aliases: set[str],
        dist_nn_aliases: set[str],
        direct_dist_imports: set[str],
    ) -> None:
        self.dist_aliases = dist_aliases
        self.dist_nn_aliases = dist_nn_aliases
        self.direct_dist_imports = direct_dist_imports
        self.loop_depth = 0
        self.branch_depth = 0
        self.collectives: list[CollectiveCallInfo] = []
        self.uses_autograd = False
        self.uses_subgroups = False
        self.uses_p2p = False
        self.uses_async_op = False
        self.uses_nn_functional = False
        self.host_object_calls: list[str] = []

    def visit_ClassDef(self, node: ast.ClassDef) -> None:
        for base in node.bases:
            bname = _dotted_name(base) or ""
            if bname.endswith("Function") or "autograd" in bname:
                self.uses_autograd = True
        self.generic_visit(node)

    def visit_For(self, node: ast.For) -> None:
        self.loop_depth += 1
        self.generic_visit(node)
        self.loop_depth -= 1

    def visit_While(self, node: ast.While) -> None:
        self.loop_depth += 1
        self.generic_visit(node)
        self.loop_depth -= 1

    def visit_If(self, node: ast.If) -> None:
        self.branch_depth += 1
        self.generic_visit(node)
        self.branch_depth -= 1

    def visit_Assign(self, node: ast.Assign) -> None:
        assigned = (
            node.targets[0].id
            if len(node.targets) == 1 and isinstance(node.targets[0], ast.Name)
            else None
        )
        if isinstance(node.value, ast.Call):
            self._handle_call(node.value, assigned_var=assigned)
            # Visit arguments/nested calls without re-recording the top call
            for arg in node.value.args:
                self.visit(arg)
            for kw in node.value.keywords:
                self.visit(kw.value)
            return
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> None:
        self._handle_call(node, assigned_var=None)
        self.generic_visit(node)

    def _handle_call(self, node: ast.Call, *, assigned_var: str | None) -> None:
        dotted = _dotted_name(node.func) or ""

        # Detect subgroup creation / usage
        if any(
            dotted.endswith(s)
            for s in (".new_group", ".new_subgroups", ".new_subgroups_by_enumeration")
        ):
            self.uses_subgroups = True
        if dotted.endswith(".P2POp"):
            self.uses_p2p = True

        api, qual, is_nn, is_host = _classify_dist_call(
            node, self.dist_aliases, self.dist_nn_aliases, self.direct_dist_imports
        )
        if api is None or qual is None:
            return

        if is_host:
            self.host_object_calls.append(f"{api}@L{node.lineno}")
        if is_nn:
            self.uses_nn_functional = True
            self.uses_autograd = True
        if api in P2P_APIS:
            self.uses_p2p = True

        async_node = _kwarg(node, "async_op")
        async_val = _const_bool(async_node) is True or (
            async_node is not None and _const_bool(async_node) is not False
        )
        if async_val:
            self.uses_async_op = True

        group_node = _kwarg(node, "group")
        uses_subgroup = group_node is not None and not (
            isinstance(group_node, ast.Constant) and group_node.value is None
        )
        if uses_subgroup:
            self.uses_subgroups = True

        variable_splits = False
        if api == "all_to_all_single":
            in_sp = _kwarg(node, "input_split_sizes") or (node.args[3] if len(node.args) >= 4 else None)
            out_sp = _kwarg(node, "output_split_sizes") or (node.args[2] if len(node.args) >= 3 else None)
            if (in_sp is not None and not (isinstance(in_sp, ast.Constant) and in_sp.value is None)) or (
                out_sp is not None and not (isinstance(out_sp, ast.Constant) and out_sp.value is None)
            ):
                variable_splits = True

        reduce_op = _extract_reduce_op(node, api)

        # Extract output/input variable names per torch.distributed signature
        out_var: str | None = None
        in_var: str | None = None
        if api in ("all_reduce", "broadcast", "reduce"):
            out_var = _extract_var_name(node.args[0]) if node.args else None
            in_var = out_var
        elif api in ("all_gather_into_tensor", "all_gather", "reduce_scatter_tensor", "reduce_scatter", "all_to_all_single", "all_to_all"):
            out_var = _extract_var_name(node.args[0]) if len(node.args) >= 1 else None
            in_var = _extract_var_name(node.args[1]) if len(node.args) >= 2 else None
        elif api == "scatter":
            out_var = _extract_var_name(node.args[0]) if len(node.args) >= 1 else None
            in_var = _extract_var_name(_kwarg(node, "scatter_list") or (node.args[1] if len(node.args) >= 2 else None))
        elif api == "gather":
            in_var = _extract_var_name(node.args[0]) if len(node.args) >= 1 else None
            out_var = _extract_var_name(_kwarg(node, "gather_list") or (node.args[1] if len(node.args) >= 2 else None))

        self.collectives.append(
            CollectiveCallInfo(
                api=api,
                qualified_name=qual,
                line=int(node.lineno),
                is_nn_functional=is_nn,
                is_host_object=is_host,
                reduce_op=reduce_op,
                async_op=async_val,
                in_loop=self.loop_depth > 0,
                in_branch=self.branch_depth > 0,
                uses_subgroup=uses_subgroup,
                variable_splits=variable_splits,
                output_var=out_var,
                input_var=in_var,
                assigned_var=assigned_var,
            )
        )


def _analyze_function_fusions(
    stmts: Sequence[ast.stmt],
    dist_aliases: set[str],
    dist_nn_aliases: set[str],
    torch_aliases: set[str],
    direct_dist_imports: set[str],
) -> tuple[list[FusionMatch], list[FusionRefusal]]:
    """Strictly check Path A fusion preconditions on a straight-line statement block."""
    fusions: list[FusionMatch] = []
    refusals: list[FusionRefusal] = []
    ws_vars = _detect_world_size_vars(stmts, dist_aliases)

    # Dataflow tracking within this function body
    # var -> ("matmul", line, lhs_var, rhs_var)
    matmul_vars: dict[str, tuple[int, str | None, str | None]] = {}
    # var -> ("clone", origin_var)
    clone_of: dict[str, str] = {}
    # var -> ("transposed", origin_var)
    transposed_vars: set[str] = set()
    # var -> ("all_gather_list", line, in_var)
    allgather_list_vars: dict[str, tuple[int, str | None]] = {}
    # var -> ("all_gather_tensor", line, in_var, cat_dim, transposed_input)
    allgather_tensor_vars: dict[str, tuple[int, str | None, int | None, bool]] = {}
    # var -> ("all_reduce_sum", line, from_matmul_line_or_none)
    allreduce_sum_vars: dict[str, tuple[int, int | None]] = {}
    # var -> (line, reason) when invalidated by intervening mutation / reassignment
    invalidated_matmul_vars: dict[str, tuple[int, str]] = {}
    invalidated_ag_vars: dict[str, tuple[int, str]] = {}

    def _resolve_origin(name: str | None) -> str | None:
        cur = name
        seen: set[str] = set()
        while cur is not None and cur in clone_of and cur not in seen:
            seen.add(cur)
            cur = clone_of[cur]
        return cur

    def _invalidate_var(v: str, reason: str, line: int) -> None:
        orig = _resolve_origin(v)
        affected = {v}
        if orig:
            affected.add(orig)
        for alias_name in list(clone_of.keys()):
            if _resolve_origin(alias_name) in affected:
                affected.add(alias_name)
        for a in affected:
            if a in matmul_vars:
                matmul_vars.pop(a, None)
                invalidated_matmul_vars[a] = (line, reason)
            if a in allgather_tensor_vars:
                allgather_tensor_vars.pop(a, None)
                invalidated_ag_vars[a] = (line, reason)
            if a in allgather_list_vars:
                allgather_list_vars.pop(a, None)
                invalidated_ag_vars[a] = (line, reason)

    for idx, stmt in enumerate(stmts):
        target, val = _stmt_assigns_target(stmt)

        # 0. Invalidate tracked intermediate tensors on intervening in-place mutations
        #    (e.g., C.add_(bias), C.relu_(), C += bias, C[0] = 0, torch.add(..., out=C))
        for mvar, mreason in _stmt_mutated_vars(stmt):
            _invalidate_var(mvar, mreason, int(stmt.lineno))

        # 1. Track transpose assignments (e.g., #11 A_local_t = A_local.transpose(0, 1).contiguous())
        is_benign_alias = False
        if target is not None and val is not None:
            if _expr_has_transpose(val):
                transposed_vars.add(target)
                _invalidate_var(target, "transposed", int(stmt.lineno))
            elif (
                isinstance(val, ast.Call)
                and isinstance(val.func, ast.Attribute)
                and val.func.attr in ("clone", "contiguous", "reshape", "view", "detach")
            ):
                src = _extract_var_name(val.func.value)
                if src:
                    is_benign_alias = True
                    clone_of[target] = src
                    if src in transposed_vars:
                        transposed_vars.add(target)

        # 2. Track torch.cat(all_gathered, dim=D)
        matched_cat = False
        if target is not None and val is not None:
            is_cat, list_var, cat_dim = _is_cat_call(val, torch_aliases)
            if is_cat and list_var in allgather_list_vars:
                matched_cat = True
                ag_line, in_var = allgather_list_vars[list_var]
                allgather_tensor_vars[target] = (
                    ag_line,
                    in_var,
                    cat_dim,
                    bool(in_var in transposed_vars),
                )
                invalidated_ag_vars.pop(target, None)

        # 3. Track matmul expressions (in Assign or Return)
        check_expr: ast.AST | None = None
        if target is not None and val is not None:
            check_expr = val
        elif isinstance(stmt, ast.Return) and stmt.value is not None:
            check_expr = stmt.value

        matched_top_mm = False
        if check_expr is not None:
            mm_candidates: list[tuple[ast.AST, ast.AST | None, ast.AST | None, bool]] = []
            is_top_mm, lhs_node, rhs_node = _is_matmul_expr(check_expr, torch_aliases)
            if is_top_mm:
                matched_top_mm = True
                mm_candidates.append((check_expr, lhs_node, rhs_node, True))
            else:
                # Also inspect nested matmuls (e.g., F.silu(torch.matmul(x_full, W1)))
                for sub in ast.walk(check_expr):
                    if sub is check_expr:
                        continue
                    is_sub_mm, sub_lhs, sub_rhs = _is_matmul_expr(sub, torch_aliases)
                    if is_sub_mm:
                        mm_candidates.append((sub, sub_lhs, sub_rhs, False))

            for _mm_expr, lhs_node, rhs_node, is_top_level in mm_candidates:
                lhs_var = _extract_var_name(lhs_node)
                rhs_var = _extract_var_name(rhs_node)
                lhs_orig = _resolve_origin(lhs_var)
                rhs_orig = _resolve_origin(rhs_var)
                if target is not None and is_top_level:
                    matmul_vars[target] = (int(stmt.lineno), lhs_var, rhs_var)
                    invalidated_matmul_vars.pop(target, None)

                # Check FsFusedAllGatherGemm precondition!
                # Required: LHS (A) comes from all_gather along dim == 0 (row-sharded A)
                # and input was NOT transposed to disguise a K-gather!
                ag_hit_lhs = (
                    allgather_tensor_vars.get(lhs_var)
                    or (allgather_tensor_vars.get(lhs_orig) if lhs_orig else None)
                )
                ag_hit_rhs = (
                    allgather_tensor_vars.get(rhs_var)
                    or (allgather_tensor_vars.get(rhs_orig) if rhs_orig else None)
                )
                ag_inv_lhs = (
                    invalidated_ag_vars.get(lhs_var)
                    or (invalidated_ag_vars.get(lhs_orig) if lhs_orig else None)
                )
                if ag_hit_lhs is not None:
                    ag_line, _in_v, cat_dim, is_trans = ag_hit_lhs
                    if is_trans or (lhs_node is not None and _expr_has_transpose(lhs_node)):
                        refusals.append(
                            FusionRefusal(
                                candidate_kind="FsFusedAllGatherGemm",
                                line=int(stmt.lineno),
                                reason="all_gather input or LHS is transposed; refusing FsFusedAllGatherGemm",
                            )
                        )
                    elif cat_dim != 0:
                        refusals.append(
                            FusionRefusal(
                                candidate_kind="FsFusedAllGatherGemm",
                                line=int(stmt.lineno),
                                reason=(
                                    f"all_gather followed by torch.cat(..., dim={cat_dim}) gathers "
                                    f"along dim={cat_dim} != 0 (K/column gather, not M/row gather); "
                                    f"refusing FsFusedAllGatherGemm"
                                ),
                            )
                        )
                    else:
                        fusions.append(
                            FusionMatch(
                                kind="FsFusedAllGatherGemm",
                                stages=("all_gather", "matmul"),
                                lines=(ag_line, int(stmt.lineno)),
                                params={"cat_dim": 0, "kernel": "tp_allgather_gemm_tf32"},
                                reason="all_gather along dim=0 feeds LHS of matmul (M-row sharded A)",
                            )
                        )
                elif ag_inv_lhs is not None:
                    inv_line, inv_reason = ag_inv_lhs
                    refusals.append(
                        FusionRefusal(
                            candidate_kind="FsFusedAllGatherGemm",
                            line=int(stmt.lineno),
                            reason=(
                                f"intervening mutation/op ({inv_reason} at L{inv_line}) on "
                                f"all_gather output before matmul; refusing FsFusedAllGatherGemm"
                            ),
                        )
                    )
                elif ag_hit_rhs is not None:
                    ag_line, _in_v, cat_dim, is_trans = ag_hit_rhs
                    refusals.append(
                        FusionRefusal(
                            candidate_kind="FsFusedAllGatherGemm",
                            line=int(stmt.lineno),
                            reason=(
                                "all_gather output feeds RHS of matmul (transposed/K-gather pattern); "
                                "refusing FsFusedAllGatherGemm"
                            ),
                        )
                    )

        # 3b. If target was overwritten by a non-matmul, non-cat, non-benign, non-dist op
        #     (e.g., C = C + bias or C = torch.relu(C)), invalidate any tracked origin for target.
        is_dist_assign = False
        if isinstance(val, ast.Call):
            d_api, _, _, _ = _classify_dist_call(
                val, dist_aliases, dist_nn_aliases, direct_dist_imports
            )
            is_dist_assign = d_api is not None
        if (
            target is not None
            and val is not None
            and not is_benign_alias
            and not matched_cat
            and not matched_top_mm
            and not is_dist_assign
        ):
            _invalidate_var(target, "reassigned", int(stmt.lineno))

        # 4. Inspect direct collective call statements (Expr or Assign)
        call_node: ast.Call | None = None
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call):
            call_node = stmt.value
        elif isinstance(val, ast.Call):
            call_node = val

        if call_node is None:
            continue

        api, _qual, _is_nn, _is_host = _classify_dist_call(
            call_node, dist_aliases, dist_nn_aliases, direct_dist_imports
        )
        if api is None:
            continue

        reduce_op = _extract_reduce_op(call_node, api)
        out_var = _extract_var_name(call_node.args[0]) if len(call_node.args) >= 1 else None
        in_var = _extract_var_name(call_node.args[1]) if len(call_node.args) >= 2 else None

        if api == "all_gather" and out_var is not None:
            allgather_list_vars[out_var] = (int(stmt.lineno), in_var)
            invalidated_ag_vars.pop(out_var, None)

        elif api == "all_gather_into_tensor" and out_var is not None:
            # all_gather_into_tensor always concatenates along dim=0 unless input was transposed
            is_trans = bool(in_var in transposed_vars) or (
                len(call_node.args) >= 2 and _expr_has_transpose(call_node.args[1])
            )
            allgather_tensor_vars[out_var] = (int(stmt.lineno), in_var, 0, is_trans)
            invalidated_ag_vars.pop(out_var, None)

        elif api == "reduce_scatter_tensor":
            if reduce_op != "SUM":
                refusals.append(
                    FusionRefusal(
                        candidate_kind="FsFusedGemmRS",
                        line=int(stmt.lineno),
                        reason=f"reduce_scatter_tensor uses op={reduce_op} != SUM; refusing fusion",
                    )
                )
                continue

            in_orig = _resolve_origin(in_var)
            # Check FsFusedGemmRS: matmul -> reduce_scatter_tensor(SUM) directly
            mm_info = matmul_vars.get(in_var or "") or (matmul_vars.get(in_orig or "") if in_orig else None)
            mm_inv = invalidated_matmul_vars.get(in_var or "") or (
                invalidated_matmul_vars.get(in_orig or "") if in_orig else None
            )
            if mm_info is not None:
                mm_line, _lhs, _rhs = mm_info
                fusions.append(
                    FusionMatch(
                        kind="FsFusedGemmRS",
                        stages=("matmul", "reduce_scatter_tensor"),
                        lines=(mm_line, int(stmt.lineno)),
                        params={"reduce_op": "SUM", "kernel": "tp_gemm_rs_tf32_bk32"},
                        reason="direct matmul output feeds reduce_scatter_tensor(op=SUM)",
                    )
                )
            elif mm_inv is not None:
                inv_line, inv_reason = mm_inv
                refusals.append(
                    FusionRefusal(
                        candidate_kind="FsFusedGemmRS",
                        line=int(stmt.lineno),
                        reason=(
                            f"intervening mutation/op ({inv_reason} at L{inv_line}) on "
                            f"matmul output before reduce_scatter_tensor; refusing FsFusedGemmRS"
                        ),
                    )
                )

            # Check FsFusedReduceScatterRMSNorm: reduce_scatter_tensor(SUM) -> optional /W -> RMSNorm
            if out_var is not None:
                has_rms, rms_line, inv_w_scale = _block_has_rmsnorm_on(
                    stmts, idx + 1, {out_var}, torch_aliases, ws_vars
                )
                if has_rms:
                    fusions.append(
                        FusionMatch(
                            kind="FsFusedReduceScatterRMSNorm",
                            stages=("reduce_scatter_tensor", "rmsnorm"),
                            lines=(int(stmt.lineno), rms_line or int(stmt.lineno)),
                            params={
                                "reduce_op": "SUM",
                                "inv_w_scale": inv_w_scale,
                                "kernel": "reducescatter_rmsnorm",
                            },
                            reason=(
                                "reduce_scatter_tensor(op=SUM) feeds RMSNorm"
                                + (" with 1/world_size scaling" if inv_w_scale else "")
                            ),
                        )
                    )

        elif api == "all_reduce" and out_var is not None:
            if reduce_op == "SUM":
                orig = _resolve_origin(out_var)
                mm_info = matmul_vars.get(out_var) or (matmul_vars.get(orig) if orig else None)
                mm_inv = invalidated_matmul_vars.get(out_var) or (
                    invalidated_matmul_vars.get(orig) if orig else None
                )
                mm_line = mm_info[0] if mm_info is not None else None
                allreduce_sum_vars[out_var] = (int(stmt.lineno), mm_line)
                if mm_line is not None:
                    has_rms, rms_line, inv_w = _block_has_rmsnorm_on(
                        stmts, idx + 1, {out_var}, torch_aliases, ws_vars
                    )
                    if has_rms:
                        if inv_w:
                            refusals.append(
                                FusionRefusal(
                                    candidate_kind="FsFusedGemmAllReduceRMSNorm",
                                    line=int(stmt.lineno),
                                    reason=(
                                        "all_reduce output is scaled by 1/world_size (inv_w_scale=True) "
                                        "before RMSNorm; refusing FsFusedGemmAllReduceRMSNorm"
                                    ),
                                )
                            )
                        else:
                            fusions.append(
                                FusionMatch(
                                    kind="FsFusedGemmAllReduceRMSNorm",
                                    stages=("matmul", "all_reduce", "rmsnorm"),
                                    lines=(mm_line, int(stmt.lineno), rms_line or int(stmt.lineno)),
                                    params={
                                        "reduce_op": "SUM",
                                        "kernel": "tp_gemm_allreduce_rmsnorm_tf32",
                                    },
                                    reason="matmul -> all_reduce(op=SUM) -> RMSNorm straight-line fusion",
                                )
                            )
                elif mm_inv is not None:
                    has_rms, _rms_line, _inv_w = _block_has_rmsnorm_on(
                        stmts, idx + 1, {out_var}, torch_aliases, ws_vars
                    )
                    if has_rms:
                        inv_line, inv_reason = mm_inv
                        refusals.append(
                            FusionRefusal(
                                candidate_kind="FsFusedGemmAllReduceRMSNorm",
                                line=int(stmt.lineno),
                                reason=(
                                    f"intervening mutation/op ({inv_reason} at L{inv_line}) on "
                                    f"matmul output before all_reduce; refusing FsFusedGemmAllReduceRMSNorm"
                                ),
                            )
                        )

    return fusions, refusals


def analyze_source(source: str, *, name: str = "<module>") -> ShardedPipelineProgram:
    """Parse PyTorch distributed Python source and build a ``ShardedPipelineProgram``."""
    tree = ast.parse(source)
    dist_aliases, dist_nn_aliases, torch_aliases, direct_dist_imports = _collect_import_aliases(tree)

    visitor = _DistVisitor(dist_aliases, dist_nn_aliases, direct_dist_imports)
    visitor.visit(tree)

    all_fusions: list[FusionMatch] = []
    all_refusals: list[FusionRefusal] = []
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            f_matches, f_refusals = _analyze_function_fusions(
                node.body,
                dist_aliases,
                dist_nn_aliases,
                torch_aliases,
                direct_dist_imports,
            )
            all_fusions.extend(f_matches)
            all_refusals.extend(f_refusals)

    # Also check top-level script statements if any
    top_fusions, top_refusals = _analyze_function_fusions(
        tree.body,
        dist_aliases,
        dist_nn_aliases,
        torch_aliases,
        direct_dist_imports,
    )
    all_fusions.extend(top_fusions)
    all_refusals.extend(top_refusals)

    # Deduplicate matches by (kind, lines)
    seen_fusions: set[tuple[str, tuple[int, ...]]] = set()
    uniq_fusions: list[FusionMatch] = []
    for fm in all_fusions:
        key = (fm.kind, fm.lines)
        if key not in seen_fusions:
            seen_fusions.add(key)
            uniq_fusions.append(fm)

    seen_refusals: set[tuple[str, int, str]] = set()
    uniq_refusals: list[FusionRefusal] = []
    for fr in all_refusals:
        key = (fr.candidate_kind, fr.line, fr.reason)
        if key not in seen_refusals:
            seen_refusals.add(key)
            uniq_refusals.append(fr)

    # Determine dynamic reasons (which steer a program to Path B)
    dynamic_reasons: list[str] = []
    if any(c.in_loop for c in visitor.collectives):
        dynamic_reasons.append("collective_in_loop")
    if any(c.in_branch for c in visitor.collectives):
        dynamic_reasons.append("collective_in_branch")
    if visitor.uses_autograd:
        dynamic_reasons.append("autograd_or_nn_functional")
    if visitor.uses_subgroups:
        dynamic_reasons.append("non_world_subgroup")
    if visitor.uses_async_op:
        dynamic_reasons.append("async_op")
    if visitor.uses_p2p:
        dynamic_reasons.append("p2p_isend_irecv")
    if any(c.variable_splits for c in visitor.collectives):
        dynamic_reasons.append("variable_split_sizes")

    tensor_collectives = [c for c in visitor.collectives if not c.is_host_object]

    if visitor.host_object_calls:
        classification = "host_object_or_unsupported"
    elif not tensor_collectives:
        classification = "host_object_or_unsupported"
    elif uniq_fusions and not dynamic_reasons:
        classification = "path_a_fused"
    elif dynamic_reasons:
        classification = "path_b_dynamic_collective"
    else:
        classification = "path_a_collective"

    # Build ordered stages list (and unfused_stages for Rocq ShardedFusionPass)
    stages: list[ShardedStageSpec] = []
    unfused_stages: list[ShardedStageSpec] = []
    fused_lines: set[int] = set()

    if classification == "path_a_fused":
        for f_idx, fm in enumerate(uniq_fusions):
            for ln in fm.lines:
                fused_lines.add(ln)
            stages.append(
                ShardedStageSpec(
                    id=f"fused_{f_idx}_{fm.kind}",
                    kind="fused",
                    op=fm.kind,
                    line=fm.lines[0],
                    params=dict(fm.params),
                )
            )
            # Emit constituent unfused stages so ShardedSession.verify_and_fuse()
            # genuinely runs Rocq ShardedFusionPass (multigpu_core compile-pipeline).
            if fm.kind == "FsFusedGemmRS":
                unfused_stages.append(
                    ShardedStageSpec(
                        id=f"u_{f_idx}_mm",
                        kind="compute",
                        op="matmul",
                        line=fm.lines[0],
                        params={},
                    )
                )
                unfused_stages.append(
                    ShardedStageSpec(
                        id=f"u_{f_idx}_rs",
                        kind="collective",
                        op="reduce_scatter_tensor",
                        line=fm.lines[1] if len(fm.lines) > 1 else fm.lines[0],
                        params={"reduce_op": fm.params.get("reduce_op", "SUM")},
                    )
                )
            elif fm.kind == "FsFusedAllGatherGemm":
                unfused_stages.append(
                    ShardedStageSpec(
                        id=f"u_{f_idx}_ag",
                        kind="collective",
                        op="all_gather",
                        line=fm.lines[0],
                        params={"cat_dim": int(fm.params.get("cat_dim", 0))},
                    )
                )
                unfused_stages.append(
                    ShardedStageSpec(
                        id=f"u_{f_idx}_mm",
                        kind="compute",
                        op="gemm_col_parallel",
                        line=fm.lines[1] if len(fm.lines) > 1 else fm.lines[0],
                        params={},
                    )
                )
            elif fm.kind == "FsFusedGemmAllReduceRMSNorm":
                unfused_stages.append(
                    ShardedStageSpec(
                        id=f"u_{f_idx}_mm",
                        kind="compute",
                        op="matmul",
                        line=fm.lines[0],
                        params={},
                    )
                )
                unfused_stages.append(
                    ShardedStageSpec(
                        id=f"u_{f_idx}_ar",
                        kind="collective",
                        op="all_reduce",
                        line=fm.lines[1] if len(fm.lines) > 1 else fm.lines[0],
                        params={"reduce_op": fm.params.get("reduce_op", "SUM")},
                    )
                )
                unfused_stages.append(
                    ShardedStageSpec(
                        id=f"u_{f_idx}_rms",
                        kind="compute",
                        op="rmsnorm",
                        line=fm.lines[2] if len(fm.lines) > 2 else fm.lines[-1],
                        params={"inv_w_scale": False},
                    )
                )
            elif fm.kind == "FsFusedReduceScatterRMSNorm":
                unfused_stages.append(
                    ShardedStageSpec(
                        id=f"u_{f_idx}_rs",
                        kind="collective",
                        op="reduce_scatter_tensor",
                        line=fm.lines[0],
                        params={"reduce_op": fm.params.get("reduce_op", "SUM")},
                    )
                )
                unfused_stages.append(
                    ShardedStageSpec(
                        id=f"u_{f_idx}_rms",
                        kind="compute",
                        op="rmsnorm",
                        line=fm.lines[1] if len(fm.lines) > 1 else fm.lines[0],
                        params={"inv_w_scale": bool(fm.params.get("inv_w_scale", False))},
                    )
                )

    for c_idx, call in enumerate(visitor.collectives):
        if call.line in fused_lines and classification == "path_a_fused":
            continue
        coll_stage = ShardedStageSpec(
            id=f"coll_{c_idx}_{call.api}",
            kind="collective",
            op=call.api,
            line=call.line,
            params={
                "reduce_op": call.reduce_op,
                "async_op": call.async_op,
                "is_host_object": call.is_host_object,
                "is_nn_functional": call.is_nn_functional,
                "uses_subgroup": call.uses_subgroup,
                "variable_splits": call.variable_splits,
            },
        )
        stages.append(coll_stage)
        unfused_stages.append(coll_stage)

    stages.sort(key=lambda s: s.line)
    unfused_stages.sort(key=lambda s: s.line)

    return ShardedPipelineProgram(
        name=name,
        classification=classification,
        stages=tuple(stages),
        unfused_stages=tuple(unfused_stages),
        collectives=tuple(visitor.collectives),
        fusions=tuple(uniq_fusions),
        fusion_refusals=tuple(uniq_refusals),
        dynamic_reasons=tuple(dynamic_reasons),
        host_object_calls=tuple(visitor.host_object_calls),
        uses_autograd=visitor.uses_autograd,
        uses_subgroups=visitor.uses_subgroups,
        uses_async_op=visitor.uses_async_op,
        uses_p2p=visitor.uses_p2p,
        uses_nn_functional=visitor.uses_nn_functional,
    )


def detect_rank_dependent_control_flow(source: str) -> bool:
    """Return True if ``source`` contains an ``if`` branch conditioned on rank identity.

    Used as a fast static soundness pre-scan by ``kcert.generic_fusion`` before
    FX fake-tensor tracing so rank-divergent programs (e.g. Ring/Pipeline/Hyena
    boundary branches) safely route to rank-uniform Path B.
    """
    try:
        tree = ast.parse(source)
    except SyntaxError:
        return False

    dist_aliases, _dist_nn, _torch_aliases, _direct = _collect_import_aliases(tree)
    rank_vars: set[str] = {"rank", "group_rank", "local_rank", "global_rank", "my_rank"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            if isinstance(node.value, ast.Call):
                dotted = _dotted_name(node.value.func) or ""
                if any(dotted == f"{a}.get_rank" for a in dist_aliases) or dotted.endswith(".get_rank"):
                    rank_vars.add(node.targets[0].id)

    for node in ast.walk(tree):
        if isinstance(node, (ast.If, ast.IfExp)):
            for sub in ast.walk(node.test):
                if isinstance(sub, ast.Name) and sub.id in rank_vars:
                    return True
                if isinstance(sub, ast.Attribute) and sub.attr in rank_vars:
                    return True
                if isinstance(sub, ast.Call):
                    dotted = _dotted_name(sub.func) or ""
                    if any(dotted == f"{a}.get_rank" for a in dist_aliases) or dotted.endswith(".get_rank"):
                        return True
    return False


def analyze_file(path: Path | str) -> ShardedPipelineProgram:
    """Read and analyze a Python source file into a ``ShardedPipelineProgram``."""
    p = Path(path)
    return analyze_source(p.read_text(encoding="utf-8"), name=p.name)


def classify_directory(directory: Path | str) -> dict[str, Any]:
    """Classify every ``*.py`` file in ``directory`` and return summary counts & records."""
    root = Path(directory)
    records: list[ShardedPipelineProgram] = []
    counts: dict[str, int] = {
        "path_a_fused": 0,
        "path_a_collective": 0,
        "path_b_dynamic_collective": 0,
        "host_object_or_unsupported": 0,
    }
    for py_file in sorted(root.glob("*.py")):
        prog = analyze_file(py_file)
        records.append(prog)
        counts[prog.classification] = counts.get(prog.classification, 0) + 1
    return {
        "total": len(records),
        "counts": counts,
        "programs": records,
    }


__all__ = [
    "CollectiveCallInfo",
    "FusionMatch",
    "FusionRefusal",
    "HOST_OBJECT_COLLECTIVE_APIS",
    "SCHEMA",
    "ShardedPipelineProgram",
    "ShardedStageSpec",
    "TENSOR_COLLECTIVE_APIS",
    "analyze_file",
    "analyze_source",
    "classify_directory",
    "detect_rank_dependent_control_flow",
]
