"""Shared kcert.program/v1 MLIR builder and exporter data types.

Kept strictly outside core `kcert/` so core `kcert/` has zero dependencies on
`bench/` or `study/`.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import re
from typing import Any, Callable, Sequence


@dataclass(frozen=True)
class StageScheduleHint:
    stage_id: str
    symbol: str
    policy: str
    steps: tuple[tuple[str, list[int], list[int], list[str]], ...]
    skip_if_zero: str | None = None
    marker: bytes | None = None
    notes: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True)
class ExportedProgram:
    name: str
    mlir: str
    contract: dict[str, Any]
    allowed_policies: tuple[str, ...]
    public_buffers: tuple[dict[str, Any], ...]
    public_scalars: tuple[dict[str, Any], ...]
    stage_hints: tuple[StageScheduleHint, ...]
    consistent: Callable[[dict[str, int]], bool] | None = None

    def open_session(
        self,
        *,
        target: str = "h100@v0",
        device: str = "cuda:0",
        allowed_policies: tuple[str, ...] | None = None,
        **session_kwargs: Any,
    ) -> Any:
        import kcert

        policies = self.allowed_policies if allowed_policies is None else tuple(allowed_policies)
        return kcert.Session(
            self.mlir,
            self.contract,
            target=target,
            device=device,
            allowed_policies=policies,
            **session_kwargs,
        )


@dataclass(frozen=True)
class ExternalOpBoundary:
    node_index: Any
    op: str
    reason: str
    read_storages: tuple[str, ...]
    write_storages: tuple[str, ...]


# ---------------------------------------------------------------------------
# Sanitization & memref type utilities
# ---------------------------------------------------------------------------

_MEMREF_RE = re.compile(
    r"^memref<([0-9]+)x(i(?:8|16|32|64)|f16|bf16|f8E4M3FN|f8E5M2|f32)(?:,\s*strided<\[1\](?:,\s*offset:\s*(?:[0-9]+|\?))?>)?>$"
)


def parse_stage_memref_type(ty: str) -> tuple[int, str] | None:
    m = _MEMREF_RE.fullmatch(ty.strip())
    if not m:
        return None
    return int(m.group(1)), m.group(2)


def sanitize_ident(name: str, *, default: str = "v", allow_dot_dash: bool = False) -> str:
    pattern = r"[^A-Za-z0-9_.-]" if allow_dot_dash else r"[^A-Za-z0-9_]"
    cleaned = re.sub(pattern, "_", str(name).strip())
    cleaned = re.sub(r"_+", "_", cleaned).strip("_")
    if not cleaned:
        cleaned = default
    if not allow_dot_dash and cleaned[0].isdigit():
        cleaned = f"{default}_{cleaned}"
    elif allow_dot_dash and not re.match(r"[A-Za-z0-9_]", cleaned[0]):
        cleaned = f"{default}_{cleaned}"
    return cleaned


def _split_top_level_commas(text: str) -> list[str]:
    parts: list[str] = []
    depth_angle = 0
    depth_paren = 0
    depth_brack = 0
    start = 0
    for i, ch in enumerate(text):
        if ch == "<":
            depth_angle += 1
        elif ch == ">":
            depth_angle -= 1
        elif ch == "(":
            depth_paren += 1
        elif ch == ")":
            depth_paren -= 1
        elif ch == "[":
            depth_brack += 1
        elif ch == "]":
            depth_brack -= 1
        elif ch == "," and depth_angle == 0 and depth_paren == 0 and depth_brack == 0:
            item = text[start:i].strip()
            if item:
                parts.append(item)
            start = i + 1
    tail = text[start:].strip()
    if tail:
        parts.append(tail)
    return parts


# ---------------------------------------------------------------------------
# gpu.func / func.func unwrapper + deterministic {kcert.id} auto-labeler
# ---------------------------------------------------------------------------

_KNOWN_DIM_ATTR_RE = re.compile(
    r"\b(known_(?:grid|block)_size\s*=\s*array<i32:\s*[^>]+>)"
)


@dataclass
class UnwrappedStageFunc:
    orig_symbol: str
    params: list[tuple[str, str]]   # [("%a", "memref<128xf32>"), ...]
    body_lines: list[str]           # normalized, 0-based indentation relative to func body
    func_attrs: tuple[str, ...] = ()  # preserved known_grid_size / known_block_size attributes


def unwrap_stage_source(source: bytes | str) -> UnwrappedStageFunc:
    """Extract parameter list and serial body lines from a `gpu.func` or `func.func` source."""
    text = source.decode("ascii") if isinstance(source, (bytes, bytearray)) else str(source)
    m = re.search(r"\b(?:gpu|func)\.func\s+@([A-Za-z0-9_.$-]+)\s*\(", text)
    if not m:
        raise ValueError("Stage source does not contain a gpu.func or func.func definition")
    orig_sym = m.group(1)
    # Find matching ')' for parameter list
    pos = m.end()
    depth = 1
    while pos < len(text) and depth > 0:
        if text[pos] == "(":
            depth += 1
        elif text[pos] == ")":
            depth -= 1
        pos += 1
    if depth != 0:
        raise ValueError(f"Unbalanced parameter list in @{orig_sym}")
    params_raw = text[m.end() : pos - 1].strip()
    params: list[tuple[str, str]] = []
    if params_raw:
        for item in _split_top_level_commas(params_raw):
            colon = item.find(":")
            if colon < 0:
                raise ValueError(f"Malformed parameter {item!r} in @{orig_sym}")
            pname = item[:colon].strip()
            pty = re.sub(r"\s+", " ", item[colon + 1 :].strip())
            params.append((pname, pty))

    # Skip optional `kernel` and capture `known_grid_size`/`known_block_size` from `attributes { ... }` before body '{'
    rest_pos = pos
    preserved_attrs: list[str] = []
    while rest_pos < len(text):
        while rest_pos < len(text) and text[rest_pos].isspace():
            rest_pos += 1
        if text.startswith("kernel", rest_pos) and (
            rest_pos + 6 >= len(text) or not text[rest_pos + 6].isalnum()
        ):
            rest_pos += 6
            continue
        if text.startswith("attributes", rest_pos):
            brace = text.find("{", rest_pos)
            if brace < 0:
                raise ValueError(f"Malformed attributes block in @{orig_sym}")
            bdepth = 1
            bpos = brace + 1
            in_str = False
            esc = False
            while bpos < len(text) and bdepth > 0:
                ch = text[bpos]
                if in_str:
                    if esc:
                        esc = False
                    elif ch == "\\":
                        esc = True
                    elif ch == '"':
                        in_str = False
                else:
                    if ch == '"':
                        in_str = True
                    elif ch == "{":
                        bdepth += 1
                    elif ch == "}":
                        bdepth -= 1
                bpos += 1
            attr_body = text[brace + 1 : bpos - 1]
            for attr_match in _KNOWN_DIM_ATTR_RE.findall(attr_body):
                preserved_attrs.append(attr_match)
            rest_pos = bpos
            continue
        if text[rest_pos] == "{":
            break
        rest_pos += 1

    if rest_pos >= len(text) or text[rest_pos] != "{":
        raise ValueError(f"Missing body brace for @{orig_sym}")

    # Find matching closing '}' for function body
    body_start = rest_pos + 1
    bdepth = 1
    bpos = body_start
    in_str = False
    esc = False
    while bpos < len(text) and bdepth > 0:
        ch = text[bpos]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch == "{":
                bdepth += 1
            elif ch == "}":
                bdepth -= 1
                if bdepth == 0:
                    break
        bpos += 1
    if bdepth != 0:
        raise ValueError(f"Unbalanced body braces in @{orig_sym}")

    raw_body = text[body_start:bpos]
    raw_lines = [ln.rstrip() for ln in raw_body.splitlines() if ln.strip() and not ln.lstrip().startswith("//")]
    if not raw_lines:
        raw_lines = ["return"]
    min_indent = min(len(ln) - len(ln.lstrip(" ")) for ln in raw_lines)
    norm_lines: list[str] = []
    for ln in raw_lines:
        stripped = ln[min_indent:] if len(ln) >= min_indent else ln.lstrip(" ")
        if stripped.strip() == "gpu.return":
            lead = stripped[: len(stripped) - len(stripped.lstrip(" "))]
            stripped = f"{lead}return"
        norm_lines.append(stripped)
    if norm_lines[-1].strip() != "return":
        norm_lines.append("return")
    return UnwrappedStageFunc(
        orig_symbol=orig_sym,
        params=params,
        body_lines=norm_lines,
        func_attrs=tuple(preserved_attrs),
    )


@dataclass
class _LoopNode:
    open_line: int
    close_line: int
    has_iter_args: bool
    already_labeled: bool
    children: list["_LoopNode"] = field(default_factory=list)


def _strip_string_literals(line: str) -> str:
    return re.sub(r'"(?:[^"\\]|\\.)*"', '""', line)


def _parse_loop_tree(body_lines: list[str]) -> list[_LoopNode]:
    """Parse nested `scf.for` structure across lines (tracking all braces for scf.for / scf.if)."""
    top: list[_LoopNode] = []
    # Stack entries: ("for", _LoopNode) or ("other", None)
    brace_stack: list[tuple[str, _LoopNode | None]] = []
    for_stack: list[_LoopNode] = []

    for idx, line in enumerate(body_lines):
        clean = _strip_string_literals(line)
        stripped = clean.lstrip()
        is_for_line = bool(re.match(r"^(?:%[A-Za-z0-9_.$-]+(?:\s*,\s*%[A-Za-z0-9_.$-]+)*\s*=\s*)?scf\.for\b", stripped))
        # Count closing braces before opening braces on this line (e.g., `} else {` or `} {kcert.id = "..."}`)
        # Walk characters left-to-right to handle `} {attr}` and `} else {` accurately.
        for_opened_on_line = False
        i = 0
        n = len(clean)
        while i < n:
            ch = clean[i]
            if ch == "{":
                # Check if this '{' is an attribute dictionary after a closing '}' on the same line
                # or inline op attributes like `{kcert.arithmetic = "..."}` (where '}' is also on the same line).
                # Inline single-line `{...}` with no unclosed brace doesn't push a region.
                if is_for_line and not for_opened_on_line:
                    # Find if this '{' is the region opener (last unmatched '{' on the scf.for line)
                    rem_open = clean[i:].count("{")
                    rem_close = clean[i:].count("}")
                    if rem_open > rem_close:
                        node = _LoopNode(
                            open_line=idx,
                            close_line=-1,
                            has_iter_args=("iter_args(" in clean),
                            already_labeled=False,
                        )
                        if for_stack:
                            for_stack[-1].children.append(node)
                        else:
                            top.append(node)
                        for_stack.append(node)
                        brace_stack.append(("for", node))
                        for_opened_on_line = True
                        i += 1
                        continue
                # Skip balanced inline attribute braces on the same line
                rem_open = clean[i:].count("{")
                rem_close = clean[i:].count("}")
                if rem_open == rem_close:
                    # Find matching '}' on this line
                    d = 1
                    j = i + 1
                    while j < n and d > 0:
                        if clean[j] == "{":
                            d += 1
                        elif clean[j] == "}":
                            d -= 1
                        j += 1
                    i = j
                    continue
                brace_stack.append(("other", None))
            elif ch == "}":
                if brace_stack:
                    kind, node = brace_stack.pop()
                    if kind == "for" and node is not None:
                        node.close_line = idx
                        node.already_labeled = "kcert.id" in line[i:]
                        if for_stack and for_stack[-1] is node:
                            for_stack.pop()
            i += 1
    return top


def auto_label_body_lines(body_lines: list[str]) -> list[str]:
    """Attach deterministic `{kcert.id = "..."}` labels to `scf.for` loops per Phase 4A §1.2."""
    top = _parse_loop_tree(body_lines)
    if not top:
        return list(body_lines)

    # Check if any loop is already labeled; if so, preserve existing labels untouched
    def any_labeled(nodes: list[_LoopNode]) -> bool:
        for nd in nodes:
            if nd.already_labeled or any_labeled(nd.children):
                return True
        return False

    if any_labeled(top):
        return list(body_lines)

    assignments: dict[int, str] = {}

    if len(top) == 1 and not top[0].children:
        # Single flat loop -> elem
        assignments[top[0].close_line] = "elem"
    elif (
        len(top) == 1
        and len(top[0].children) == 1
        and len(top[0].children[0].children) == 1
        and not top[0].children[0].children[0].children
        and top[0].children[0].children[0].has_iter_args
    ):
        # 2-level output loop + 1 inner fold -> row / col / k
        outer = top[0]
        mid = outer.children[0]
        inner = mid.children[0]
        assignments[outer.close_line] = "row"
        assignments[mid.close_line] = "col"
        assignments[inner.close_line] = "k"
    elif (
        len(top) == 1
        and len(top[0].children) in (1, 2)
        and all((not c.children) and c.has_iter_args for c in top[0].children)
    ):
        # 1 outer loop + 1 or 2 sequential inner folds -> row / k  or  row / fold0, fold1
        outer = top[0]
        assignments[outer.close_line] = "row"
        if len(outer.children) == 1:
            assignments[outer.children[0].close_line] = "k"
        else:
            assignments[outer.children[0].close_line] = "fold0"
            assignments[outer.children[1].close_line] = "fold1"
    else:
        # General DFS fallback: loop0, loop0.0, loop0.1, ...
        def assign_dfs(nodes: list[_LoopNode], prefix: str) -> None:
            for idx_n, nd in enumerate(nodes):
                lbl = f"loop{idx_n}" if not prefix else f"{prefix}.{idx_n}"
                if nd.close_line >= 0:
                    assignments[nd.close_line] = lbl
                assign_dfs(nd.children, lbl)

        assign_dfs(top, "")

    out = list(body_lines)
    for line_idx, label in assignments.items():
        if line_idx < 0 or line_idx >= len(out):
            continue
        ln = out[line_idx]
        # Closing line is typically `}` or `} {existing_attr = ...}`
        stripped_right = ln.rstrip()
        if re.search(r"\}\s*\{[^{}]*\}$", stripped_right):
            # Append into existing trailing attribute dict
            out[line_idx] = stripped_right[:-1] + f', kcert.id = "{label}"}}'
        else:
            out[line_idx] = stripped_right + f' {{kcert.id = "{label}"}}'
    return out


def _apply_strided_param_types(
    params: list[tuple[str, str]],
    body_lines: list[str],
    strided_indices: set[int],
) -> tuple[list[tuple[str, str]], list[str]]:
    if not strided_indices:
        return params, body_lines
    new_params = list(params)
    rewrites: list[tuple[str, str, str]] = []
    for idx in sorted(strided_indices):
        if idx >= len(new_params):
            continue
        pname, pty = new_params[idx]
        parsed = parse_stage_memref_type(pty)
        if parsed is None:
            continue
        ext, elem = parsed
        new_ty = f"memref<{ext}x{elem}, strided<[1], offset: ?>>"
        new_params[idx] = (pname, new_ty)
        if pty != new_ty:
            rewrites.append((pname, pty, new_ty))

    if not rewrites:
        return new_params, body_lines

    compiled = [
        (
            re.compile(
                rf"(memref\.(?:load|store)\b[^:\n]*(?<![A-Za-z0-9_.$]){re.escape(pname)}\[[^\]]*\]\s*:\s*){re.escape(old_ty)}"
            ),
            new_ty,
        )
        for pname, old_ty, new_ty in rewrites
    ]
    new_body: list[str] = []
    for ln in body_lines:
        cur = ln
        for pat, new_ty in compiled:
            cur = pat.sub(lambda m, nt=new_ty: m.group(1) + nt, cur)
        new_body.append(cur)
    return new_params, new_body


# ---------------------------------------------------------------------------
# ProgramBuilder: canonical @pipeline + kcert.program-contract/v1 assembler
# ---------------------------------------------------------------------------

class ProgramBuilder:
    """Assembles a canonical `kcert.program/v1` module and `kcert.program-contract/v1` contract."""

    def __init__(self, name: str, *, auto_label: bool = True) -> None:
        self.name = name
        self.auto_label = auto_label
        self._used_ssa: set[str] = set()
        self._used_stage_ids: set[str] = set()
        self._used_symbols: set[str] = set()

        self._public_params: list[dict[str, Any]] = []
        self._public_buffers: list[dict[str, Any]] = []
        self._public_scalars: list[dict[str, Any]] = []
        self._buf_name_to_ssa: dict[str, str] = {}
        self._buf_name_to_info: dict[str, dict[str, Any]] = {}
        self._scalar_name_to_ssa: dict[str, str] = {}
        self._scalar_name_to_param: dict[str, int] = {}
        self._internal_buffers: list[dict[str, Any]] = []

        self._stages: list[dict[str, Any]] = []
        self._symbol_by_key: dict[tuple[tuple[str, ...], tuple[str, ...], str], str] = {}
        self._symbol_defs: dict[str, tuple[list[tuple[str, str]], list[str]]] = {}
        self._symbol_attrs: dict[str, tuple[str, ...]] = {}
        self._extra_separations: set[tuple[int, int]] = set()
        self._values: list[dict[str, Any]] = []
        self._seen_values: set[str] = set()

    def _fresh_ssa(self, base: str) -> str:
        clean = sanitize_ident(base, default="v")
        cand = clean
        idx = 0
        while cand in self._used_ssa:
            cand = f"{clean}_{idx}"
            idx += 1
        self._used_ssa.add(cand)
        return cand

    def _fresh_stage_id(self, raw_id: str) -> str:
        clean = sanitize_ident(raw_id, default="stage", allow_dot_dash=True)
        cand = clean
        idx = 0
        while cand in self._used_stage_ids:
            cand = f"{clean}_{idx}"
            idx += 1
        self._used_stage_ids.add(cand)
        return cand

    def _fresh_symbol(self, raw_sym: str) -> str:
        clean = sanitize_ident(raw_sym, default="fn")
        if clean == "pipeline":
            clean = "stage_pipeline"
        cand = clean
        idx = 0
        while cand in self._used_symbols:
            cand = f"{clean}_{idx}"
            idx += 1
        self._used_symbols.add(cand)
        return cand

    def add_public_buffer(
        self,
        key: str,
        extent: int,
        elem: str,
        *,
        role: str,
        alignment: int = 4,
        ssa_hint: str | None = None,
        meta: dict[str, Any] | None = None,
    ) -> int:
        if role not in ("input", "output", "state"):
            raise ValueError(f"Unsupported public buffer role {role!r}")
        pos = len(self._public_params)
        ssa = self._fresh_ssa(ssa_hint or key)
        pinfo = {
            "param": pos,
            "kind": "memref",
            "key": key,
            "name": ssa,
            "extent": int(extent),
            "elem": str(elem),
            "role": role,
            "alignment": int(alignment),
        }
        self._public_params.append(pinfo)
        pub_meta = {
            "argument": pos,
            "name": key,
            "ssa_name": ssa,
            "role": role,
            "elem": str(elem),
            "extent": int(extent),
            "alignment": int(alignment),
        }
        if meta:
            pub_meta.update(meta)
        self._public_buffers.append(pub_meta)
        self._buf_name_to_ssa[key] = ssa
        self._buf_name_to_info[key] = {
            "kind": "public",
            "param": pos,
            "ssa": ssa,
            "extent": int(extent),
            "elem": str(elem),
            "role": role,
        }
        return pos

    def add_public_scalar(
        self,
        key: str,
        lower: int,
        upper: int,
        *,
        default: int | None = None,
        ssa_hint: str | None = None,
        meta: dict[str, Any] | None = None,
    ) -> int:
        pos = len(self._public_params)
        ssa = self._fresh_ssa(ssa_hint or key)
        pinfo = {
            "param": pos,
            "kind": "index",
            "key": key,
            "name": ssa,
            "lower": int(lower),
            "upper": int(upper),
        }
        self._public_params.append(pinfo)
        sc_meta = {
            "argument": pos,
            "name": key,
            "ssa_name": ssa,
            "lower": int(lower),
            "upper": int(upper),
            "default": int(upper if default is None else default),
        }
        if meta:
            sc_meta.update(meta)
        self._public_scalars.append(sc_meta)
        self._scalar_name_to_ssa[key] = ssa
        self._scalar_name_to_param[key] = pos
        return pos

    def add_internal_buffer(
        self,
        key: str,
        extent: int,
        elem: str,
        *,
        ssa_hint: str | None = None,
        retain_for_lowering: bool = False,
    ) -> str:
        """Declare a private allocation, including one reserved for a native lowering."""
        ssa = self._fresh_ssa(ssa_hint or key)
        entry = {
            "key": key,
            "ssa": ssa,
            "extent": int(extent),
            "elem": str(elem),
            "retain_for_lowering": retain_for_lowering,
        }
        self._internal_buffers.append(entry)
        self._buf_name_to_ssa[key] = ssa
        self._buf_name_to_info[key] = {
            "kind": "internal",
            "ssa": ssa,
            "extent": int(extent),
            "elem": str(elem),
        }
        return ssa

    def add_separation(self, pub_a: int, pub_b: int) -> None:
        if pub_a == pub_b:
            return
        pair = (min(pub_a, pub_b), max(pub_a, pub_b))
        self._extra_separations.add(pair)

    def add_value_premise(self, clause: dict[str, Any]) -> None:
        import json

        norm = dict(clause)
        norm["argument"] = int(norm["argument"])
        key = json.dumps(norm, sort_keys=True)
        if key not in self._seen_values:
            self._seen_values.add(key)
            self._values.append(norm)

    def add_stage(
        self,
        stage_id: str,
        source: bytes | str,
        args: Sequence[tuple[Any, ...]],
        *,
        policy: str = "exact",
        steps: Sequence[tuple[str, Sequence[int], Sequence[int], Sequence[str]]] = (),
        skip_if_zero: str | None = None,
        marker: bytes | None = None,
        notes: dict[str, Any] | None = None,
        symbol_hint: str | None = None,
    ) -> str:
        unwrapped = unwrap_stage_source(source)
        body = auto_label_body_lines(unwrapped.body_lines) if self.auto_label else list(unwrapped.body_lines)
        if len(args) != len(unwrapped.params):
            raise ValueError(
                f"Stage {stage_id!r} argument arity mismatch: got {len(args)} args for {len(unwrapped.params)} params"
            )
        # Canonicalize parameter types for dedup key (base rank-1 memref without strided layout)
        canon_params: list[tuple[str, str]] = []
        for pname, pty in unwrapped.params:
            mem = parse_stage_memref_type(pty)
            if mem is not None:
                canon_params.append((pname, f"memref<{mem[0]}x{mem[1]}>"))
            else:
                canon_params.append((pname, pty))
        dedup_key = (tuple(ty for _, ty in canon_params), unwrapped.func_attrs, "\n".join(body))
        sym = self._symbol_by_key.get(dedup_key)
        if sym is None:
            sym = self._fresh_symbol(symbol_hint or unwrapped.orig_symbol)
            self._symbol_by_key[dedup_key] = sym
            self._symbol_defs[sym] = (canon_params, body)
            if unwrapped.func_attrs:
                self._symbol_attrs[sym] = unwrapped.func_attrs

        sid = self._fresh_stage_id(stage_id)
        norm_steps = tuple(
            (str(st[0]), [int(x) for x in st[1]], [int(x) for x in st[2]], [str(x) for x in st[3]])
            for st in steps
        )
        self._stages.append(
            {
                "id": sid,
                "symbol": sym,
                "args": list(args),
                "policy": str(policy),
                "steps": norm_steps,
                "skip_if_zero": skip_if_zero,
                "marker": marker,
                "notes": dict(notes or {}),
            }
        )
        return sid

    def build(self, *, consistent: Callable[[dict[str, int]], bool] | None = None) -> ExportedProgram:
        # 1. Determine which symbol parameters ever receive a subview
        sym_subview_params: dict[str, set[int]] = {}
        referenced_internals: set[str] = set()
        for st in self._stages:
            sp = sym_subview_params.setdefault(st["symbol"], set())
            for pi, arg in enumerate(st["args"]):
                kind = arg[0]
                if kind == "subview":
                    sp.add(pi)
                    bkey = arg[1]
                    if self._buf_name_to_info[bkey]["kind"] == "internal":
                        referenced_internals.add(bkey)
                elif kind == "buffer":
                    bkey = arg[1]
                    if self._buf_name_to_info[bkey]["kind"] == "internal":
                        referenced_internals.add(bkey)

        # 2. Prepare preamble collections (strictly emitted BEFORE first func.call)
        const_lines: list[str] = []
        scaled_lines: list[str] = []
        alloc_lines: list[str] = []
        subview_lines: list[str] = []
        cast_lines: list[str] = []
        call_lines: list[str] = []

        const_ssa: dict[int, str] = {}
        scaled_ssa: dict[tuple[str, int], str] = {}
        subview_ssa: dict[tuple[str, int, int], tuple[str, str]] = {}
        cast_ssa: dict[str, tuple[str, str]] = {}

        def ensure_const(val: int) -> str:
            ival = int(val)
            if ival not in const_ssa:
                cname = self._fresh_ssa(f"c{ival}" if ival >= 0 else f"cn{-ival}")
                const_ssa[ival] = f"%{cname}"
                const_lines.append(f"    %{cname} = arith.constant {ival} : index")
            return const_ssa[ival]

        def ensure_scaled(scalar_key: str, stride: int) -> str:
            key = (scalar_key, int(stride))
            if key not in scaled_ssa:
                c_ssa = ensure_const(stride)
                p_ssa = self._scalar_name_to_ssa[scalar_key]
                sname = self._fresh_ssa(f"scaled_{p_ssa}_{stride}")
                scaled_ssa[key] = f"%{sname}"
                scaled_lines.append(f"    %{sname} = arith.muli %{p_ssa}, {c_ssa} : index")
            return scaled_ssa[key]

        # Emit internal allocs in deterministic declaration order
        for entry in self._internal_buffers:
            if entry["key"] not in referenced_internals and not entry["retain_for_lowering"]:
                continue
            ty = f"memref<{entry['extent']}x{entry['elem']}>"
            alloc_lines.append(f"    %{entry['ssa']} = memref.alloc() : {ty}")

        def ensure_subview(base_key: str, offset: int, length: int) -> tuple[str, str]:
            sv_key = (base_key, int(offset), int(length))
            if sv_key not in subview_ssa:
                binfo = self._buf_name_to_info[base_key]
                base_ty = f"memref<{binfo['extent']}x{binfo['elem']}>"
                sub_ty = f"memref<{int(length)}x{binfo['elem']}, strided<[1], offset: ?>>"
                off_ssa = ensure_const(int(offset))
                sv_name = self._fresh_ssa(f"sv_{binfo['ssa']}_{int(offset)}")
                subview_lines.append(
                    f"    %{sv_name} = memref.subview %{binfo['ssa']}[{off_ssa}][{int(length)}][1] : {base_ty} to {sub_ty}"
                )
                subview_ssa[sv_key] = (f"%{sv_name}", sub_ty)
            return subview_ssa[sv_key]

        def ensure_strided_cast(buf_key: str) -> tuple[str, str]:
            if buf_key not in cast_ssa:
                binfo = self._buf_name_to_info[buf_key]
                src_ty = f"memref<{binfo['extent']}x{binfo['elem']}>"
                dst_ty = f"memref<{binfo['extent']}x{binfo['elem']}, strided<[1], offset: ?>>"
                cname = self._fresh_ssa(f"cast_{binfo['ssa']}")
                cast_lines.append(f"    %{cname} = memref.cast %{binfo['ssa']} : {src_ty} to {dst_ty}")
                cast_ssa[buf_key] = (f"%{cname}", dst_ty)
            return cast_ssa[buf_key]

        # 3. Emit stage calls
        stage_hints: list[StageScheduleHint] = []
        for st in self._stages:
            sym = st["symbol"]
            sv_params = sym_subview_params.get(sym, set())
            arg_ssas: list[str] = []
            arg_tys: list[str] = []
            for pi, arg in enumerate(st["args"]):
                kind = arg[0]
                if kind == "buffer":
                    bkey = arg[1]
                    binfo = self._buf_name_to_info[bkey]
                    if pi in sv_params:
                        c_ssa, c_ty = ensure_strided_cast(bkey)
                        arg_ssas.append(c_ssa)
                        arg_tys.append(c_ty)
                    else:
                        arg_ssas.append(f"%{binfo['ssa']}")
                        arg_tys.append(f"memref<{binfo['extent']}x{binfo['elem']}>")
                elif kind == "subview":
                    _, bkey, off, length = arg
                    s_ssa, s_ty = ensure_subview(bkey, int(off), int(length))
                    arg_ssas.append(s_ssa)
                    arg_tys.append(s_ty)
                elif kind == "const":
                    arg_ssas.append(ensure_const(int(arg[1])))
                    arg_tys.append("index")
                elif kind == "scalar":
                    skey = arg[1]
                    arg_ssas.append(f"%{self._scalar_name_to_ssa[skey]}")
                    arg_tys.append("index")
                elif kind == "scaled":
                    _, skey, stride = arg
                    arg_ssas.append(ensure_scaled(skey, int(stride)))
                    arg_tys.append("index")
                else:
                    raise ValueError(f"Unknown stage argument kind {kind!r}")

            call_lines.append(
                f'    func.call @{sym}({", ".join(arg_ssas)}) {{kcert.stage = "{st["id"]}"}} : ({", ".join(arg_tys)}) -> ()'
            )
            stage_hints.append(
                StageScheduleHint(
                    stage_id=st["id"],
                    symbol=sym,
                    policy=st["policy"],
                    steps=st["steps"],
                    skip_if_zero=st["skip_if_zero"],
                    marker=st["marker"],
                    notes=st["notes"],
                )
            )

        # 4. Assemble module text
        lines: list[str] = ['module attributes {kcert.schema = "kcert.program/v1"} {']
        pipe_param_strs: list[str] = []
        for p in self._public_params:
            if p["kind"] == "memref":
                pipe_param_strs.append(f"%{p['name']}: memref<{p['extent']}x{p['elem']}>")
            else:
                pipe_param_strs.append(f"%{p['name']}: index")
        lines.append(f"  func.func @pipeline({', '.join(pipe_param_strs)}) {{")
        lines.extend(const_lines)
        lines.extend(scaled_lines)
        lines.extend(alloc_lines)
        lines.extend(subview_lines)
        lines.extend(cast_lines)
        lines.extend(call_lines)
        lines.append("    return")
        lines.append("  }")

        emitted_syms: set[str] = set()
        for st in self._stages:
            sym = st["symbol"]
            if sym in emitted_syms:
                continue
            emitted_syms.add(sym)
            canon_params, body_lines = self._symbol_defs[sym]
            sv_params = sym_subview_params.get(sym, set())
            eff_params, eff_body = _apply_strided_param_types(canon_params, body_lines, sv_params)
            param_decl = ", ".join(f"{pname}: {pty}" for pname, pty in eff_params)
            func_attrs = self._symbol_attrs.get(sym, ())
            attr_suffix = f" attributes {{{', '.join(func_attrs)}}}" if func_attrs else ""
            lines.append("")
            lines.append(f"  func.func @{sym}({param_decl}){attr_suffix} {{")
            for bl in eff_body:
                lines.append(f"    {bl}")
            lines.append("  }")

        lines.append("}")
        mlir_text = "\n".join(lines) + "\n"

        # 5. Assemble kcert.program-contract/v1
        contract_buffers = [
            {
                "argument": pb["argument"],
                "role": pb["role"],
                "alignment": pb["alignment"],
            }
            for pb in self._public_buffers
        ]
        contract_scalars = [
            {
                "argument": ps["argument"],
                "lower": ps["lower"],
                "upper": ps["upper"],
            }
            for ps in self._public_scalars
        ]
        pub_buf_positions = [pb["argument"] for pb in self._public_buffers]
        writable_positions = {pb["argument"] for pb in self._public_buffers if pb["role"] in ("output", "state")}
        seps: set[tuple[int, int]] = set(self._extra_separations)
        for i_idx, pos_a in enumerate(pub_buf_positions):
            for pos_b in pub_buf_positions[i_idx + 1 :]:
                if pos_a in writable_positions or pos_b in writable_positions:
                    seps.add((min(pos_a, pos_b), max(pos_a, pos_b)))

        contract: dict[str, Any] = {
            "schema": "kcert.program-contract/v1",
            "buffers": contract_buffers,
            "scalars": contract_scalars,
            "separations": [[a, b] for a, b in sorted(seps)],
        }
        if self._values:
            contract["values"] = list(self._values)

        allowed_policies = tuple(sorted({"exact"} | {h.policy for h in stage_hints}))
        return ExportedProgram(
            name=self.name,
            mlir=mlir_text,
            contract=contract,
            allowed_policies=allowed_policies,
            public_buffers=tuple(self._public_buffers),
            public_scalars=tuple(self._public_scalars),
            stage_hints=tuple(stage_hints),
            consistent=consistent,
        )
