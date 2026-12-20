"""Independent post-emission PTX & SASS sync-skeleton translation validator.

Shrinks the Trusted Computing Base (TCB) across the MLIR printer, ``mlir-opt``,
LLVM NVPTX backend, and ``ptxas`` by independently parsing emitted PTX and SASS
to verify that the cross-GPU / intra-GPU / async-proxy synchronization skeleton
matches a Rocq-exported ``sync_manifest``.

Fail-closed invariants verified:
1. Per-``.entry`` kernel isolation:
   - Parses PTX into balanced ``.entry <name>(...) { ... }`` kernel bodies so
     sync operations are NEVER merged across multiple kernels or helper
     ``.func`` definitions.
2. Static PTX sync-op accounting:
   - PTX ``.sys`` releases >= manifest ``sys_release + exit_release``
   - PTX ``.sys`` acquires >= manifest ``sys_acquire + exit_acquire``
   - PTX ``fence.proxy.async.global`` / ``fence.proxy.async`` >= manifest ``async_fence``
   - PTX ``fence.proxy.async.shared::cta`` >= manifest ``async_fence_shared``
   - PTX ``bar.sync 0`` >= manifest ``gpu_settle_cta``
   - PTX grid-barrier pairs (``atom.add.release.gpu`` + ``ld.acquire.gpu``)
     >= manifest ``gpu_settle_grid``
   - When ``cp.async.bulk`` commits/transfers are present with ``async_fence``,
     ``cp.async.bulk.wait_group`` is not dropped.
3. Zero rogue cross-GPU ``.gpu`` / ``.cta`` scoped sync ops:
   - When ``gpu_settle_grid`` is absent from the manifest, ANY ``.gpu``-scoped
     ``atom``/``red``/``st.release.gpu``/``ld.acquire.gpu``/``membar.gl``/
     ``fence.*.gpu`` in PTX is rejected.
   - Even when ``gpu_settle_grid`` is present, non-grid-barrier ``.gpu`` syncs
     (such as ``st.release.gpu``, ``membar.gl``, ``fence.*.gpu``, or unpaired
     ``.gpu`` atomics/loads) and rogue ``.cta`` global syncs are rejected.
4. Scoped PTX CFG verification (NEVER accepting linear textual order alone):
   - Tracks nested ``{ ... }`` lexical scope stacks so local inline-asm labels
     (``KMGPU_WAIT``, ``KGRID_WAIT``, ``KGRID_DONE``) resolve outward through
     enclosing scopes with zero cross-block label collisions.
   - Detects ``SETTLE_GRID`` accurately across ``KGRID_WAIT`` labels and
     canonical scoped cooperative grid-barrier blocks.
   - Exact path-safe simple-path CFG sequence check (no unsound global
     ``(bidx, eidx)`` pruning on reconvergent diamonds).
   - Universal fixed-point CFG dataflow checks rejecting any reachable path
     that executes ``SYS_RELEASE`` before required ``SETTLE_CTA``/``SETTLE_GRID``
     or ``ASYNC_FENCE``, catches conditional ``bar.sync 0`` bypasses, and
     enforces ``fence.proxy.async`` after ``cp.async.bulk`` before ``SYS_RELEASE``.
   - Universal ``P_M4`` (IBGDA ``ProxyRdma``) CFG dataflow checks tracking
     ``rdma_dirty`` across all reachable paths: ``IBGDA_PUT_NBI`` sets
     ``rdma_dirty = True``, ONLY unpredicated ``IBGDA_QUIET`` clears it
     (``SETTLE_CTA``, ``SETTLE_GRID``, ``ASYNC_FENCE``, ``membar.sys``, and
     ``fence.sc.sys`` do NOT clear ``rdma_dirty``), and any reachable
     ``IBGDA_SIGNAL`` while ``rdma_dirty == True`` fails closed.
   - Receiver L1-coherency check for ``ibgda_sys_acquire`` requiring PTX
     ``ld.acquire.sys`` (rejecting plain ``ld.volatile`` loads) and SASS
     ``LDG.E.STRONG.SYS`` / ``SYS_SCOPE_TOTAL``.
5. Backend SASS CFG & resource invariants (when ``sass_text`` / ``resources`` given):
   - Dual-format SASS parser & entry isolator (``cuobjdump --dump-sass`` and
     ``nvdisasm --print-code``) building a basic-block CFG with dead-code
     pruning past unpredicated ``EXIT``/``RET``.
   - Monotone SASS CFG dataflow enforcing ``BAR.SYNC`` intra-CTA settle and
     unpredicated / same-predicate ``MEMBAR.*.SYS`` before ``STG.*.STRONG.SYS``.
   - ``.SYS`` acquire spin-wait cycle + ``CCTL.IVALL``/``MEMBAR.*.SYS`` and
     post-acquire leader reconvergence ``BAR.SYNC`` verification.
   - ``MEMBAR.ALL.GPU == 0`` when the manifest contains no ``gpu_settle_grid``
   - ``FENCE.VIEW.ASYNC.G >= 1`` when the manifest contains ``async_fence``
   - ``FENCE.VIEW.ASYNC.S >= 1`` when the manifest contains ``async_fence_shared``
   - ``LDG.E.STRONG.SYS >= 1`` when the manifest contains ``ibgda_sys_acquire``
   - ``SYS_SCOPE_TOTAL >= manifest_total_sys_ops + manifest_ibgda_sys_acquire``
   - ``stack_bytes <= max_stack_bytes`` when ``resources`` is provided
"""
from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import re
from typing import Any, Callable, TypeVar

from runtime.backend.multigpu_hopper_build import audit_hopper_sass_hygiene

ATOMIC_MANIFEST_KIND_TO_TOKEN: dict[str, str] = {
    "async_fence": "ASYNC_FENCE",
    "async_fence_shared": "ASYNC_FENCE_SHARED",
    "gpu_settle_cta": "SETTLE_CTA",
    "gpu_settle_grid": "SETTLE_GRID",
    "sys_release": "SYS_RELEASE",
    "sys_acquire": "SYS_ACQUIRE",
    "exit_release": "SYS_RELEASE",
    "exit_acquire": "SYS_ACQUIRE",
    "ibgda_put_nbi": "IBGDA_PUT_NBI",
    "ibgda_quiet": "IBGDA_QUIET",
    "ibgda_signal": "IBGDA_SIGNAL",
    "ibgda_sys_acquire": "IBGDA_SYS_ACQUIRE",
}

_IBGDA_PUT_NBI_CALLEES: frozenset[str] = frozenset(
    {
        "kcert_ibgda_putmem_nbi_block",
        "nvshmemx_putmem_nbi_block",
        "nvshmem_putmem_nbi",
    }
)
_IBGDA_QUIET_CALLEES: frozenset[str] = frozenset(
    {
        "kcert_ibgda_quiet",
        "nvshmem_quiet",
        "nvshmemx_quiet_block",
    }
)
_IBGDA_SIGNAL_CALLEES: frozenset[str] = frozenset(
    {
        "kcert_ibgda_signal_op",
        "nvshmemx_signal_op",
    }
)
_CALL_IDENT_RE = re.compile(r"^([A-Za-z_.$][A-Za-z0-9_.$]*)")

CONTAINER_MANIFEST_KINDS: frozenset[str] = frozenset({"loop", "branch"})
SUPPORTED_MANIFEST_KINDS: frozenset[str] = (
    frozenset(ATOMIC_MANIFEST_KIND_TO_TOKEN) | CONTAINER_MANIFEST_KINDS
)

_COMMENT_OR_STRING_RE = re.compile(
    r'/\*.*?\*/|//[^\n]*|"(?:\\.|[^"\\])*"',
    re.DOTALL,
)
_ENTRY_HEADER_RE = re.compile(r"(?<![A-Za-z0-9_.$])\.entry\s+([A-Za-z0-9_.$]+)")
_LABEL_PREFIX_RE = re.compile(r"^[A-Za-z0-9_.$]+:(?!:)(?:\s+|$)")
_PRED_PREFIX_RE = re.compile(r"^@!?%[A-Za-z0-9_.$]+\s+")
_OPCODE_RE = re.compile(r"^([A-Za-z][A-Za-z0-9_.:]*)(?:\s+(.*))?$", re.DOTALL)
_BRA_TARGET_RE = re.compile(r"^\s*([A-Za-z0-9_$.]+)")


@dataclass(frozen=True)
class SyncValidationReport:
    """Structured result of independent PTX/SASS sync-skeleton validation."""

    ok: bool
    violations: list[str]
    ptx_counts: dict[str, int]
    sass_counts: dict[str, int] | None
    manifest_counts: dict[str, int]
    ptx_sync_sequence: list[str]
    manifest_sync_sequence: list[str]
    sync_validation_scope: str = "PTX-only"
    sass_cfg_blocks: int = 0

    def to_dict(self) -> dict[str, Any]:
        return {
            "ok": self.ok,
            "violations": list(self.violations),
            "ptx_counts": dict(self.ptx_counts),
            "sass_counts": dict(self.sass_counts) if self.sass_counts is not None else None,
            "manifest_counts": dict(self.manifest_counts),
            "ptx_sync_sequence": list(self.ptx_sync_sequence),
            "manifest_sync_sequence": list(self.manifest_sync_sequence),
            "sync_validation_scope": self.sync_validation_scope,
            "sass_cfg_blocks": self.sass_cfg_blocks,
        }


class SyncTranslationValidationError(ValueError):
    """Raised when emitted PTX/SASS violates the Rocq-exported sync manifest."""

    def __init__(self, report: SyncValidationReport) -> None:
        self.report = report
        detail = "; ".join(report.violations) if report.violations else "unknown sync violation"
        super().__init__(f"Sync translation validation failed: {detail}")


@dataclass(frozen=True)
class _PtxStmt:
    """Single statement parsed from an isolated PTX ``.entry`` body."""

    labels: tuple[tuple[str, int], ...]
    scope_stack: tuple[int, ...]
    opcode: str
    operands: str
    is_predicated: bool
    raw_stmt: str


def flatten_sync_manifest(
    sync_manifest: list[dict[str, Any]],
) -> tuple[list[str], dict[str, int]]:
    """Validate and flatten a Rocq-exported ``sync_manifest`` into an ordered
    token skeleton and exact per-kind static counts."""
    if not isinstance(sync_manifest, list):
        raise ValueError(
            f"sync_manifest must be a list of entry dicts, got {type(sync_manifest).__name__}"
        )

    counts: dict[str, int] = {
        "async_fence": 0,
        "async_fence_shared": 0,
        "gpu_settle_cta": 0,
        "gpu_settle_grid": 0,
        "sys_release": 0,
        "sys_acquire": 0,
        "exit_release": 0,
        "exit_acquire": 0,
        "ibgda_put_nbi": 0,
        "ibgda_quiet": 0,
        "ibgda_signal": 0,
        "ibgda_sys_acquire": 0,
        "loops": 0,
        "branches": 0,
    }
    tokens: list[str] = []

    def _walk(entries: Any, path: str) -> None:
        if not isinstance(entries, list):
            raise ValueError(f"{path} must be a list of manifest entries")
        for idx, entry in enumerate(entries):
            elem_path = f"{path}[{idx}]"
            if not isinstance(entry, dict):
                raise ValueError(f"{elem_path} must be a dict, got {type(entry).__name__}")
            kind = entry.get("kind")
            if not isinstance(kind, str) or kind not in SUPPORTED_MANIFEST_KINDS:
                raise ValueError(
                    f"{elem_path} has unsupported sync manifest kind {kind!r}; "
                    f"expected one of {sorted(SUPPORTED_MANIFEST_KINDS)}"
                )
            if kind == "loop":
                counts["loops"] += 1
                body = entry.get("entries", [])
                _walk(body, f"{elem_path}.entries")
            elif kind == "branch":
                counts["branches"] += 1
                then_entries = entry.get("then", [])
                else_entries = entry.get("else", [])
                _walk(then_entries, f"{elem_path}.then")
                _walk(else_entries, f"{elem_path}.else")
            else:
                counts[kind] += 1
                tokens.append(ATOMIC_MANIFEST_KIND_TO_TOKEN[kind])

    _walk(sync_manifest, "sync_manifest")

    counts["total_sys_releases"] = counts["sys_release"] + counts["exit_release"]
    counts["total_sys_acquires"] = counts["sys_acquire"] + counts["exit_acquire"]
    counts["total_sys_ops"] = counts["total_sys_releases"] + counts["total_sys_acquires"]
    return tokens, counts


def _strip_ptx_comments_and_strings(ptx_text: str) -> str:
    """Remove PTX comments and quoted strings while preserving line structure."""

    def _replace(match: re.Match[str]) -> str:
        text = match.group(0)
        if text.startswith('"'):
            return '""'
        return "\n" * text.count("\n")

    return _COMMENT_OR_STRING_RE.sub(_replace, ptx_text)


def extract_ptx_entries(ptx_text: str) -> list[tuple[str, str]]:
    """Extract all ``.entry <name>(...) { ... }`` kernel bodies with balanced braces.

    Forward declarations ending with ``;`` and helper ``.func`` bodies are skipped.
    Returns a list of ``(entry_name, cleaned_body_text)`` pairs.
    """
    cleaned = _strip_ptx_comments_and_strings(ptx_text)
    n = len(cleaned)
    entries: list[tuple[str, str]] = []
    pos = 0

    while pos < n:
        match = _ENTRY_HEADER_RE.search(cleaned, pos)
        if not match:
            break
        entry_name = match.group(1)
        idx = match.end()

        # Scan past parameter list (...) and optional kernel directives until '{' or ';'.
        paren_depth = 0
        open_brace = -1
        is_forward_decl = False
        while idx < n:
            ch = cleaned[idx]
            if ch == "(":
                paren_depth += 1
            elif ch == ")":
                if paren_depth > 0:
                    paren_depth -= 1
            elif paren_depth == 0:
                if ch == ";":
                    is_forward_decl = True
                    idx += 1
                    break
                if ch == "{":
                    open_brace = idx
                    break
            idx += 1

        if is_forward_decl:
            pos = idx
            continue
        if open_brace < 0:
            raise ValueError(f"PTX .entry {entry_name!r} is missing its opening '{{'")

        # Match balanced braces for the entire .entry body.
        depth = 1
        scan = open_brace + 1
        while scan < n and depth > 0:
            ch = cleaned[scan]
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
            scan += 1
        if depth != 0:
            raise ValueError(f"Unbalanced braces in PTX .entry {entry_name!r}")

        body_text = cleaned[open_brace + 1 : scan - 1]
        entries.append((entry_name, body_text))
        pos = scan

    return entries


def _select_ptx_entry_body(
    ptx_text: str,
    entry_point: str | None = None,
) -> tuple[str, str]:
    """Select the single target ``.entry`` kernel body from PTX text.

    Raises ``ValueError`` if no matching ``.entry`` exists or if multiple
    ``.entry`` kernels exist without specifying ``entry_point``.
    """
    entries = extract_ptx_entries(ptx_text)
    if not entries:
        raise ValueError("PTX contains no .entry kernel definition")

    if entry_point is not None:
        matched = [(name, body) for name, body in entries if name == entry_point]
        if not matched:
            found = [name for name, _ in entries]
            raise ValueError(
                f"PTX does not contain requested .entry {entry_point!r} (found: {found})"
            )
        if len(matched) > 1:
            raise ValueError(f"PTX contains duplicate .entry definitions for {entry_point!r}")
        return matched[0]

    if len(entries) > 1:
        found = [name for name, _ in entries]
        raise ValueError(
            f"PTX contains multiple .entry kernels ({found}); "
            f"specify entry_point to prevent cross-kernel sync merging"
        )
    return entries[0]


def _strip_leading_labels(text: str) -> tuple[list[str], str]:
    """Strip any leading PTX ``LABEL:`` prefixes from ``text``."""
    labels: list[str] = []
    cur = text.strip()
    while True:
        lbl = _LABEL_PREFIX_RE.match(cur)
        if not lbl:
            break
        labels.append(lbl.group(0).strip().rstrip(":").strip())
        cur = cur[lbl.end() :].strip()
    return labels, cur


def _tokenize_ptx_entry_body(body_text: str) -> list[_PtxStmt]:
    """Tokenize a cleaned ``.entry`` body into scoped statements.

    Distinguishes lexical block scopes ``{ ... }`` (which push/pop unique scope
    IDs on ``scope_stack``) from vector register operands ``{%r1, %r2}`` inside
    instructions.
    """
    stmts: list[_PtxStmt] = []
    scope_stack: list[int] = [0]
    next_scope_id = 1
    buf: list[str] = []
    operand_brace_depth = 0

    def _emit_fragment(raw: str, active_scopes: tuple[int, ...]) -> None:
        raw_labels, remainder = _strip_leading_labels(raw)
        cur_sid = active_scopes[-1]
        scoped_labels = tuple((lb, cur_sid) for lb in raw_labels)

        if not remainder or remainder.startswith(".") or remainder.startswith("(") or remainder.startswith(")"):
            if scoped_labels:
                stmts.append(
                    _PtxStmt(
                        labels=scoped_labels,
                        scope_stack=active_scopes,
                        opcode="",
                        operands="",
                        is_predicated=False,
                        raw_stmt="",
                    )
                )
            return

        pred = _PRED_PREFIX_RE.match(remainder)
        is_predicated = pred is not None
        stmt_body = remainder[pred.end() :].strip() if pred else remainder

        if not stmt_body or stmt_body.startswith("."):
            if scoped_labels:
                stmts.append(
                    _PtxStmt(
                        labels=scoped_labels,
                        scope_stack=active_scopes,
                        opcode="",
                        operands="",
                        is_predicated=False,
                        raw_stmt="",
                    )
                )
            return

        match = _OPCODE_RE.match(stmt_body)
        if not match:
            if scoped_labels:
                stmts.append(
                    _PtxStmt(
                        labels=scoped_labels,
                        scope_stack=active_scopes,
                        opcode="",
                        operands="",
                        is_predicated=False,
                        raw_stmt="",
                    )
                )
            return

        opcode = match.group(1)
        operands = (match.group(2) or "").strip()
        stmts.append(
            _PtxStmt(
                labels=scoped_labels,
                scope_stack=active_scopes,
                opcode=opcode,
                operands=operands,
                is_predicated=is_predicated,
                raw_stmt=stmt_body,
            )
        )

    for ch in body_text:
        if operand_brace_depth > 0:
            buf.append(ch)
            if ch == "{":
                operand_brace_depth += 1
            elif ch == "}":
                operand_brace_depth -= 1
            continue

        if ch == ";":
            _emit_fragment("".join(buf), tuple(scope_stack))
            buf.clear()
        elif ch == "{":
            raw_prefix = "".join(buf)
            raw_labels, remainder = _strip_leading_labels(raw_prefix)
            if not remainder:
                # Lexical block opener (optionally preceded by outer-scope labels).
                if raw_labels:
                    cur_sid = scope_stack[-1]
                    stmts.append(
                        _PtxStmt(
                            labels=tuple((lb, cur_sid) for lb in raw_labels),
                            scope_stack=tuple(scope_stack),
                            opcode="",
                            operands="",
                            is_predicated=False,
                            raw_stmt="",
                        )
                    )
                buf.clear()
                scope_stack.append(next_scope_id)
                next_scope_id += 1
            else:
                # Vector register / initializer operand inside an instruction.
                operand_brace_depth = 1
                buf.append(ch)
        elif ch == "}":
            if buf:
                _emit_fragment("".join(buf), tuple(scope_stack))
                buf.clear()
            if len(scope_stack) > 1:
                scope_stack.pop()
        else:
            buf.append(ch)

    if buf:
        _emit_fragment("".join(buf), tuple(scope_stack))

    return stmts


def _is_async_fence_global(opcode: str) -> bool:
    """Return True for PTX global/unscoped async proxy fences."""
    return opcode in ("fence.proxy.async.global", "fence.proxy.async")


def _is_async_fence_shared(opcode: str) -> bool:
    """Return True for PTX shared-memory async proxy fences."""
    return opcode in ("fence.proxy.async.shared::cta", "fence.proxy.async.shared::cluster")


def _is_bar_sync_0(opcode: str, operands: str) -> bool:
    if opcode != "bar.sync":
        return False
    first_op = operands.split(",")[0].strip() if operands else ""
    return first_op == "0"


def _classify_cp_async_bulk(opcode: str, operands: str = "") -> str | None:
    """Classify PTX ``cp.async.bulk*`` instructions.

    Only exact ``cp.async.bulk.wait_group`` (no ``.read`` modifier) with
    operand ``0`` counts as a full bulk drain (``"wait"``); partial waits
    (e.g. ``cp.async.bulk.wait_group 1`` or ``cp.async.bulk.wait_group.read 0``)
    return ``"wait_partial"`` and MUST NOT clear bulk-transfer taint.
    """
    if opcode == "cp.async.bulk.commit_group":
        return "commit"
    if opcode == "cp.async.bulk.wait_group" and operands.strip() == "0":
        return "wait"
    if opcode.startswith("cp.async.bulk.wait_group"):
        return "wait_partial"
    if opcode.startswith("cp.async.bulk."):
        return "transfer"
    return None


def _extract_ptx_call_callee(opcode: str, operands: str) -> str | None:
    """Extract the target symbol name from a PTX ``call`` / ``call.uni`` statement."""
    if opcode != "call" and not opcode.startswith("call."):
        return None
    cur = operands.strip()
    if not cur:
        return None
    # Skip optional return-parameter list: `(ret0, ret1), callee, (arg0, ...)`
    if cur.startswith("("):
        depth = 0
        end_idx = -1
        for i, ch in enumerate(cur):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    end_idx = i
                    break
        if end_idx < 0:
            return None
        cur = cur[end_idx + 1 :].lstrip()
        if cur.startswith(","):
            cur = cur[1:].lstrip()
    match = _CALL_IDENT_RE.match(cur)
    return match.group(1) if match else None


def _classify_ibgda_call(opcode: str, operands: str) -> str | None:
    """Classify a PTX ``call``/``call.uni`` targeting an IBGDA/NVSHMEM device symbol."""
    callee = _extract_ptx_call_callee(opcode, operands)
    if callee is None:
        return None
    if callee in _IBGDA_PUT_NBI_CALLEES:
        return "IBGDA_PUT_NBI"
    if callee in _IBGDA_QUIET_CALLEES:
        return "IBGDA_QUIET"
    if callee in _IBGDA_SIGNAL_CALLEES:
        return "IBGDA_SIGNAL"
    return None


def _empty_ptx_counts() -> dict[str, int]:
    return {
        "sys_release": 0,
        "sys_acquire": 0,
        "fence_sys": 0,
        "async_fence": 0,
        "async_fence_shared": 0,
        "gpu_settle_cta": 0,
        "gpu_settle_grid": 0,
        "gpu_sync_ops": 0,
        "gpu_atom_add_release": 0,
        "gpu_ld_acquire": 0,
        "rogue_cta_sync_ops": 0,
        "cp_async_bulk_ops": 0,
        "cp_async_bulk_commit": 0,
        "cp_async_bulk_wait": 0,
        "ibgda_put_nbi": 0,
        "ibgda_quiet": 0,
        "ibgda_signal": 0,
        "ibgda_sys_acquire": 0,
        "multimem_ld_reduce": 0,
        "multimem_st": 0,
    }


def _parse_entry_body_sync_ops(
    stmts: list[_PtxStmt],
    *,
    prefer_ibgda_sys_acquire: bool = False,
) -> tuple[list[str], dict[str, int], list[str], list[str], list[str]]:
    """Parse sync operations from tokenized statements of a single ``.entry`` body."""
    tokens: list[str] = []
    counts = _empty_ptx_counts()
    all_gpu_sync_stmts: list[str] = []
    rogue_non_grid_gpu_stmts: list[str] = []
    rogue_cta_sync_stmts: list[str] = []

    pending_sys_fence = False
    pending_grid_barrier_atom: str | None = None

    for st in stmts:
        if not st.opcode:
            continue
        opcode = st.opcode
        operands = st.operands
        stmt = st.raw_stmt
        parts = opcode.split(".")
        base = parts[0]
        mods = set(parts[1:])

        # Flush pending grid-barrier atom on function exit without paired ld.acquire.gpu.
        if base in ("ret", "exit"):
            pending_sys_fence = False
            if pending_grid_barrier_atom is not None:
                rogue_non_grid_gpu_stmts.append(pending_grid_barrier_atom)
                pending_grid_barrier_atom = None
            continue

        # 0a. IBGDA / NVSHMEM device calls (P_M4 ProxyRdma ops)
        ibgda_tok = _classify_ibgda_call(opcode, operands)
        if ibgda_tok is not None:
            if ibgda_tok == "IBGDA_PUT_NBI":
                counts["ibgda_put_nbi"] += 1
                tokens.append(ibgda_tok)
            elif ibgda_tok == "IBGDA_QUIET":
                if not st.is_predicated:
                    counts["ibgda_quiet"] += 1
                    tokens.append(ibgda_tok)
            elif ibgda_tok == "IBGDA_SIGNAL":
                counts["ibgda_signal"] += 1
                tokens.append(ibgda_tok)
            pending_sys_fence = False
            continue

        # 0b. cp.async.bulk tracking (Hopper TMA async bulk copies)
        bulk_kind = _classify_cp_async_bulk(opcode, operands)
        if bulk_kind is not None:
            if bulk_kind == "commit":
                counts["cp_async_bulk_commit"] += 1
            elif bulk_kind == "wait":
                if not st.is_predicated:
                    counts["cp_async_bulk_wait"] += 1
            elif bulk_kind == "transfer":
                counts["cp_async_bulk_ops"] += 1
            pending_sys_fence = False
            continue

        # 0c. Hopper multimem payload ops (relaxed.sys payload traffic != sync acquire/release)
        if base == "multimem":
            if "ld_reduce" in mods:
                counts["multimem_ld_reduce"] += 1
            elif "st" in mods or "red" in mods:
                counts["multimem_st"] += 1
            pending_sys_fence = False
            continue

        # 1. Async proxy fences
        if _is_async_fence_global(opcode):
            if not st.is_predicated:
                counts["async_fence"] += 1
                tokens.append("ASYNC_FENCE")
            pending_sys_fence = False
            continue
        if _is_async_fence_shared(opcode):
            if not st.is_predicated:
                counts["async_fence_shared"] += 1
                tokens.append("ASYNC_FENCE_SHARED")
            pending_sys_fence = False
            continue

        # 2. System-scoped fences and release/acquire operations
        if (
            (base == "fence" and "sys" in mods and ("acq_rel" in mods or "sc" in mods))
            or opcode == "membar.sys"
        ):
            if not st.is_predicated:
                counts["fence_sys"] += 1
                pending_sys_fence = True
            else:
                pending_sys_fence = False
            continue

        if base == "st" and "sys" in mods and "release" in mods:
            counts["sys_release"] += 1
            tokens.append("SYS_RELEASE")
            pending_sys_fence = False
            continue

        if base == "st" and "sys" in mods and "relaxed" in mods and pending_sys_fence:
            counts["sys_release"] += 1
            tokens.append("SYS_RELEASE")
            pending_sys_fence = False
            continue

        if base == "red" and "sys" in mods and "release" in mods:
            counts["sys_release"] += 1
            tokens.append("SYS_RELEASE")
            pending_sys_fence = False
            continue

        if base == "atom" and "sys" in mods:
            matched_sys_atom = False
            if "release" in mods or "acq_rel" in mods:
                counts["sys_release"] += 1
                tokens.append("SYS_RELEASE")
                matched_sys_atom = True
            if "acquire" in mods or "acq_rel" in mods:
                counts["sys_acquire"] += 1
                tokens.append("SYS_ACQUIRE")
                matched_sys_atom = True
            if matched_sys_atom:
                pending_sys_fence = False
                continue

        if base == "ld" and "sys" in mods and "acquire" in mods:
            counts["sys_acquire"] += 1
            counts["ibgda_sys_acquire"] += 1
            tokens.append("IBGDA_SYS_ACQUIRE" if prefer_ibgda_sys_acquire else "SYS_ACQUIRE")
            pending_sys_fence = False
            continue

        # 3. Intra-CTA barrier (bar.sync 0)
        if _is_bar_sync_0(opcode, operands):
            if not st.is_predicated:
                counts["gpu_settle_cta"] += 1
                tokens.append("SETTLE_CTA")
            pending_sys_fence = False
            continue

        # 4. .gpu-scoped sync operations (grid barrier vs. rogue cross-GPU downgrade)
        if base == "atom" and "gpu" in mods:
            counts["gpu_sync_ops"] += 1
            all_gpu_sync_stmts.append(stmt)
            if "add" in mods and "release" in mods and not st.is_predicated:
                counts["gpu_atom_add_release"] += 1
                if pending_grid_barrier_atom is not None:
                    rogue_non_grid_gpu_stmts.append(pending_grid_barrier_atom)
                pending_grid_barrier_atom = stmt
            else:
                rogue_non_grid_gpu_stmts.append(stmt)
            pending_sys_fence = False
            continue

        if base == "ld" and "gpu" in mods and "acquire" in mods:
            counts["gpu_sync_ops"] += 1
            counts["gpu_ld_acquire"] += 1
            all_gpu_sync_stmts.append(stmt)
            if pending_grid_barrier_atom is not None and not st.is_predicated:
                counts["gpu_settle_grid"] += 1
                tokens.append("SETTLE_GRID")
                pending_grid_barrier_atom = None
            else:
                rogue_non_grid_gpu_stmts.append(stmt)
            pending_sys_fence = False
            continue

        if (
            (base == "st" and "gpu" in mods and ("release" in mods or "relaxed" in mods))
            or (base == "red" and "gpu" in mods)
            or (base == "fence" and "gpu" in mods)
            or opcode == "membar.gl"
        ):
            counts["gpu_sync_ops"] += 1
            all_gpu_sync_stmts.append(stmt)
            rogue_non_grid_gpu_stmts.append(stmt)
            pending_sys_fence = False
            continue

        # 5. Rogue .cta-scoped global/signal sync operations
        if (
            (base == "st" and "cta" in mods and "release" in mods)
            or (base == "ld" and "cta" in mods and "acquire" in mods)
            or (base in ("atom", "red") and "cta" in mods and "global" in mods)
            or (base == "fence" and "cta" in mods and "proxy" not in mods)
            or opcode == "membar.cta"
        ):
            counts["rogue_cta_sync_ops"] += 1
            rogue_cta_sync_stmts.append(stmt)
            pending_sys_fence = False
            continue

        if base == "bra":
            pending_sys_fence = False

    if pending_grid_barrier_atom is not None:
        rogue_non_grid_gpu_stmts.append(pending_grid_barrier_atom)

    return (
        tokens,
        counts,
        all_gpu_sync_stmts,
        rogue_non_grid_gpu_stmts,
        rogue_cta_sync_stmts,
    )


def parse_ptx_sync_ops(
    ptx_text: str,
    *,
    entry_point: str | None = None,
) -> tuple[list[str], dict[str, int], list[str], list[str], list[str]]:
    """Independently parse PTX sync instructions from a single isolated ``.entry``.

    Returns ``(tokens, counts, all_gpu_sync_stmts, rogue_non_grid_gpu_stmts, rogue_cta_sync_stmts)``.
    """
    _name, body_text = _select_ptx_entry_body(ptx_text, entry_point=entry_point)
    stmts = _tokenize_ptx_entry_body(body_text)
    return _parse_entry_body_sync_ops(stmts)


def _collapse_canonical_grid_barrier_scopes(stmts: list[_PtxStmt]) -> list[_PtxStmt]:
    """Collapse self-contained cooperative grid-barrier ``{ ... }`` inline-asm blocks
    into atomic ``SETTLE_CTA -> SETTLE_GRID -> SETTLE_CTA`` markers for CFG analysis.

    In CUDA/PTX CTA semantics, a canonical ``GridBarrierPrinter`` block:
      ``{ bar.sync 0; ... @%kgp bra KGRID_DONE; ... atom.add.release.gpu ...;
          KGRID_WAIT: ld.acquire.gpu ...; @%kgq bra KGRID_WAIT;
          KGRID_DONE: bar.sync 0; }``
    synchronizes every thread in the CTA on entry and reconverges every thread
    at ``KGRID_DONE: bar.sync 0`` only after thread 0 has completed the grid-wide
    atomic+acquire handshake. Collapsing it preserves sound CFG semantics without
    creating a spurious thread-0 vs non-thread-0 bypass path.
    """
    n = len(stmts)
    if n == 0:
        return stmts

    # Find contiguous [start, end) spans for each non-root scope ID.
    scope_spans: dict[int, tuple[int, int]] = {}
    for idx, st in enumerate(stmts):
        for sid in st.scope_stack:
            if sid == 0:
                continue
            if sid not in scope_spans:
                scope_spans[sid] = (idx, idx + 1)
            else:
                scope_spans[sid] = (scope_spans[sid][0], idx + 1)

    def _is_canonical_grid_scope(sid: int, start: int, end: int) -> bool:
        span = stmts[start:end]
        # Verify contiguous membership and collect labels defined in this scope.
        local_labels: dict[str, int] = {}
        for rel_i, st in enumerate(span):
            if sid not in st.scope_stack:
                return False
            for lb, def_sid in st.labels:
                if def_sid == sid:
                    local_labels[lb] = rel_i

        bar_positions: list[int] = []
        atom_pos: int | None = None
        ld_pos: int | None = None
        bra_targets: list[tuple[int, str]] = []

        for rel_i, st in enumerate(span):
            if not st.opcode:
                continue
            parts = st.opcode.split(".")
            base = parts[0]
            mods = set(parts[1:])

            # Disallow function exits, cross-GPU sys ops, async fences, bulk copies, or IBGDA calls inside.
            if base in ("ret", "exit"):
                return False
            if "sys" in mods or _is_async_fence_global(st.opcode) or _is_async_fence_shared(st.opcode):
                return False
            if _classify_cp_async_bulk(st.opcode, st.operands) is not None:
                return False
            if _classify_ibgda_call(st.opcode, st.operands) is not None:
                return False

            if _is_bar_sync_0(st.opcode, st.operands):
                if st.is_predicated:
                    return False
                bar_positions.append(rel_i)
            elif base == "atom" and "gpu" in mods and "add" in mods and "release" in mods:
                if st.is_predicated or atom_pos is not None:
                    return False
                atom_pos = rel_i
            elif base == "ld" and "gpu" in mods and "acquire" in mods:
                if st.is_predicated or ld_pos is not None:
                    return False
                ld_pos = rel_i
            elif base == "bra":
                m_tgt = _BRA_TARGET_RE.match(st.operands)
                if not m_tgt:
                    return False
                tgt = m_tgt.group(1)
                if tgt not in local_labels:
                    # Escaping branch out of the grid-barrier scope -> not self-contained!
                    return False
                bra_targets.append((rel_i, tgt))

        if atom_pos is None or ld_pos is None or not (atom_pos < ld_pos):
            return False
        if len(bar_positions) < 2:
            return False

        entry_bar = bar_positions[0]
        exit_bar = bar_positions[-1]
        if not (entry_bar < atom_pos < ld_pos < exit_bar):
            return False

        # Every branch inside must occur after entry_bar and before exit_bar;
        # any branch before atom_pos must jump directly to exit_bar (KGRID_DONE).
        for rel_i, tgt in bra_targets:
            tgt_pos = local_labels[tgt]
            if rel_i < entry_bar or rel_i >= exit_bar:
                return False
            if rel_i < atom_pos and tgt_pos != exit_bar:
                return False
            if tgt_pos > exit_bar:
                return False

        return True

    # Identify outermost canonical grid-barrier scopes (never overlapping).
    collapsed_ranges: list[tuple[int, int]] = []
    for sid, (start, end) in sorted(scope_spans.items(), key=lambda kv: (kv[1][0], -(kv[1][1] - kv[1][0]))):
        if any(s <= start and end <= e for s, e in collapsed_ranges):
            continue
        if _is_canonical_grid_scope(sid, start, end):
            collapsed_ranges.append((start, end))

    if not collapsed_ranges:
        return stmts

    collapsed_ranges.sort()
    out: list[_PtxStmt] = []
    cursor = 0
    for start, end in collapsed_ranges:
        out.extend(stmts[cursor:start])
        # Preserve outer scope stack of the parent scope.
        outer_scopes = tuple(s for s in stmts[start].scope_stack[:-1]) or (0,)
        out.append(
            _PtxStmt(
                labels=(),
                scope_stack=outer_scopes,
                opcode="__kcert_atomic_grid_barrier__",
                operands="",
                is_predicated=False,
                raw_stmt="__kcert_atomic_grid_barrier__",
            )
        )
        cursor = end
    out.extend(stmts[cursor:])
    return out


def _resolve_scoped_label(
    target: str,
    scope_stack: tuple[int, ...],
    label_to_idx: dict[str, int],
) -> int | None:
    """Resolve a PTX branch target outward through the active lexical scope stack."""
    for sid in reversed(scope_stack):
        key = f"s{sid}::{target}"
        if key in label_to_idx:
            return label_to_idx[key]
    return None


def _build_ptx_sync_cfg_from_stmts(
    raw_stmts: list[_PtxStmt],
    *,
    prefer_ibgda_sys_acquire: bool = False,
) -> tuple[list[list[str]], list[list[int]], list[list[str]]]:
    """Build a scoped basic-block CFG from tokenized statements of a single ``.entry``.

    Returns ``(block_tokens, block_edges, block_events)`` where ``block_events``
    includes ``"CP_ASYNC_BULK"`` markers alongside sync tokens for universal
    dataflow checking while ``block_tokens`` contains only canonical sync tokens.
    """
    stmts = _collapse_canonical_grid_barrier_scopes(raw_stmts)

    # Pass 1: Partition statements into basic blocks.
    raw_blocks: list[tuple[list[tuple[str, int]], list[_PtxStmt]]] = []
    cur_labels: list[tuple[str, int]] = []
    cur_insns: list[_PtxStmt] = []

    def _flush() -> None:
        nonlocal cur_labels, cur_insns
        if cur_labels or cur_insns:
            raw_blocks.append((cur_labels, cur_insns))
            cur_labels = []
            cur_insns = []

    for st in stmts:
        if st.labels:
            if cur_insns:
                _flush()
            cur_labels.extend(st.labels)
        if not st.opcode:
            continue
        cur_insns.append(st)
        base = st.opcode.split(".")[0]
        if base in ("bra", "ret", "exit"):
            _flush()
    _flush()

    blocks = [b for b in raw_blocks if b[0] or b[1]]
    if not blocks:
        return [], [], []

    # Map lexically scoped labels ("s<scope_id>::<label>") to basic block index.
    label_to_idx: dict[str, int] = {}
    for idx, (lbls, _insns) in enumerate(blocks):
        for raw_lb, def_sid in lbls:
            label_to_idx[f"s{def_sid}::{raw_lb}"] = idx

    num_blocks = len(blocks)
    block_edges: list[list[int]] = [[] for _ in range(num_blocks)]
    block_sets_grid_atom = [False] * num_blocks
    block_clears_grid_atom = [False] * num_blocks
    last_block_falls_off_end = False

    # Pass 2: Resolve scoped branch edges and identify per-block grid-atom gen/kill.
    for idx, (_lbls, insns) in enumerate(blocks):
        edges: list[int] = []
        uncond_term = False
        pending_grid_atom = False

        for st in insns:
            opcode = st.opcode
            parts = opcode.split(".")
            base = parts[0]
            mods = set(parts[1:])

            if base in ("ret", "exit"):
                pending_grid_atom = False
                block_clears_grid_atom[idx] = True
                if not st.is_predicated:
                    uncond_term = True
                continue
            if base == "bra":
                m_tgt = _BRA_TARGET_RE.match(st.operands)
                if m_tgt:
                    tgt_idx = _resolve_scoped_label(m_tgt.group(1), st.scope_stack, label_to_idx)
                    if tgt_idx is not None and tgt_idx not in edges:
                        edges.append(tgt_idx)
                if not st.is_predicated:
                    uncond_term = True
                continue
            if (
                base == "atom"
                and "gpu" in mods
                and "add" in mods
                and "release" in mods
                and not st.is_predicated
            ):
                pending_grid_atom = True
            elif (
                base == "ld"
                and "gpu" in mods
                and "acquire" in mods
                and not st.is_predicated
            ):
                pending_grid_atom = False
                block_clears_grid_atom[idx] = True

        if not uncond_term:
            if idx + 1 < num_blocks:
                if (idx + 1) not in edges:
                    edges.append(idx + 1)
            else:
                last_block_falls_off_end = True

        block_edges[idx] = edges
        block_sets_grid_atom[idx] = pending_grid_atom

    # Propagate pending grid-barrier atom across CFG edges (e.g., into KGRID_WAIT block).
    grid_atom_in = [False] * num_blocks
    grid_atom_out = list(block_sets_grid_atom)
    changed = True
    while changed:
        changed = False
        for src in range(num_blocks):
            if not grid_atom_out[src]:
                continue
            for dst in block_edges[src]:
                if dst == src:
                    continue
                if not grid_atom_in[dst]:
                    grid_atom_in[dst] = True
                    changed = True
                new_out = block_sets_grid_atom[dst] or (
                    grid_atom_in[dst] and not block_clears_grid_atom[dst]
                )
                if new_out and not grid_atom_out[dst]:
                    grid_atom_out[dst] = True
                    changed = True

    # Pass 3: Emit sync tokens and dataflow events per block.
    block_tokens: list[list[str]] = []
    block_events: list[list[str]] = []

    for idx, (_lbls, insns) in enumerate(blocks):
        toks: list[str] = []
        evts: list[str] = []
        pending_sys_fence = False
        pending_grid_atom = grid_atom_in[idx]

        for st in insns:
            opcode = st.opcode
            operands = st.operands
            if opcode == "__kcert_atomic_grid_barrier__":
                toks.extend(["SETTLE_CTA", "SETTLE_GRID", "SETTLE_CTA"])
                evts.extend(["SETTLE_CTA", "SETTLE_GRID", "SETTLE_CTA"])
                pending_sys_fence = False
                pending_grid_atom = False
                continue

            parts = opcode.split(".")
            base = parts[0]
            mods = set(parts[1:])

            if base in ("ret", "exit"):
                evts.append("KERNEL_EXIT")
                pending_sys_fence = False
                pending_grid_atom = False
                continue
            if base == "bra":
                pending_sys_fence = False
                continue

            ibgda_tok = _classify_ibgda_call(opcode, operands)
            if ibgda_tok is not None:
                toks.append(ibgda_tok)
                # Predicated IBGDA_QUIET does NOT unconditionally clear rdma_dirty on all paths.
                if ibgda_tok != "IBGDA_QUIET" or not st.is_predicated:
                    evts.append(ibgda_tok)
                pending_sys_fence = False
                continue

            bulk_kind = _classify_cp_async_bulk(opcode, operands)
            if bulk_kind is not None:
                if bulk_kind == "wait":
                    if not st.is_predicated:
                        evts.append("CP_ASYNC_BULK_WAIT")
                elif bulk_kind in ("commit", "transfer"):
                    evts.append("CP_ASYNC_BULK")
                pending_sys_fence = False
                continue

            if base == "multimem":
                if "st" in mods or "red" in mods:
                    evts.append("MULTIMEM_WRITE")
                pending_sys_fence = False
                continue

            if _is_async_fence_global(opcode):
                if not st.is_predicated:
                    toks.append("ASYNC_FENCE")
                    evts.append("ASYNC_FENCE")
                pending_sys_fence = False
            elif _is_async_fence_shared(opcode):
                if not st.is_predicated:
                    toks.append("ASYNC_FENCE_SHARED")
                    evts.append("ASYNC_FENCE_SHARED")
                pending_sys_fence = False
            elif (
                (base == "fence" and "sys" in mods and ("acq_rel" in mods or "sc" in mods))
                or opcode == "membar.sys"
            ):
                if not st.is_predicated:
                    evts.append("SYS_FENCE")
                    pending_sys_fence = True
                else:
                    pending_sys_fence = False
            elif base == "st" and "sys" in mods and "release" in mods:
                toks.append("SYS_RELEASE")
                evts.append("SYS_RELEASE")
                pending_sys_fence = False
            elif base == "st" and "sys" in mods and "relaxed" in mods:
                if pending_sys_fence:
                    toks.append("SYS_RELEASE")
                    evts.append("SYS_RELEASE")
                else:
                    evts.append("ST_RELAXED_SYS")
                pending_sys_fence = False
            elif base == "red" and "sys" in mods and "release" in mods:
                toks.append("SYS_RELEASE")
                evts.append("SYS_RELEASE")
                pending_sys_fence = False
            elif base == "atom" and "sys" in mods:
                if "release" in mods or "acq_rel" in mods:
                    toks.append("SYS_RELEASE")
                    evts.append("SYS_RELEASE")
                if "acquire" in mods or "acq_rel" in mods:
                    toks.append("SYS_ACQUIRE")
                    evts.append("SYS_ACQUIRE")
                pending_sys_fence = False
            elif base == "ld" and "sys" in mods and "acquire" in mods:
                toks.append("IBGDA_SYS_ACQUIRE" if prefer_ibgda_sys_acquire else "SYS_ACQUIRE")
                evts.append("SYS_ACQUIRE")
                pending_sys_fence = False
            elif _is_bar_sync_0(opcode, operands):
                if not st.is_predicated:
                    toks.append("SETTLE_CTA")
                    evts.append("SETTLE_CTA")
                pending_sys_fence = False
            elif base == "atom" and "gpu" in mods and "add" in mods and "release" in mods:
                if not st.is_predicated:
                    pending_grid_atom = True
                pending_sys_fence = False
            elif base == "ld" and "gpu" in mods and "acquire" in mods and pending_grid_atom:
                if not st.is_predicated:
                    toks.append("SETTLE_GRID")
                    evts.append("SETTLE_GRID")
                    pending_grid_atom = False
                pending_sys_fence = False

        if idx == num_blocks - 1 and last_block_falls_off_end:
            evts.append("KERNEL_EXIT")

        block_tokens.append(toks)
        block_events.append(evts)

    return block_tokens, block_edges, block_events


def _build_ptx_sync_cfg(
    ptx_text: str,
    *,
    entry_point: str | None = None,
) -> tuple[list[list[str]], list[list[int]]]:
    """Build a lexically scoped basic-block CFG of sync tokens from a single ``.entry``."""
    _name, body_text = _select_ptx_entry_body(ptx_text, entry_point=entry_point)
    stmts = _tokenize_ptx_entry_body(body_text)
    block_tokens, block_edges, _block_events = _build_ptx_sync_cfg_from_stmts(stmts)
    return block_tokens, block_edges


def _compress_sync_cfg_for_simple_paths(
    block_tokens: list[list[str]],
    block_edges: list[list[int]],
) -> tuple[list[list[str]], list[list[int]]]:
    """Soundly contract empty-token pass-through blocks with indegree <= 1 or
    outdegree <= 1 (and strip self-loops) while preserving the exact set of
    simple-path token sequences from entry block ``0``."""
    n = len(block_tokens)
    if n == 0:
        return [], []

    active = [True] * n
    succs: list[list[int]] = [
        [dst for dst in dict.fromkeys(edges) if dst != idx]
        for idx, edges in enumerate(block_edges)
    ]

    changed = True
    while changed:
        changed = False
        preds: list[list[int]] = [[] for _ in range(n)]
        for u in range(n):
            if not active[u]:
                continue
            for v in succs[u]:
                if active[v] and u != v:
                    preds[v].append(u)

        for u in range(1, n):
            if not active[u] or block_tokens[u]:
                continue
            u_preds = preds[u]
            u_succs = [v for v in succs[u] if active[v] and v != u]
            if len(u_preds) <= 1 or len(u_succs) <= 1:
                for p in u_preds:
                    new_s = [v for v in succs[p] if v != u]
                    for v in u_succs:
                        if v != p and v not in new_s:
                            new_s.append(v)
                    succs[p] = new_s
                active[u] = False
                succs[u] = []
                changed = True
                break

    # Keep only blocks reachable from entry 0.
    reachable: set[int] = set()
    q: deque[int] = deque([0])
    reachable.add(0)
    while q:
        u = q.popleft()
        for v in succs[u]:
            if active[v] and v not in reachable:
                reachable.add(v)
                q.append(v)

    ordered = sorted(reachable)
    remap = {old: new for new, old in enumerate(ordered)}
    comp_tokens = [list(block_tokens[old]) for old in ordered]
    comp_edges = [
        [remap[v] for v in succs[old] if v in remap and v != old]
        for old in ordered
    ]
    return comp_tokens, comp_edges


def _cfg_matches_sequence(
    block_tokens: list[list[str]],
    block_edges: list[list[int]],
    expected: list[str],
    *,
    max_steps: int = 200_000,
    allow_sys_acquire_as_ibgda: bool = False,
) -> bool:
    """Exact path-safe simple-path CFG matcher.

    Returns True iff there exists an acyclic (simple) CFG path from entry ``0``
    whose concatenated sync tokens contain ``expected`` as an ordered subsequence.

    Memoizes failed states on ``(bidx, eidx, path_mask & strict_reachable[bidx])``,
    which is mathematically exact (zero false negatives on reconvergent diamonds
    like ``B0 -> B2 -> B1``, and polynomial time on DAGs).
    """
    if not expected:
        return True
    if not block_tokens:
        return False

    comp_tokens, comp_edges = _compress_sync_cfg_for_simple_paths(block_tokens, block_edges)
    if not comp_tokens:
        return False

    num_nodes = len(comp_tokens)
    n_exp = len(expected)

    # Precompute bitmask of nodes strictly reachable (>= 1 edge) from each node.
    strict_reachable = [0] * num_nodes
    for start in range(num_nodes):
        mask = 0
        stack = list(comp_edges[start])
        while stack:
            cur = stack.pop()
            bit = 1 << cur
            if mask & bit:
                continue
            mask |= bit
            stack.extend(comp_edges[cur])
        strict_reachable[start] = mask

    failed_states: set[tuple[int, int, int]] = set()
    steps = 0

    def _dfs(bidx: int, eidx: int, path_mask: int) -> bool:
        nonlocal steps
        steps += 1
        if steps > max_steps:
            return False

        for tok in comp_tokens[bidx]:
            if eidx < n_exp and (
                tok == expected[eidx]
                or (
                    allow_sys_acquire_as_ibgda
                    and expected[eidx] == "IBGDA_SYS_ACQUIRE"
                    and tok == "SYS_ACQUIRE"
                )
            ):
                eidx += 1
        if eidx >= n_exp:
            return True

        relevant_visited = path_mask & strict_reachable[bidx]
        state = (bidx, eidx, relevant_visited)
        if state in failed_states:
            return False

        for nxt in comp_edges[bidx]:
            nxt_bit = 1 << nxt
            if not (path_mask & nxt_bit):
                if _dfs(nxt, eidx, path_mask | nxt_bit):
                    return True

        failed_states.add(state)
        return False

    return _dfs(0, 0, 1)


def _ptx_cfg_matches_sequence(
    ptx_text: str,
    expected: list[str],
    *,
    entry_point: str | None = None,
) -> bool:
    """Return True iff an acyclic CFG path from PTX entry matches ``expected`` in order."""
    if not expected:
        return True
    block_tokens, block_edges = _build_ptx_sync_cfg(ptx_text, entry_point=entry_point)
    return _cfg_matches_sequence(block_tokens, block_edges, expected)


def _extract_manifest_cfg_paths(
    entries: list[dict[str, Any]],
    *,
    max_paths: int = 64,
    collapse_identical_sibling_branches: bool = False,
) -> list[list[str]]:
    """Expand a sync manifest into per-CFG-path ordered token sequences.

    Two-sided ``if/else`` branches fork into separate CFG paths. One-sided
    branches (empty ``else``) keep their ``then`` tokens on the active path.
    When ``collapse_identical_sibling_branches=True``, runs of consecutive
    identical one-sided branches (such as peer-dispatch ``if (own == 0) T;
    if (own == 1) T;`` that LLVM folds into mutually exclusive CFG arms) keep a
    single copy of ``T`` on each acyclic path while static count checks still
    enforce all copies.
    """
    paths: list[list[str]] = [[]]
    prev_one_sided_then: list[list[str]] | None = None

    for entry in entries:
        kind = entry["kind"]
        if kind == "loop":
            prev_one_sided_then = None
            sub_paths = _extract_manifest_cfg_paths(
                entry.get("entries", []),
                max_paths=max_paths,
                collapse_identical_sibling_branches=collapse_identical_sibling_branches,
            )
            paths = [p + sp for p in paths for sp in sub_paths][:max_paths]
        elif kind == "branch":
            then_paths = _extract_manifest_cfg_paths(
                entry.get("then", []),
                max_paths=max_paths,
                collapse_identical_sibling_branches=collapse_identical_sibling_branches,
            )
            else_paths = _extract_manifest_cfg_paths(
                entry.get("else", []),
                max_paths=max_paths,
                collapse_identical_sibling_branches=collapse_identical_sibling_branches,
            )
            then_has = any(len(tp) > 0 for tp in then_paths)
            else_has = any(len(ep) > 0 for ep in else_paths)
            if then_has and else_has:
                prev_one_sided_then = None
                combined = then_paths + else_paths
                paths = [p + sp for p in paths for sp in combined][:max_paths]
            elif then_has:
                if (
                    collapse_identical_sibling_branches
                    and prev_one_sided_then is not None
                    and then_paths == prev_one_sided_then
                ):
                    continue
                prev_one_sided_then = then_paths
                paths = [p + sp for p in paths for sp in then_paths][:max_paths]
            elif else_has:
                prev_one_sided_then = None
                paths = [p + sp for p in paths for sp in else_paths][:max_paths]
        else:
            prev_one_sided_then = None
            tok = ATOMIC_MANIFEST_KIND_TO_TOKEN[kind]
            for p in paths:
                p.append(tok)
    return paths


@dataclass(frozen=True)
class _ManifestSafetyObligations:
    """Universal CFG safety obligations derived soundly from a ``sync_manifest``."""

    require_settle_before_sys_release: bool
    require_settle_after_acquire_before_release: bool
    require_grid_settle_before_sys_release: bool
    require_async_fence_before_sys_release: bool


def _analyze_manifest_safety_obligations(
    sync_manifest: list[dict[str, Any]],
) -> _ManifestSafetyObligations:
    """Abstractly interpret ``sync_manifest`` to compute universal safety invariants
    that MUST hold on every reachable PTX CFG path to any ``SYS_RELEASE``."""
    saw_release = False
    saw_release_after_acquire = False
    allow_unsettled_release = False
    allow_unsettled_post_acq_release = False
    allow_non_grid_settled_release = False
    allow_unfenced_release = False

    # State tuple: (may_lack_settle_entry, may_lack_settle_post_acq,
    #               may_lack_grid_settle, may_lack_async_fence, seen_any_acquire)
    def _join(
        a: tuple[bool, bool, bool, bool, bool],
        b: tuple[bool, bool, bool, bool, bool],
    ) -> tuple[bool, bool, bool, bool, bool]:
        return (a[0] or b[0], a[1] or b[1], a[2] or b[2], a[3] or b[3], a[4] or b[4])

    def _walk(
        entries: list[dict[str, Any]],
        state: tuple[bool, bool, bool, bool, bool],
    ) -> tuple[bool, bool, bool, bool, bool]:
        nonlocal saw_release, saw_release_after_acquire
        nonlocal allow_unsettled_release, allow_unsettled_post_acq_release
        nonlocal allow_non_grid_settled_release, allow_unfenced_release

        lacks_settle, lacks_post_acq, lacks_grid, lacks_async, seen_acq = state

        for entry in entries:
            kind = entry["kind"]
            if kind == "gpu_settle_cta":
                lacks_settle = False
                lacks_post_acq = False
            elif kind == "gpu_settle_grid":
                lacks_settle = False
                lacks_post_acq = False
                lacks_grid = False
            elif kind == "async_fence":
                lacks_async = False
            elif kind in ("sys_acquire", "exit_acquire"):
                lacks_post_acq = True
                seen_acq = True
            elif kind in ("sys_release", "exit_release"):
                saw_release = True
                if lacks_settle:
                    allow_unsettled_release = True
                if seen_acq:
                    saw_release_after_acquire = True
                if lacks_post_acq:
                    allow_unsettled_post_acq_release = True
                if lacks_grid:
                    allow_non_grid_settled_release = True
                if lacks_async:
                    allow_unfenced_release = True
            elif kind == "branch":
                cur = (lacks_settle, lacks_post_acq, lacks_grid, lacks_async, seen_acq)
                st_then = _walk(entry.get("then", []), cur)
                st_else = _walk(entry.get("else", []), cur)
                lacks_settle, lacks_post_acq, lacks_grid, lacks_async, seen_acq = _join(
                    st_then, st_else
                )
            elif kind == "loop":
                body = entry.get("entries", [])
                pre = (lacks_settle, lacks_post_acq, lacks_grid, lacks_async, seen_acq)
                # 2-pass monotonic fixed point over loop body (covers 0, 1, and >=2 iterations).
                st_iter1 = _walk(body, pre)
                st_head = _join(pre, st_iter1)
                st_iter2 = _walk(body, st_head)
                lacks_settle, lacks_post_acq, lacks_grid, lacks_async, seen_acq = _join(
                    pre, st_iter2
                )

        return (lacks_settle, lacks_post_acq, lacks_grid, lacks_async, seen_acq)

    _walk(sync_manifest, (True, False, True, True, False))

    return _ManifestSafetyObligations(
        require_settle_before_sys_release=saw_release and not allow_unsettled_release,
        require_settle_after_acquire_before_release=(
            saw_release_after_acquire and not allow_unsettled_post_acq_release
        ),
        require_grid_settle_before_sys_release=saw_release and not allow_non_grid_settled_release,
        require_async_fence_before_sys_release=saw_release and not allow_unfenced_release,
    )


_StateT = TypeVar("_StateT")
_UNVISITED: Any = object()


def _compute_reachable_blocks(block_edges: list[list[int]]) -> list[bool]:
    """Return a boolean mask of CFG blocks reachable from entry block ``0``."""
    n = len(block_edges)
    if n == 0:
        return []
    reachable = [False] * n
    rq: deque[int] = deque([0])
    reachable[0] = True
    while rq:
        u = rq.popleft()
        for v in block_edges[u]:
            if not reachable[v]:
                reachable[v] = True
                rq.append(v)
    return reachable


def _check_monotone_cfg_invariant(
    block_events: list[list[str]],
    block_edges: list[list[int]],
    *,
    bottom: _StateT,
    entry_state: _StateT,
    join: Callable[[_StateT, _StateT], _StateT],
    transfer: Callable[[_StateT, str], _StateT],
    is_violation: Callable[[_StateT, str], bool],
    reachable: list[bool] | None = None,
) -> bool:
    """Generic monotone forward CFG fixed-point worklist invariant checker.

    Computes the least fixed point over reachable blocks starting from
    ``entry_state`` at block ``0`` (using an explicit unvisited sentinel for
    all other blocks so unvisited/unreachable blocks are never evaluated on
    arbitrary lattices), applying ``transfer(state, ev)`` across each block's
    events and joining into successors with ``join``. Returns ``True``
    immediately if ``is_violation(state, ev)`` holds at any reachable event.
    """
    n = len(block_events)
    if n == 0:
        return False

    reach = reachable if reachable is not None else _compute_reachable_blocks(block_edges)
    if not reach[0]:
        return False
    state_in: list[Any] = [_UNVISITED] * n
    state_in[0] = entry_state
    worklist: deque[int] = deque([0])
    in_queue: set[int] = {0}

    while worklist:
        b = worklist.popleft()
        in_queue.discard(b)
        state: _StateT = state_in[b]
        for ev in block_events[b]:
            if is_violation(state, ev):
                return True
            state = transfer(state, ev)
        for nxt in block_edges[b]:
            if not reach[nxt]:
                continue
            prev = state_in[nxt]
            if prev is _UNVISITED:
                state_in[nxt] = state
                if nxt not in in_queue:
                    worklist.append(nxt)
                    in_queue.add(nxt)
            else:
                joined = join(prev, state)
                if joined != prev:
                    state_in[nxt] = joined
                    if nxt not in in_queue:
                        worklist.append(nxt)
                        in_queue.add(nxt)

    return False


def _manifest_allows_cta_leader_quiet(sync_manifest: list[dict[str, Any]]) -> bool:
    """Return True iff ``sync_manifest`` explicitly models a CTA-leader quiet pattern:
    ``gpu_settle_cta`` -> one-sided ``branch`` containing ``ibgda_quiet`` ->
    reconvergent ``gpu_settle_cta`` (CUDA ``if (tid == 0) { quiet(); ... } bar.sync 0;``).
    """

    def _contains_quiet(entries: list[dict[str, Any]]) -> bool:
        for e in entries:
            k = e["kind"]
            if k == "ibgda_quiet":
                return True
            if k == "branch":
                if _contains_quiet(e.get("then", [])) or _contains_quiet(e.get("else", [])):
                    return True
            elif k == "loop":
                if _contains_quiet(e.get("entries", [])):
                    return True
        return False

    def _walk(
        entries: list[dict[str, Any]],
        saw_pre_settle: bool,
        saw_leader_quiet_branch: bool,
    ) -> tuple[bool, bool, bool]:
        found = False
        for e in entries:
            k = e["kind"]
            if k == "gpu_settle_cta":
                if saw_leader_quiet_branch:
                    found = True
                    saw_leader_quiet_branch = False
                saw_pre_settle = True
            elif k == "branch":
                th = e.get("then", [])
                el = e.get("else", [])
                if saw_pre_settle and (
                    (_contains_quiet(th) and not el) or (_contains_quiet(el) and not th)
                ):
                    saw_leader_quiet_branch = True
                f_t, sp_t, sl_t = _walk(th, saw_pre_settle, saw_leader_quiet_branch)
                f_e, sp_e, sl_e = _walk(el, saw_pre_settle, saw_leader_quiet_branch)
                found = found or f_t or f_e
                saw_pre_settle = saw_pre_settle or sp_t or sp_e
                saw_leader_quiet_branch = saw_leader_quiet_branch or sl_t or sl_e
            elif k == "loop":
                f_l, sp_l, sl_l = _walk(e.get("entries", []), saw_pre_settle, saw_leader_quiet_branch)
                found = found or f_l
                saw_pre_settle = saw_pre_settle or sp_l
                saw_leader_quiet_branch = saw_leader_quiet_branch or sl_l
        return found, saw_pre_settle, saw_leader_quiet_branch

    found, _sp, _sl = _walk(sync_manifest, False, False)
    return found


def _find_cta_leader_quiet_reconverge_blocks(
    block_events: list[list[str]],
    block_edges: list[list[int]],
    reachable: list[bool],
) -> set[int]:
    """Identify ``SETTLE_CTA`` blocks that soundly reconverge a CTA-leader
    ``if (tid == 0) { kcert_ibgda_quiet(); ... } bar.sync 0;`` pattern.

    A ``SETTLE_CTA`` block ``w`` is returned iff there exists a reachable
    ``SETTLE_CTA`` fork block ``u`` (with >= 2 successors) where:
      - one successor ``v_q`` executes unpredicated ``IBGDA_QUIET`` on every
        path to ``w`` (with no subsequent ``IBGDA_PUT_NBI`` and no unquieted
        ``KERNEL_EXIT``), AND
      - no ``IBGDA_PUT_NBI`` occurs along any path from ``u``'s successors
        before reaching ``w``.
    """
    n = len(block_events)
    reconverge: set[int] = set()
    settle_blocks = {b for b in range(n) if reachable[b] and "SETTLE_CTA" in block_events[b]}
    if not settle_blocks:
        return reconverge

    for u in settle_blocks:
        succs = [v for v in block_edges[u] if reachable[v]]
        if len(succs) < 2:
            continue
        # Fork block u must not emit a new IBGDA_PUT_NBI after its last SETTLE_CTA
        # (otherwise threads could enter the leader quiet arm before that put settles).
        last_settle_u = max(i for i, e in enumerate(block_events[u]) if e == "SETTLE_CTA")
        if "IBGDA_PUT_NBI" in block_events[u][last_settle_u + 1 :]:
            continue

        # Check whether any IBGDA_PUT_NBI is reachable from u's successors
        # before hitting a SETTLE_CTA block.
        for v_q in succs:
            # Forward monotone dataflow from v_q tracking whether IBGDA_QUIET
            # is still pending (True = unquieted, False = quieted).
            st_in: list[Any] = [_UNVISITED] * n
            st_in[v_q] = True
            wl: deque[int] = deque([v_q])
            in_q: set[int] = {v_q}
            quiet_arm_exited_dirty = False

            while wl:
                b = wl.popleft()
                in_q.discard(b)
                dirty = bool(st_in[b])
                for ev in block_events[b]:
                    if ev == "IBGDA_QUIET":
                        dirty = False
                    elif ev == "IBGDA_PUT_NBI":
                        dirty = True
                    elif ev == "KERNEL_EXIT" and dirty:
                        quiet_arm_exited_dirty = True
                # Stop propagating past a reconvergent SETTLE_CTA block != u
                if b != u and b in settle_blocks:
                    continue
                for nxt in block_edges[b]:
                    if not reachable[nxt] or nxt == u:
                        continue
                    prev = st_in[nxt]
                    if prev is _UNVISITED:
                        st_in[nxt] = dirty
                        if nxt not in in_q:
                            wl.append(nxt)
                            in_q.add(nxt)
                    else:
                        joined = bool(prev) or dirty
                        if joined != prev:
                            st_in[nxt] = joined
                            if nxt not in in_q:
                                wl.append(nxt)
                                in_q.add(nxt)

            if quiet_arm_exited_dirty:
                continue

            # Candidate reconvergence blocks w: visited from v_q with st_in[w] == False
            # and NO IBGDA_PUT_NBI before w's first SETTLE_CTA.
            cand_w = [
                w
                for w in settle_blocks
                if w != u
                and st_in[w] is False
                and "IBGDA_PUT_NBI" not in block_events[w][: block_events[w].index("SETTLE_CTA")]
            ]
            if not cand_w:
                continue

            # Verify no sibling arm issues a new IBGDA_PUT_NBI or exits before reaching w,
            # and restrict reconvergence to candidate blocks actually visited by the sibling arm.
            put_on_sibling = False
            vis_sib: set[int] = set()
            q_sib: deque[int] = deque(s for s in succs if s != v_q)
            while q_sib:
                b = q_sib.popleft()
                if b in vis_sib:
                    continue
                vis_sib.add(b)
                if b != u and b in settle_blocks:
                    first_settle_b = block_events[b].index("SETTLE_CTA")
                    if "IBGDA_PUT_NBI" in block_events[b][:first_settle_b]:
                        put_on_sibling = True
                        break
                    continue
                if "IBGDA_PUT_NBI" in block_events[b] or "KERNEL_EXIT" in block_events[b]:
                    put_on_sibling = True
                    break
                for nxt in block_edges[b]:
                    if reachable[nxt] and nxt != u and nxt not in vis_sib:
                        q_sib.append(nxt)

            if not put_on_sibling:
                reconverge.update(w for w in cand_w if w in vis_sib)

    return reconverge


def _check_ptx_cfg_safety(
    sync_manifest: list[dict[str, Any]],
    manifest_counts: dict[str, int],
    ptx_counts: dict[str, int],
    block_events: list[list[str]],
    block_edges: list[list[int]],
) -> list[str]:
    """Run universal fixed-point CFG safety checks via ``_check_monotone_cfg_invariant``."""
    violations: list[str] = []
    if not block_events:
        return violations

    reachable = _compute_reachable_blocks(block_edges)
    obligations = _analyze_manifest_safety_obligations(sync_manifest)

    def _taint_violates(
        *,
        entry_tainted: bool,
        set_on: frozenset[str],
        clear_on: frozenset[str],
        violate_on: frozenset[str],
    ) -> bool:
        return _check_monotone_cfg_invariant(
            block_events,
            block_edges,
            bottom=False,
            entry_state=entry_tainted,
            join=lambda a, b: a or b,
            transfer=lambda s, ev: (
                False if ev in clear_on else (True if ev in set_on else s)
            ),
            is_violation=lambda s, ev: s and ev in violate_on,
            reachable=reachable,
        )

    # 1. Unsettled release checks (entry -> SYS_RELEASE, acquire -> SYS_RELEASE, grid settle)
    _settle_checks = (
        (
            obligations.require_settle_before_sys_release,
            True,
            frozenset(),
            frozenset({"SETTLE_CTA", "SETTLE_GRID"}),
            "PTX CFG safety violation: reachable path executes SYS_RELEASE before "
            "required SETTLE_CTA/SETTLE_GRID (manifest sync order violated or "
            "conditional bar.sync 0 bypass)",
        ),
        (
            obligations.require_settle_after_acquire_before_release
            and manifest_counts["total_sys_acquires"] > 0,
            False,
            frozenset({"SYS_ACQUIRE"}),
            frozenset({"SETTLE_CTA", "SETTLE_GRID"}),
            "PTX CFG safety violation: reachable path executes SYS_RELEASE after "
            "SYS_ACQUIRE without an intervening SETTLE_CTA/SETTLE_GRID "
            "(conditional settle bypass)",
        ),
        (
            obligations.require_grid_settle_before_sys_release,
            True,
            frozenset(),
            frozenset({"SETTLE_GRID"}),
            "PTX CFG safety violation: reachable path executes SYS_RELEASE before "
            "required SETTLE_GRID (manifest sync order violated)",
        ),
        # 2. Unfenced async release check (entry -> SYS_RELEASE without ASYNC_FENCE)
        (
            obligations.require_async_fence_before_sys_release,
            True,
            frozenset(),
            frozenset({"ASYNC_FENCE"}),
            "PTX CFG safety violation: reachable path executes SYS_RELEASE before "
            "required ASYNC_FENCE (manifest sync order violated)",
        ),
    )
    for enabled, entry_tainted, set_on, clear_on, msg in _settle_checks:
        if enabled and _taint_violates(
            entry_tainted=entry_tainted,
            set_on=set_on,
            clear_on=clear_on,
            violate_on=frozenset({"SYS_RELEASE"}),
        ):
            violations.append(msg)

    # 3. Unwaited / unfenced cp.async.bulk before ASYNC_FENCE / SYS_RELEASE
    # Always run whenever PTX contains any cp.async.bulk ops (even if
    # manifest_counts["async_fence"] == 0).
    has_bulk = (
        ptx_counts["cp_async_bulk_ops"] > 0
        or ptx_counts["cp_async_bulk_commit"] > 0
        or ptx_counts["cp_async_bulk_wait"] > 0
    )
    if has_bulk:
        if ptx_counts["cp_async_bulk_wait"] < ptx_counts["cp_async_bulk_commit"]:
            violations.append(
                f"PTX cp.async.bulk.wait_group ({ptx_counts['cp_async_bulk_wait']}) < "
                f"cp.async.bulk.commit_group ({ptx_counts['cp_async_bulk_commit']})"
            )
        elif ptx_counts["cp_async_bulk_ops"] > 0 and ptx_counts["cp_async_bulk_wait"] < 1:
            violations.append(
                "PTX contains cp.async.bulk transfer(s) without cp.async.bulk.wait_group"
            )
        if _taint_violates(
            entry_tainted=False,
            set_on=frozenset({"CP_ASYNC_BULK"}),
            clear_on=frozenset({"CP_ASYNC_BULK_WAIT"}),
            violate_on=frozenset({"ASYNC_FENCE", "SYS_RELEASE"}),
        ):
            violations.append(
                "PTX CFG safety violation: reachable path executes ASYNC_FENCE/SYS_RELEASE "
                "after cp.async.bulk without an intervening cp.async.bulk.wait_group"
            )
        if _taint_violates(
            entry_tainted=False,
            set_on=frozenset({"CP_ASYNC_BULK", "CP_ASYNC_BULK_WAIT"}),
            clear_on=frozenset({"ASYNC_FENCE"}),
            violate_on=frozenset({"SYS_RELEASE"}),
        ):
            violations.append(
                "PTX CFG safety violation: reachable path executes SYS_RELEASE after "
                "cp.async.bulk without an intervening fence.proxy.async.global / "
                "fence.proxy.async (manifest sync order violated)"
            )

    # 4. Universal P_M4 (ProxyRdma ordering) CFG dataflow check:
    # IBGDA_PUT_NBI sets rdma_dirty=True; ONLY unpredicated IBGDA_QUIET clears
    # rdma_dirty=False before IBGDA_SIGNAL. SETTLE_CTA, SETTLE_GRID, ASYNC_FENCE,
    # membar.sys, and fence.sc.sys do NOT clear rdma_dirty (enforcing
    # ProxyRdma != ProxyGeneric and ProxyRdma != ProxyTmaAsync).
    # In addition, exiting a kernel (KERNEL_EXIT via ret/exit/fallthrough) with
    # unquieted in-flight RDMA writes is rejected fail-closed.
    if (
        ptx_counts["ibgda_put_nbi"] > 0
        or manifest_counts["ibgda_put_nbi"] > 0
        or ptx_counts["ibgda_signal"] > 0
        or manifest_counts["ibgda_signal"] > 0
    ):
        if _taint_violates(
            entry_tainted=False,
            set_on=frozenset({"IBGDA_PUT_NBI"}),
            clear_on=frozenset({"IBGDA_QUIET"}),
            violate_on=frozenset({"IBGDA_SIGNAL"}),
        ):
            violations.append(
                "P_M4 violation: IBGDA_SIGNAL reachable after IBGDA_PUT_NBI "
                "without intervening IBGDA_QUIET"
            )

        reconverge_blocks: set[int] = set()
        if _manifest_allows_cta_leader_quiet(sync_manifest):
            reconverge_blocks = _find_cta_leader_quiet_reconverge_blocks(
                block_events, block_edges, reachable
            )

        if reconverge_blocks:
            exit_block_events: list[list[str]] = []
            for idx, evs in enumerate(block_events):
                if idx in reconverge_blocks:
                    aug: list[str] = []
                    injected = False
                    for ev in evs:
                        aug.append(ev)
                        if ev == "SETTLE_CTA" and not injected:
                            aug.append("CTA_QUIET_RECONVERGE")
                            injected = True
                    exit_block_events.append(aug)
                else:
                    exit_block_events.append(evs)
            exit_violates = _check_monotone_cfg_invariant(
                exit_block_events,
                block_edges,
                bottom=False,
                entry_state=False,
                join=lambda a, b: a or b,
                transfer=lambda s, ev: (
                    False
                    if ev in ("IBGDA_QUIET", "CTA_QUIET_RECONVERGE")
                    else (True if ev == "IBGDA_PUT_NBI" else s)
                ),
                is_violation=lambda s, ev: s and ev in ("IBGDA_SIGNAL", "KERNEL_EXIT"),
                reachable=reachable,
            )
        else:
            exit_violates = _taint_violates(
                entry_tainted=False,
                set_on=frozenset({"IBGDA_PUT_NBI"}),
                clear_on=frozenset({"IBGDA_QUIET"}),
                violate_on=frozenset({"IBGDA_SIGNAL", "KERNEL_EXIT"}),
            )

        if exit_violates:
            violations.append(
                "P_M4 violation: KERNEL_EXIT reachable after IBGDA_PUT_NBI "
                "without intervening IBGDA_QUIET"
            )

    # 5. Hopper multimem.st / multimem.red global payload write ordering check:
    # multimem.st.relaxed.sys is payload traffic (NOT a release signal) and sets
    # dirty_global_write=True so signaling still requires fence.acq_rel.sys /
    # st.release.sys (and CTA/grid settle when required by the manifest).
    if ptx_counts.get("multimem_st", 0) > 0:
        if _taint_violates(
            entry_tainted=False,
            set_on=frozenset({"MULTIMEM_WRITE"}),
            clear_on=frozenset({"SYS_FENCE", "SYS_RELEASE"}),
            violate_on=frozenset({"ST_RELAXED_SYS"}),
        ):
            violations.append(
                "PTX CFG safety violation: reachable unfenced st.relaxed.sys after "
                "multimem.st/red without intervening fence.acq_rel.sys / st.release.sys"
            )
        if obligations.require_settle_before_sys_release and _taint_violates(
            entry_tainted=False,
            set_on=frozenset({"MULTIMEM_WRITE"}),
            clear_on=frozenset({"SETTLE_CTA", "SETTLE_GRID"}),
            violate_on=frozenset({"SYS_RELEASE"}),
        ):
            violations.append(
                "PTX CFG safety violation: reachable SYS_RELEASE after multimem.st/red "
                "without intervening SETTLE_CTA/SETTLE_GRID"
            )

    return violations


# ---------------------------------------------------------------------------
# Dual-format SASS Parser, Entry Isolator, CFG Builder, & Monotone Verifier
# ---------------------------------------------------------------------------

_SASS_CUOBJDUMP_FN_RE = re.compile(r"^\s*Function\s*:\s*([A-Za-z0-9_.$]+)\s*$")
_SASS_NVDISASM_FN_RE = re.compile(r"^\s*\.text\.([A-Za-z0-9_.$]+)\s*:\s*$")
_SASS_SECTION_BOUNDARY_RE = re.compile(
    r"^\s*(?:\.section\b|code\s+for\s+sm_|//[-=]{4,})"
)
_SASS_LABEL_LINE_RE = re.compile(r"^\s*([A-Za-z_.$][A-Za-z0-9_.$]*)\s*:\s*$")
_SASS_HEX_CONT_RE = re.compile(r"^\s*/\*\s*0x[0-9a-fA-F]+\s*\*/\s*$")
_SASS_PC_INSN_RE = re.compile(
    r"^\s*/\*\s*([0-9a-fA-F]+)\s*\*/\s*\{?\s*(?:(@!?U?P(?:T|\d+))\s+)?([A-Z][A-Z0-9_.]*)(?:\s+([^;]*?))?\s*;.*"
)
_SASS_NOPC_INSN_RE = re.compile(
    r"^\s*\{?\s*(?:(@!?U?P(?:T|\d+))\s+)?([A-Z][A-Z0-9_.]*)(?:\s+([^;]*?))?\s*;.*"
)
_SASS_BRA_LABEL_RE = re.compile(r"`\(\s*([A-Za-z_.$][A-Za-z0-9_.$]*)\s*\)")
_SASS_BRA_HEX_RE = re.compile(r"\b0x([0-9a-fA-F]+)\b")
_SASS_MEMBAR_SYS_RE = re.compile(r"^MEMBAR(?:\.[A-Z0-9_]+)*\.SYS$")
_SASS_BAR_SYNC_RE = re.compile(r"^BAR\.SYNC(?:\.[A-Z0-9_]+)*$")
_SASS_FULL_CTA_BAR_OPERAND_RE = re.compile(r"^(?:0x0+|0)$", re.IGNORECASE)
_SASS_INDIRECT_BRANCH_PREFIXES = ("BRX", "BRXU", "JMP", "JMX", "JMXU")
_SASS_PRED_REG_RE = re.compile(r"\b(U?P\d+)\b")
_SASS_PRED_WRITER_PREFIXES = (
    "ISETP",
    "FSETP",
    "DSETP",
    "HSETP",
    "PSETP",
    "PLOP3",
    "UISETP",
    "UPLOP3",
    "CSET",
    "R2P",
    "UR2UP",
    "ATOM",
    "VSETP",
)


@dataclass(frozen=True)
class _SassInsn:
    """Single parsed SASS instruction."""

    pc: int
    predicate: str | None
    opcode: str
    operands: str
    labels: tuple[str, ...] = ()
    aliased_pcs: tuple[int, ...] = ()


@dataclass(frozen=True)
class _SassCfg:
    """Basic-block control-flow graph parsed from an isolated SASS kernel."""

    blocks: list[list[_SassInsn]]
    edges: list[list[int]]
    has_exit: list[bool]
    reachable: list[bool]
    indirect_branch_insns: tuple[tuple[int, _SassInsn], ...] = ()
    unresolved_branch_insns: tuple[tuple[int, _SassInsn], ...] = ()


def extract_sass_functions(sass_text: str) -> list[tuple[str, str]]:
    """Extract ``(function_name, function_body)`` pairs from either
    ``cuobjdump --dump-sass`` (``Function : <name>``) or
    ``nvdisasm --print-code`` (``.text.<name>:``) output."""
    functions: list[tuple[str, str]] = []
    cur_name: str | None = None
    cur_lines: list[str] = []

    def _flush() -> None:
        nonlocal cur_name, cur_lines
        if cur_name is not None:
            functions.append((cur_name, "\n".join(cur_lines)))
            cur_name = None
            cur_lines = []

    for line in sass_text.splitlines():
        m_cu = _SASS_CUOBJDUMP_FN_RE.match(line)
        if m_cu:
            _flush()
            cur_name = m_cu.group(1)
            continue
        m_nv = _SASS_NVDISASM_FN_RE.match(line)
        if m_nv:
            _flush()
            cur_name = m_nv.group(1)
            continue
        if _SASS_SECTION_BOUNDARY_RE.match(line):
            _flush()
            continue
        if cur_name is not None:
            cur_lines.append(line)

    _flush()
    return functions


def _select_sass_function_body(
    sass_text: str,
    *,
    entry_point: str | None = None,
    ptx_entry_name: str | None = None,
) -> tuple[str | None, str]:
    """Isolate the target kernel body from ``sass_text``.

    Fail-closed when ``sass_text`` contains function headers and ``entry_point``
    is missing or ambiguous. Headerless synthetic SASS snippets are returned verbatim.
    """
    functions = extract_sass_functions(sass_text)
    if not functions:
        return None, sass_text

    if entry_point is not None:
        matched = [(name, body) for name, body in functions if name == entry_point]
        if not matched:
            found = [name for name, _ in functions]
            raise ValueError(
                f"SASS does not contain requested function {entry_point!r} (found: {found})"
            )
        if len(matched) > 1:
            raise ValueError(f"SASS contains duplicate function definitions for {entry_point!r}")
        return matched[0]

    if ptx_entry_name is not None:
        matched = [(name, body) for name, body in functions if name == ptx_entry_name]
        if len(matched) == 1:
            return matched[0]

    if len(functions) == 1:
        return functions[0]

    found = [name for name, _ in functions]
    raise ValueError(
        f"SASS contains multiple functions ({found}); "
        f"specify entry_point to prevent cross-kernel sync merging"
    )


def _parse_sass_instructions(func_body: str) -> list[_SassInsn]:
    """Parse an isolated SASS function body into normalized ``_SassInsn`` items.

    Strips ``/* 0x... */`` hex encoding comments, ignores pure hex continuation
    lines, ``NOP``s, and dead ``@!PT`` / ``@!UPT`` instructions (while preserving
    their PC/label targets on the next live instruction), and normalizes
    ``@PT`` / ``@UPT`` to unpredicated ``None``.
    """
    insns: list[_SassInsn] = []
    pending_labels: list[str] = []
    pending_pcs: list[int] = []
    next_synth_pc = 0

    for raw_line in func_body.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if _SASS_HEX_CONT_RE.match(line):
            continue
        if line.startswith("//") or line.startswith("...."):
            continue
        if _SASS_CUOBJDUMP_FN_RE.match(line) or _SASS_NVDISASM_FN_RE.match(line):
            continue

        # Directives such as .headerflags, .section, .align, .global, .type, .size, .other
        if line.startswith(".") and not _SASS_LABEL_LINE_RE.match(line):
            continue

        m_lbl = _SASS_LABEL_LINE_RE.match(line)
        if m_lbl:
            lbl = m_lbl.group(1)
            if not lbl.startswith(".text."):
                pending_labels.append(lbl)
            continue

        # Strip inline // comments if present outside directives
        code_line = raw_line.split("//", 1)[0]
        m_pc = _SASS_PC_INSN_RE.match(code_line)
        if m_pc:
            pc = int(m_pc.group(1), 16)
            pred = m_pc.group(2)
            opcode = m_pc.group(3)
            operands = (m_pc.group(4) or "").strip()
            next_synth_pc = max(next_synth_pc, pc + 0x10)
        else:
            # Skip non-instruction header lines
            if code_line.lstrip().startswith(("code ", "Function", ".")):
                continue
            m_nopc = _SASS_NOPC_INSN_RE.match(code_line)
            if not m_nopc:
                continue
            pc = next_synth_pc
            next_synth_pc += 0x10
            pred = m_nopc.group(1)
            opcode = m_nopc.group(2)
            operands = (m_nopc.group(3) or "").strip()

        # Strip any residual /* 0x... */ comment inside operands
        operands = re.sub(r"/\*.*?\*/", "", operands).strip().rstrip("}").strip()

        # Normalize predicate: @PT / @UPT is unconditionally true; @!PT / @!UPT is dead.
        if pred in ("@PT", "@UPT"):
            pred = None
        elif pred in ("@!PT", "@!UPT"):
            pending_pcs.append(pc)
            continue

        # Ignore NOP instructions while keeping their PC/labels anchored to next live insn.
        if opcode == "NOP" or opcode.startswith("NOP."):
            pending_pcs.append(pc)
            continue

        insns.append(
            _SassInsn(
                pc=pc,
                predicate=pred,
                opcode=opcode,
                operands=operands,
                labels=tuple(pending_labels),
                aliased_pcs=tuple(pending_pcs),
            )
        )
        pending_labels.clear()
        pending_pcs.clear()

    return insns


def _is_sass_branch(opcode: str) -> bool:
    return opcode == "BRA" or opcode.startswith("BRA.")


def _is_sass_indirect_branch(opcode: str) -> bool:
    for pfx in _SASS_INDIRECT_BRANCH_PREFIXES:
        if opcode == pfx or opcode.startswith(pfx + "."):
            return True
    return False


def _is_sass_exit_or_ret(opcode: str) -> bool:
    return (
        opcode == "EXIT"
        or opcode.startswith("EXIT.")
        or opcode == "RET"
        or opcode.startswith("RET.")
    )


def _resolve_sass_branch_target(
    operands: str,
    pc_to_idx: dict[int, int],
    label_to_idx: dict[str, int],
) -> int | None:
    """Resolve a SASS ``BRA`` target from either ``nvdisasm`` labels or ``cuobjdump`` hex PCs."""
    m_lbl = _SASS_BRA_LABEL_RE.search(operands)
    if m_lbl:
        return label_to_idx.get(m_lbl.group(1))
    # Direct label token (e.g. `.L_x_7` or `L_LOOP`)
    for tok in re.split(r"[\s,()`]+", operands):
        if tok and tok in label_to_idx:
            return label_to_idx[tok]
    m_hex = _SASS_BRA_HEX_RE.search(operands)
    if m_hex:
        return pc_to_idx.get(int(m_hex.group(1), 16))
    return None


def _build_sass_cfg_from_insns(insns: list[_SassInsn]) -> _SassCfg:
    """Partition parsed SASS instructions into basic blocks, directed edges, and reachability."""
    n = len(insns)
    if n == 0:
        return _SassCfg(blocks=[], edges=[], has_exit=[], reachable=[])

    pc_to_idx: dict[int, int] = {}
    label_to_idx: dict[str, int] = {}
    for idx, insn in enumerate(insns):
        pc_to_idx.setdefault(insn.pc, idx)
        for apc in insn.aliased_pcs:
            pc_to_idx.setdefault(apc, idx)
        for lbl in insn.labels:
            label_to_idx[lbl] = idx

    # Pass 1: Identify basic block leader instruction indices.
    leaders: set[int] = {0}
    for idx, insn in enumerate(insns):
        if _is_sass_branch(insn.opcode):
            tgt = _resolve_sass_branch_target(insn.operands, pc_to_idx, label_to_idx)
            if tgt is not None:
                leaders.add(tgt)
            if idx + 1 < n:
                leaders.add(idx + 1)
        elif _is_sass_indirect_branch(insn.opcode):
            if idx + 1 < n:
                leaders.add(idx + 1)
        elif _is_sass_exit_or_ret(insn.opcode):
            if idx + 1 < n:
                leaders.add(idx + 1)

    sorted_leaders = sorted(leaders)
    insn_to_block: dict[int, int] = {}
    blocks: list[list[_SassInsn]] = []
    for bidx, start in enumerate(sorted_leaders):
        end = sorted_leaders[bidx + 1] if bidx + 1 < len(sorted_leaders) else n
        blocks.append(insns[start:end])
        insn_to_block[start] = bidx

    num_blocks = len(blocks)
    edges: list[list[int]] = [[] for _ in range(num_blocks)]
    has_exit = [False] * num_blocks
    indirect_branch_insns: list[tuple[int, _SassInsn]] = []
    unresolved_branch_insns: list[tuple[int, _SassInsn]] = []

    # Pass 2: Build directed CFG edges.
    for bidx, blk in enumerate(blocks):
        last = blk[-1]
        succs: list[int] = []
        if _is_sass_branch(last.opcode):
            tgt_idx = _resolve_sass_branch_target(last.operands, pc_to_idx, label_to_idx)
            if tgt_idx is not None and tgt_idx in insn_to_block:
                tgt_b = insn_to_block[tgt_idx]
                if tgt_b not in succs:
                    succs.append(tgt_b)
            else:
                unresolved_branch_insns.append((bidx, last))
            # Predicated BRA retains fallthrough; unpredicated BRA does NOT.
            if last.predicate is not None and bidx + 1 < num_blocks:
                if (bidx + 1) not in succs:
                    succs.append(bidx + 1)
        elif _is_sass_indirect_branch(last.opcode):
            indirect_branch_insns.append((bidx, last))
            if last.predicate is not None and bidx + 1 < num_blocks:
                if (bidx + 1) not in succs:
                    succs.append(bidx + 1)
        elif _is_sass_exit_or_ret(last.opcode):
            has_exit[bidx] = True
            # Predicated EXIT/RET retains fallthrough; unpredicated EXIT/RET stops fallthrough.
            if last.predicate is not None and bidx + 1 < num_blocks:
                if (bidx + 1) not in succs:
                    succs.append(bidx + 1)
        else:
            if bidx + 1 < num_blocks:
                succs.append(bidx + 1)
            else:
                has_exit[bidx] = True
        edges[bidx] = succs

    reachable = _compute_reachable_blocks(edges)
    return _SassCfg(
        blocks=blocks,
        edges=edges,
        has_exit=has_exit,
        reachable=reachable,
        indirect_branch_insns=tuple(indirect_branch_insns),
        unresolved_branch_insns=tuple(unresolved_branch_insns),
    )


def build_sass_cfg(
    sass_text: str,
    *,
    entry_point: str | None = None,
) -> _SassCfg:
    """Parse and build a basic-block CFG from ``cuobjdump`` or ``nvdisasm`` SASS text."""
    _fn_name, body = _select_sass_function_body(sass_text, entry_point=entry_point)
    insns = _parse_sass_instructions(body)
    return _build_sass_cfg_from_insns(insns)


def _is_sass_any_bar_sync_opcode(opcode: str) -> bool:
    return bool(_SASS_BAR_SYNC_RE.match(opcode))


def _is_sass_bar_sync(insn: _SassInsn) -> bool:
    """Return True iff ``insn`` is a full-CTA ``BAR.SYNC`` (single barrier-id
    operand ``0`` / ``0x0`` with NO comma-separated partial thread-count operand)."""
    if not _SASS_BAR_SYNC_RE.match(insn.opcode):
        return False
    ops = insn.operands.strip()
    if not ops or "," in ops:
        return False
    return bool(_SASS_FULL_CTA_BAR_OPERAND_RE.match(ops))


def _is_sass_pure_sys_acquire_load(opcode: str) -> bool:
    return (
        opcode == "LDG"
        or opcode.startswith("LDG.")
        or opcode == "LD"
        or opcode.startswith("LD.")
    ) and ".STRONG.SYS" in opcode


def _is_sass_membar_sys(opcode: str) -> bool:
    return bool(_SASS_MEMBAR_SYS_RE.match(opcode))


def _is_sass_cctl_ivall(opcode: str) -> bool:
    return opcode == "CCTL.IVALL" or opcode.startswith("CCTL.IVALL.")


def _is_sass_sys_release_store(opcode: str) -> bool:
    if (
        opcode == "STG"
        or opcode.startswith("STG.")
        or opcode == "ST"
        or opcode.startswith("ST.")
    ) and ".STRONG.SYS" in opcode:
        return True
    if (
        opcode == "REDG"
        or opcode.startswith("REDG.")
        or opcode == "ATOMG"
        or opcode.startswith("ATOMG.")
    ) and ".SYS" in opcode:
        return True
    return False


def _is_sass_sys_acquire_load(opcode: str) -> bool:
    if (
        opcode == "LDG"
        or opcode.startswith("LDG.")
        or opcode == "LD"
        or opcode.startswith("LD.")
    ) and ".STRONG.SYS" in opcode:
        return True
    if (opcode == "ATOMG" or opcode.startswith("ATOMG.")) and ".SYS" in opcode:
        return True
    return False


def _is_sass_weak_global_store(opcode: str) -> bool:
    if (
        opcode == "STG"
        or opcode.startswith("STG.")
        or opcode == "ST"
        or opcode.startswith("ST.")
    ) and ".STRONG.SYS" not in opcode:
        return True
    if (
        opcode == "REDG"
        or opcode.startswith("REDG.")
        or opcode == "RED"
        or opcode.startswith("RED.")
    ) and ".SYS" not in opcode:
        return True
    if (
        opcode == "ATOMG"
        or opcode.startswith("ATOMG.")
        or opcode == "ATOM"
        or opcode.startswith("ATOM.")
    ) and ".SYS" not in opcode:
        return True
    if (
        opcode == "UTMASTG"
        or opcode.startswith("UTMASTG.")
        or opcode == "UTMACMDFLUSH"
        or opcode.startswith("UTMACMDFLUSH.")
    ):
        return True
    if opcode.startswith("MULTIMEM.ST") or opcode.startswith("MULTIMEM.RED"):
        return True
    return False


def _is_sass_cta_local_write(opcode: str) -> bool:
    return (
        opcode == "STS"
        or opcode.startswith("STS.")
        or opcode == "LDGSTS"
        or opcode.startswith("LDGSTS.")
        or opcode == "UTMALDG"
        or opcode.startswith("UTMALDG.")
    )


def _is_sass_weak_global_mem_op(opcode: str) -> bool:
    if _is_sass_weak_global_store(opcode):
        return True
    if (
        opcode == "LDG"
        or opcode.startswith("LDG.")
        or opcode == "LD"
        or opcode.startswith("LD.")
    ) and ".STRONG.SYS" not in opcode:
        return True
    if (
        opcode == "LDGSTS"
        or opcode.startswith("LDGSTS.")
        or opcode == "UTMALDG"
        or opcode.startswith("UTMALDG.")
        or opcode == "LDGMC"
        or opcode.startswith("LDGMC.")
        or opcode.startswith("MULTIMEM.")
    ):
        return True
    return False


def _sass_written_predicate_regs(opcode: str, operands: str) -> list[str]:
    """Return predicate registers (e.g. ``P1``, ``UP0``) potentially written by ``opcode``."""
    if not opcode.startswith(_SASS_PRED_WRITER_PREFIXES):
        return []
    # Destination predicate operands appear in the first two comma-separated operand slots.
    written: list[str] = []
    parts = operands.split(",")
    for slot in parts[:2]:
        m = _SASS_PRED_REG_RE.search(slot)
        if m:
            written.append(m.group(1))
    return written


def _reachable_from_node(
    start: int,
    edges: list[list[int]],
    reachable: list[bool],
    *,
    excluded: set[int] | None = None,
) -> set[int]:
    """Return all reachable nodes strictly reachable (>= 1 edge) from ``start``."""
    vis: set[int] = set()
    q: deque[int] = deque()
    for nxt in edges[start]:
        if reachable[nxt] and (excluded is None or nxt not in excluded):
            if nxt not in vis:
                vis.add(nxt)
                q.append(nxt)
    while q:
        u = q.popleft()
        for nxt in edges[u]:
            if reachable[nxt] and (excluded is None or nxt not in excluded) and nxt not in vis:
                vis.add(nxt)
                q.append(nxt)
    return vis


def _check_sass_cfg_safety(
    cfg: _SassCfg,
    sync_manifest: list[dict[str, Any]],
    manifest_counts: dict[str, int],
    ptx_counts: dict[str, int],
) -> list[str]:
    """Run monotone SASS CFG binary translation safety checks on reachable basic blocks."""
    violations: list[str] = []
    num_blocks = len(cfg.blocks)
    if num_blocks == 0:
        return violations

    reachable = cfg.reachable

    # ------------------------------------------------------------------
    # 0. Fail closed on reachable indirect branches or unresolved BRA targets
    # ------------------------------------------------------------------
    for bidx, insn in cfg.indirect_branch_insns:
        if reachable[bidx]:
            violations.append(
                f"SASS CFG contains unverified indirect branch {insn.opcode} "
                f"{insn.operands} at PC 0x{insn.pc:x}".strip()
            )
    for bidx, insn in cfg.unresolved_branch_insns:
        if reachable[bidx]:
            violations.append(
                f"SASS CFG contains unresolved branch target {insn.opcode} "
                f"{insn.operands} at PC 0x{insn.pc:x}".strip()
            )

    obligations = _analyze_manifest_safety_obligations(sync_manifest)
    require_cta_settle = obligations.require_settle_before_sys_release
    check_sys_releases = (
        manifest_counts["total_sys_releases"] > 0 or ptx_counts["sys_release"] > 0
    )
    has_multimem_write = ptx_counts.get("multimem_st", 0) > 0

    # ------------------------------------------------------------------
    # 1. Monotone (cta_payload_dirty, sys_fence_dirty) dataflow before
    #    any reachable STG.*.STRONG.SYS (with exact intra-block predicate
    #    matching for predicated @P_k MEMBAR.*.SYS -> @P_k STG.*.STRONG.SYS).
    # ------------------------------------------------------------------
    def _transfer_block_release(
        bidx: int,
        entry_state: tuple[bool, bool],
        *,
        record_violations: bool = False,
    ) -> tuple[tuple[bool, bool], int]:
        cta_dirty, sys_dirty = entry_state
        pred_fenced: set[str] = set()
        verified_mm_rel = 0

        for insn in cfg.blocks[bidx]:
            op = insn.opcode
            pred = insn.predicate
            if _is_sass_bar_sync(insn):
                # Only UNPREDICATED full-CTA BAR.SYNC clears cta_payload_dirty!
                if pred is None:
                    cta_dirty = False
            elif _is_sass_membar_sys(op):
                if pred is None:
                    sys_dirty = False
                    pred_fenced.clear()
                else:
                    # Predicated MEMBAR.*.SYS only fences the EXACT same predicate
                    # within this basic block (NEVER unpredicated or other predicates).
                    pred_fenced.add(pred)
            elif _is_sass_sys_release_store(op):
                fenced = (not sys_dirty) or (pred is not None and pred in pred_fenced)
                settled = (not require_cta_settle) or (not cta_dirty)
                if has_multimem_write:
                    if fenced and settled:
                        verified_mm_rel += 1
                    else:
                        # Unfenced STG.*.STRONG.SYS in a multimem kernel lowers
                        # multimem.st.relaxed.sys payload traffic -> sets dirty bits!
                        sys_dirty = True
                        pred_fenced.clear()
                        if require_cta_settle:
                            cta_dirty = True
                elif record_violations and check_sys_releases:
                    if not fenced:
                        violations.append(
                            f"SASS CFG safety violation: reachable {op} at PC 0x{insn.pc:x} "
                            f"(pred={pred or 'unpredicated'}) executes without dominating "
                            f"MEMBAR.*.SYS (sys_fence_dirty=True)"
                        )
                    if not settled:
                        violations.append(
                            f"SASS CFG safety violation: reachable {op} at PC 0x{insn.pc:x} "
                            f"executes without intervening unpredicated BAR.SYNC after "
                            f"payload store (cta_payload_dirty=True)"
                        )
            elif _is_sass_weak_global_store(op):
                sys_dirty = True
                pred_fenced.clear()
                if require_cta_settle:
                    cta_dirty = True
            elif _is_sass_cta_local_write(op):
                if require_cta_settle:
                    cta_dirty = True
            elif pred_fenced:
                for reg in _sass_written_predicate_regs(op, insn.operands):
                    pred_fenced.discard(f"@{reg}")
                    pred_fenced.discard(f"@!{reg}")

        return (cta_dirty, sys_dirty), verified_mm_rel

    state_in: list[Any] = [_UNVISITED] * num_blocks
    state_in[0] = (False, False)
    wl: deque[int] = deque([0])
    in_q: set[int] = {0}

    while wl:
        b = wl.popleft()
        in_q.discard(b)
        out_state, _ = _transfer_block_release(b, state_in[b], record_violations=False)
        for nxt in cfg.edges[b]:
            if not reachable[nxt]:
                continue
            prev = state_in[nxt]
            if prev is _UNVISITED:
                state_in[nxt] = out_state
                if nxt not in in_q:
                    wl.append(nxt)
                    in_q.add(nxt)
            else:
                joined = (prev[0] or out_state[0], prev[1] or out_state[1])
                if joined != prev:
                    state_in[nxt] = joined
                    if nxt not in in_q:
                        wl.append(nxt)
                        in_q.add(nxt)

    total_verified_mm_releases = 0
    for b in range(num_blocks):
        if not reachable[b] or state_in[b] is _UNVISITED:
            continue
        _out, mm_rel = _transfer_block_release(b, state_in[b], record_violations=True)
        total_verified_mm_releases += mm_rel

    if (
        has_multimem_write
        and manifest_counts["total_sys_releases"] > 0
        and total_verified_mm_releases < manifest_counts["total_sys_releases"]
    ):
        violations.append(
            f"SASS CFG safety violation: verified fenced/settled .SYS release stores "
            f"({total_verified_mm_releases}) < manifest total_sys_releases "
            f"({manifest_counts['total_sys_releases']}) in multimem kernel"
        )

    # ------------------------------------------------------------------
    # 2. .SYS Acquire Spin-Wait Cycle & L1 Invalidation (CCTL.IVALL / MEMBAR.*.SYS)
    # ------------------------------------------------------------------
    require_sys_acquire = (
        manifest_counts["total_sys_acquires"] > 0 or manifest_counts["ibgda_sys_acquire"] > 0
    )
    verified_acq_sccs: list[frozenset[int]] = []

    if require_sys_acquire:
        acq_blocks = [
            b
            for b in range(num_blocks)
            if reachable[b] and any(_is_sass_sys_acquire_load(ins.opcode) for ins in cfg.blocks[b])
        ]
        seen_sccs: set[frozenset[int]] = set()
        fwd_cache: dict[int, set[int]] = {}

        def _fwd(node: int) -> set[int]:
            if node not in fwd_cache:
                fwd_cache[node] = _reachable_from_node(node, cfg.edges, reachable)
            return fwd_cache[node]

        def _exit_paths_have_l1_inval(scc: frozenset[int]) -> bool:
            exit_targets = [
                v
                for u in scc
                for v in cfg.edges[u]
                if reachable[v] and v not in scc
            ]
            if not exit_targets:
                return False
            # Monotone dataflow from each exit target: True = still needs L1 inval.
            l1_in: list[Any] = [_UNVISITED] * num_blocks
            q: deque[int] = deque()
            in_q2: set[int] = set()
            for v in exit_targets:
                l1_in[v] = True
                if v not in in_q2:
                    q.append(v)
                    in_q2.add(v)
            while q:
                b = q.popleft()
                in_q2.discard(b)
                needs = bool(l1_in[b])
                for ins in cfg.blocks[b]:
                    if _is_sass_cctl_ivall(ins.opcode) or _is_sass_membar_sys(ins.opcode):
                        if ins.predicate is None:
                            needs = False
                    elif needs and (
                        _is_sass_weak_global_mem_op(ins.opcode)
                        or _is_sass_any_bar_sync_opcode(ins.opcode)
                        or _is_sass_exit_or_ret(ins.opcode)
                    ):
                        return False
                if needs and cfg.has_exit[b]:
                    return False
                if needs:
                    for nxt in cfg.edges[b]:
                        if not reachable[nxt] or nxt in scc:
                            continue
                        prev = l1_in[nxt]
                        if prev is _UNVISITED or (not prev and needs):
                            l1_in[nxt] = True
                            if nxt not in in_q2:
                                q.append(nxt)
                                in_q2.add(nxt)
            return True

        for b in acq_blocks:
            b_fwd = _fwd(b)
            if b not in b_fwd:
                continue
            scc_nodes = frozenset(u for u in b_fwd if b in _fwd(u))
            if scc_nodes in seen_sccs:
                continue
            seen_sccs.add(scc_nodes)

            # Check for CCTL.IVALL or MEMBAR.*.SYS inside the acquire spin-wait loop
            # (or dominating every loop-exit path before any payload/BAR.SYNC/EXIT).
            has_l1_in_loop = any(
                (
                    (_is_sass_cctl_ivall(ins.opcode) or _is_sass_membar_sys(ins.opcode))
                    and ins.predicate is None
                )
                for u in scc_nodes
                for ins in cfg.blocks[u]
            )
            if not has_l1_in_loop and not _exit_paths_have_l1_inval(scc_nodes):
                first_pc = cfg.blocks[b][0].pc
                violations.append(
                    f"SASS CFG safety violation: .SYS acquire spin-wait loop at PC 0x{first_pc:x} "
                    f"is missing L1 invalidation/fence (CCTL.IVALL or MEMBAR.*.SYS)"
                )
            else:
                verified_acq_sccs.append(scc_nodes)

        if not verified_acq_sccs:
            violations.append(
                "SASS CFG safety violation: manifest requires .SYS acquire spin-wait "
                "but no reachable LDG.*.STRONG.SYS / ATOMG.*.SYS exists in a backward-branch "
                "loop accompanied by CCTL.IVALL or MEMBAR.*.SYS"
            )
        else:
            # Verify EVERY reachable pure LDG.*.STRONG.SYS (not only the first SCC):
            # each must either live in an SCC (verified or already reported above)
            # or be a cleanly peeled initial poll that can reach a verified acquire
            # SCC without crossing BAR.SYNC or weak global memory operations.
            verified_scc_nodes: set[int] = {u for scc in verified_acq_sccs for u in scc}
            all_acq_scc_nodes: set[int] = {u for scc in seen_sccs for u in scc}

            def _reaches_verified_scc_cleanly(start_b: int, start_idx: int) -> bool:
                for tail_ins in cfg.blocks[start_b][start_idx + 1 :]:
                    if (
                        _is_sass_any_bar_sync_opcode(tail_ins.opcode)
                        or _is_sass_weak_global_mem_op(tail_ins.opcode)
                        or (_is_sass_exit_or_ret(tail_ins.opcode) and tail_ins.predicate is None)
                    ):
                        return False
                vis: set[int] = set()
                q_peel: deque[int] = deque()
                for nxt in cfg.edges[start_b]:
                    if not reachable[nxt] or nxt in vis:
                        continue
                    if nxt in verified_scc_nodes:
                        return True
                    vis.add(nxt)
                    q_peel.append(nxt)
                while q_peel:
                    u = q_peel.popleft()
                    blocked = any(
                        _is_sass_any_bar_sync_opcode(ins.opcode)
                        or _is_sass_weak_global_mem_op(ins.opcode)
                        for ins in cfg.blocks[u]
                    )
                    if blocked:
                        continue
                    for nxt in cfg.edges[u]:
                        if not reachable[nxt] or nxt in vis:
                            continue
                        if nxt in verified_scc_nodes:
                            return True
                        vis.add(nxt)
                        q_peel.append(nxt)
                return False

            for b in acq_blocks:
                if b in all_acq_scc_nodes:
                    continue
                for idx_ins, ins in enumerate(cfg.blocks[b]):
                    if _is_sass_pure_sys_acquire_load(ins.opcode):
                        if not _reaches_verified_scc_cleanly(b, idx_ins):
                            violations.append(
                                f"SASS CFG safety violation: reachable pure .SYS acquire "
                                f"{ins.opcode} at PC 0x{ins.pc:x} is not inside a verified "
                                f"backward-branch acquire spin-wait loop"
                            )

    # ------------------------------------------------------------------
    # 3. Post-Acquire Leader Reconvergence Check (BAR.SYNC before weak global ops)
    # ------------------------------------------------------------------
    if (
        manifest_counts["gpu_settle_cta"] > 0
        and require_sys_acquire
        and verified_acq_sccs
    ):
        # Identify leader-guarded acquire SCCs: an SCC is leader-guarded iff at least
        # one of its loop-exit targets is reachable from entry block 0 WITHOUT passing
        # through the SCC (i.e., non-leader threads bypass the spin-wait loop).
        leader_exit_targets: set[int] = set()
        for scc in verified_acq_sccs:
            if 0 in scc:
                continue
            exits = {
                v
                for u in scc
                for v in cfg.edges[u]
                if reachable[v] and v not in scc
            }
            if not exits:
                continue
            bypass_reach = _reachable_from_node(0, cfg.edges, reachable, excluded=set(scc))
            bypass_reach.add(0)
            for v in exits:
                if v in bypass_reach:
                    leader_exit_targets.add(v)

        if leader_exit_targets:
            post_in: list[Any] = [_UNVISITED] * num_blocks
            pq: deque[int] = deque()
            pin_q: set[int] = set()
            for v in leader_exit_targets:
                post_in[v] = True
                if v not in pin_q:
                    pq.append(v)
                    pin_q.add(v)

            while pq:
                b = pq.popleft()
                pin_q.discard(b)
                needs_bar = bool(post_in[b])
                for ins in cfg.blocks[b]:
                    if _is_sass_bar_sync(ins) and ins.predicate is None:
                        needs_bar = False
                for nxt in cfg.edges[b]:
                    if not reachable[nxt]:
                        continue
                    prev = post_in[nxt]
                    if prev is _UNVISITED:
                        post_in[nxt] = needs_bar
                        if nxt not in pin_q:
                            pq.append(nxt)
                            pin_q.add(nxt)
                    else:
                        joined = bool(prev) or needs_bar
                        if joined != prev:
                            post_in[nxt] = joined
                            if nxt not in pin_q:
                                pq.append(nxt)
                                pin_q.add(nxt)

            for b in range(num_blocks):
                if not reachable[b] or post_in[b] is _UNVISITED:
                    continue
                needs_bar = bool(post_in[b])
                for ins in cfg.blocks[b]:
                    if _is_sass_bar_sync(ins) and ins.predicate is None:
                        needs_bar = False
                    elif needs_bar and _is_sass_weak_global_mem_op(ins.opcode):
                        violations.append(
                            f"SASS CFG safety violation: weak global memory op {ins.opcode} "
                            f"at PC 0x{ins.pc:x} executes after leader-only .SYS acquire "
                            f"spin-loop without intervening unpredicated BAR.SYNC"
                        )
                        break

    return violations


def verify_emitted_sync(
    sync_manifest: list[dict[str, Any]],
    ptx_text: str,
    *,
    entry_point: str | None = None,
    sass_text: str | None = None,
    resources: dict[str, Any] | None = None,
    max_stack_bytes: int = 0,
) -> SyncValidationReport:
    """Independently verify emitted PTX (and optional SASS/resources) against a
    Rocq-exported ``sync_manifest``."""
    if not isinstance(ptx_text, str) or not ptx_text.strip():
        raise ValueError("ptx_text must be a non-empty string")
    if sass_text is not None and not isinstance(sass_text, str):
        raise ValueError("sass_text must be a string or None")

    manifest_seq, manifest_counts = flatten_sync_manifest(sync_manifest)

    sync_validation_scope = "PTX+SASS" if sass_text is not None else "PTX-only"

    # 0. Isolate the target .entry kernel body (fail closed if missing/ambiguous).
    try:
        _selected_entry, entry_body = _select_ptx_entry_body(ptx_text, entry_point=entry_point)
    except ValueError as exc:
        return SyncValidationReport(
            ok=False,
            violations=[str(exc)],
            ptx_counts=_empty_ptx_counts(),
            sass_counts=None,
            manifest_counts=manifest_counts,
            ptx_sync_sequence=[],
            manifest_sync_sequence=manifest_seq,
            sync_validation_scope=sync_validation_scope,
            sass_cfg_blocks=0,
        )

    prefer_ibgda_sys_acquire = (
        manifest_counts["ibgda_sys_acquire"] > 0
        and manifest_counts["total_sys_acquires"] == 0
    )
    allow_sys_acquire_as_ibgda = (
        manifest_counts["ibgda_sys_acquire"] > 0
        and manifest_counts["total_sys_acquires"] > 0
    )

    stmts = _tokenize_ptx_entry_body(entry_body)
    (
        ptx_seq,
        ptx_counts,
        all_gpu_sync_stmts,
        rogue_non_grid_gpu_stmts,
        rogue_cta_sync_stmts,
    ) = _parse_entry_body_sync_ops(
        stmts,
        prefer_ibgda_sys_acquire=prefer_ibgda_sys_acquire,
    )

    violations: list[str] = []

    # 1. Exact static PTX sync-op accounting (fail-closed on any missing sync op)
    if ptx_counts["sys_release"] < manifest_counts["total_sys_releases"]:
        violations.append(
            f"PTX .sys releases ({ptx_counts['sys_release']}) < manifest "
            f"sys_release + exit_release ({manifest_counts['total_sys_releases']})"
        )
    if ptx_counts["sys_acquire"] < manifest_counts["total_sys_acquires"]:
        violations.append(
            f"PTX .sys acquires ({ptx_counts['sys_acquire']}) < manifest "
            f"sys_acquire + exit_acquire ({manifest_counts['total_sys_acquires']})"
        )
    if (
        manifest_counts["ibgda_put_nbi"] > 0
        and ptx_counts["ibgda_put_nbi"] < manifest_counts["ibgda_put_nbi"]
    ):
        violations.append(
            f"PTX IBGDA_PUT_NBI ({ptx_counts['ibgda_put_nbi']}) < manifest "
            f"ibgda_put_nbi ({manifest_counts['ibgda_put_nbi']})"
        )
    if (
        manifest_counts["ibgda_quiet"] > 0
        and ptx_counts["ibgda_quiet"] < manifest_counts["ibgda_quiet"]
    ):
        violations.append(
            f"PTX IBGDA_QUIET ({ptx_counts['ibgda_quiet']}) < manifest "
            f"ibgda_quiet ({manifest_counts['ibgda_quiet']})"
        )
    if (
        manifest_counts["ibgda_signal"] > 0
        and ptx_counts["ibgda_signal"] < manifest_counts["ibgda_signal"]
    ):
        violations.append(
            f"PTX IBGDA_SIGNAL ({ptx_counts['ibgda_signal']}) < manifest "
            f"ibgda_signal ({manifest_counts['ibgda_signal']})"
        )
    if (
        manifest_counts["ibgda_sys_acquire"] > 0
        and ptx_counts["ibgda_sys_acquire"] < manifest_counts["ibgda_sys_acquire"]
    ):
        violations.append(
            f"P_M4 receiver L1-coherency violation: PTX ld.acquire.sys "
            f"({ptx_counts['ibgda_sys_acquire']}) < manifest ibgda_sys_acquire "
            f"({manifest_counts['ibgda_sys_acquire']})"
        )
    if (
        allow_sys_acquire_as_ibgda
        and ptx_counts["sys_acquire"]
        < manifest_counts["total_sys_acquires"] + manifest_counts["ibgda_sys_acquire"]
    ):
        violations.append(
            f"PTX .sys acquires ({ptx_counts['sys_acquire']}) < manifest "
            f"sys_acquire + exit_acquire + ibgda_sys_acquire "
            f"({manifest_counts['total_sys_acquires'] + manifest_counts['ibgda_sys_acquire']})"
        )
    if manifest_counts["async_fence"] > 0 and ptx_counts["async_fence"] < manifest_counts["async_fence"]:
        violations.append(
            f"PTX fence.proxy.async.global ({ptx_counts['async_fence']}) < manifest "
            f"async_fence ({manifest_counts['async_fence']})"
        )
    if (
        manifest_counts["async_fence_shared"] > 0
        and ptx_counts["async_fence_shared"] < manifest_counts["async_fence_shared"]
    ):
        violations.append(
            f"PTX fence.proxy.async.shared::cta ({ptx_counts['async_fence_shared']}) < manifest "
            f"async_fence_shared ({manifest_counts['async_fence_shared']})"
        )
    if manifest_counts["gpu_settle_cta"] > 0 and ptx_counts["gpu_settle_cta"] < manifest_counts["gpu_settle_cta"]:
        violations.append(
            f"PTX bar.sync 0 ({ptx_counts['gpu_settle_cta']}) < manifest "
            f"gpu_settle_cta ({manifest_counts['gpu_settle_cta']})"
        )
    if (
        manifest_counts["gpu_settle_grid"] > 0
        and ptx_counts["gpu_settle_grid"] < manifest_counts["gpu_settle_grid"]
    ):
        violations.append(
            f"PTX grid-barrier settle pairs ({ptx_counts['gpu_settle_grid']}) < manifest "
            f"gpu_settle_grid ({manifest_counts['gpu_settle_grid']})"
        )

    # 2. Zero rogue .gpu / .cta cross-GPU sync ops
    if manifest_counts["gpu_settle_grid"] == 0:
        if all_gpu_sync_stmts:
            preview = "; ".join(all_gpu_sync_stmts[:3])
            violations.append(
                f"PTX contains {len(all_gpu_sync_stmts)} rogue .gpu-scoped sync op(s) "
                f"while manifest has no gpu_settle_grid: {preview}"
            )
    else:
        if rogue_non_grid_gpu_stmts:
            preview = "; ".join(rogue_non_grid_gpu_stmts[:3])
            violations.append(
                f"PTX contains {len(rogue_non_grid_gpu_stmts)} non-grid-barrier .gpu-scoped "
                f"sync op(s): {preview}"
            )

    if rogue_cta_sync_stmts:
        preview = "; ".join(rogue_cta_sync_stmts[:3])
        violations.append(
            f"PTX contains {len(rogue_cta_sync_stmts)} rogue .cta-scoped global/signal "
            f"sync op(s): {preview}"
        )

    # 3. Scoped PTX CFG sync-order verification (NEVER bypassed by linear textual order)
    block_tokens, block_edges, block_events = _build_ptx_sync_cfg_from_stmts(
        stmts,
        prefer_ibgda_sys_acquire=prefer_ibgda_sys_acquire,
    )
    cfg_paths = _extract_manifest_cfg_paths(sync_manifest, collapse_identical_sibling_branches=False)
    collapsed_cfg_paths = _extract_manifest_cfg_paths(
        sync_manifest, collapse_identical_sibling_branches=True
    )

    cfg_order_ok = all(
        _cfg_matches_sequence(
            block_tokens,
            block_edges,
            cfg_seq,
            allow_sys_acquire_as_ibgda=allow_sys_acquire_as_ibgda,
        )
        for cfg_seq in cfg_paths
    )
    if not cfg_order_ok and collapsed_cfg_paths != cfg_paths:
        # Handle LLVM folding mutually-exclusive identical peer-dispatch branches
        # (e.g. `if (owner == 0) T; if (owner == 1) T;` folded into `if/else`)
        # while static counts still verify all copies and universal dataflow checks all arms.
        cfg_order_ok = all(
            _cfg_matches_sequence(
                block_tokens,
                block_edges,
                cfg_seq,
                allow_sys_acquire_as_ibgda=allow_sys_acquire_as_ibgda,
            )
            for cfg_seq in collapsed_cfg_paths
        )
        if not cfg_order_ok:
            cfg_paths = collapsed_cfg_paths

    if not cfg_order_ok:
        for path_idx, cfg_seq in enumerate(cfg_paths):
            if not _cfg_matches_sequence(
                block_tokens,
                block_edges,
                cfg_seq,
                allow_sys_acquire_as_ibgda=allow_sys_acquire_as_ibgda,
            ):
                violations.append(
                    f"PTX CFG does not preserve manifest sync order "
                    f"(path {path_idx}, manifest_path={cfg_seq}, ptx={ptx_seq})"
                )
                break

    # 4. Universal fixed-point CFG safety checks
    violations.extend(
        _check_ptx_cfg_safety(
            sync_manifest,
            manifest_counts,
            ptx_counts,
            block_events,
            block_edges,
        )
    )

    # 5. Independent SASS CFG & hygiene invariant checks (when provided)
    sass_counts: dict[str, int] | None = None
    sass_cfg_blocks = 0
    if sass_text is not None:
        try:
            _sass_fn_name, isolated_sass_body = _select_sass_function_body(
                sass_text,
                entry_point=entry_point,
                ptx_entry_name=_selected_entry,
            )
        except ValueError as exc:
            violations.append(str(exc))
            isolated_sass_body = None

        if isolated_sass_body is not None:
            audit = audit_hopper_sass_hygiene(
                isolated_sass_body,
                resources=resources,
                ptx_text=ptx_text,
                max_stack_bytes=max_stack_bytes,
            )
            sass_counts = {
                "MEMBAR.ALL.SYS": int(audit["MEMBAR.ALL.SYS"]),
                "MEMBAR.ALL.GPU": int(audit["MEMBAR.ALL.GPU"]),
                "STG.E.STRONG.SYS": int(audit["STG.E.STRONG.SYS"]),
                "LDG.E.STRONG.SYS": int(audit["LDG.E.STRONG.SYS"]),
                "ATOMG_SYS": int(audit["ATOMG_SYS"]),
                "ATOMG_GPU": int(audit["ATOMG_GPU"]),
                "REDG_SYS": int(audit["REDG_SYS"]),
                "BAR.SYNC": int(audit["BAR.SYNC"]),
                "SYS_SCOPE_TOTAL": int(audit["SYS_SCOPE_TOTAL"]),
                "FENCE.VIEW.ASYNC.G": int(audit["FENCE.VIEW.ASYNC.G"]),
                "FENCE.VIEW.ASYNC.S": int(audit["FENCE.VIEW.ASYNC.S"]),
                "FENCE.VIEW.ASYNC.T": int(audit["FENCE.VIEW.ASYNC.T"]),
                "FENCE.VIEW.ASYNC": int(audit["FENCE.VIEW.ASYNC"]),
                "LDGMC": int(audit.get("LDGMC", 0)),
                "MULTIMEM_TOTAL": int(audit.get("MULTIMEM_TOTAL", 0)),
            }
            if manifest_counts["gpu_settle_grid"] == 0 and sass_counts["MEMBAR.ALL.GPU"] != 0:
                violations.append(
                    f"SASS MEMBAR.ALL.GPU ({sass_counts['MEMBAR.ALL.GPU']}) != 0 "
                    f"while manifest has no gpu_settle_grid"
                )
            if manifest_counts["async_fence"] > 0 and sass_counts["FENCE.VIEW.ASYNC.G"] < 1:
                violations.append(
                    f"SASS FENCE.VIEW.ASYNC.G ({sass_counts['FENCE.VIEW.ASYNC.G']}) < 1 "
                    f"while manifest requires async_fence ({manifest_counts['async_fence']})"
                )
            if manifest_counts["async_fence_shared"] > 0 and sass_counts["FENCE.VIEW.ASYNC.S"] < 1:
                violations.append(
                    f"SASS FENCE.VIEW.ASYNC.S ({sass_counts['FENCE.VIEW.ASYNC.S']}) < 1 "
                    f"while manifest requires async_fence_shared ({manifest_counts['async_fence_shared']})"
                )
            if manifest_counts["ibgda_sys_acquire"] > 0 and sass_counts["LDG.E.STRONG.SYS"] < 1:
                violations.append(
                    f"SASS LDG.E.STRONG.SYS ({sass_counts['LDG.E.STRONG.SYS']}) < 1 "
                    f"while manifest requires ibgda_sys_acquire ({manifest_counts['ibgda_sys_acquire']})"
                )
            required_sass_sys_ops = manifest_counts["total_sys_ops"] + manifest_counts["ibgda_sys_acquire"]
            if sass_counts["SYS_SCOPE_TOTAL"] < required_sass_sys_ops:
                violations.append(
                    f"SASS SYS_SCOPE_TOTAL ({sass_counts['SYS_SCOPE_TOTAL']}) < manifest "
                    f"total .sys ops ({required_sass_sys_ops})"
                )

            sass_insns = _parse_sass_instructions(isolated_sass_body)
            sass_cfg = _build_sass_cfg_from_insns(sass_insns)
            sass_cfg_blocks = sum(1 for r in sass_cfg.reachable if r)
            violations.extend(
                _check_sass_cfg_safety(
                    sass_cfg,
                    sync_manifest,
                    manifest_counts,
                    ptx_counts,
                )
            )

    # 6. Stack budget check (when resources provided)
    if resources is not None and "stack_bytes" in resources:
        stack_bytes = int(resources["stack_bytes"])
        if stack_bytes > max_stack_bytes:
            violations.append(
                f"kernel stack_bytes ({stack_bytes}) exceeds max_stack_bytes ({max_stack_bytes})"
            )

    return SyncValidationReport(
        ok=len(violations) == 0,
        violations=violations,
        ptx_counts=ptx_counts,
        sass_counts=sass_counts,
        manifest_counts=manifest_counts,
        ptx_sync_sequence=ptx_seq,
        manifest_sync_sequence=manifest_seq,
        sync_validation_scope=sync_validation_scope,
        sass_cfg_blocks=sass_cfg_blocks,
    )


def assert_emitted_sync_valid(
    sync_manifest: list[dict[str, Any]],
    ptx_text: str,
    *,
    entry_point: str | None = None,
    sass_text: str | None = None,
    resources: dict[str, Any] | None = None,
    max_stack_bytes: int = 0,
) -> SyncValidationReport:
    """Run ``verify_emitted_sync`` and raise ``SyncTranslationValidationError`` on any violation."""
    report = verify_emitted_sync(
        sync_manifest,
        ptx_text,
        entry_point=entry_point,
        sass_text=sass_text,
        resources=resources,
        max_stack_bytes=max_stack_bytes,
    )
    if not report.ok:
        raise SyncTranslationValidationError(report)
    return report


__all__ = [
    "ATOMIC_MANIFEST_KIND_TO_TOKEN",
    "CONTAINER_MANIFEST_KINDS",
    "SUPPORTED_MANIFEST_KINDS",
    "SyncTranslationValidationError",
    "SyncValidationReport",
    "assert_emitted_sync_valid",
    "build_sass_cfg",
    "extract_ptx_entries",
    "extract_sass_functions",
    "flatten_sync_manifest",
    "parse_ptx_sync_ops",
    "verify_emitted_sync",
]
