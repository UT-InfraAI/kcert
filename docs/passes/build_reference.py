"""Filter and concatenate KCert per-pass reference docs (`docs/passes/*.md`).

Usage:
    python3 docs/passes/build_reference.py --target a100@v0 --regime tf32
    python3 docs/passes/build_reference.py --target a100@v0 --policies exact,a100-tf32-mma/v1 --dtypes fp32,tf32
"""
from __future__ import annotations

import argparse
import re
from pathlib import Path
from typing import Iterable

PASSES_DIR = Path(__file__).resolve().parent

CATEGORY_ORDER = [
    "expand",
    "fuse",
    "contraction",
    "conv",
    "loop",
    "floating",
    "subgraph",
    "memory",
    "index",
    "sequence",
    "integer",
    "source",
]

CATEGORY_TITLES = {
    "expand": "Graph Rewrites — `session.expand(...)`",
    "fuse": "Graph Rewrites — `session.fuse(...)`",
    "contraction": "Contraction Passes (GEMM & Convolution)",
    "conv": "Specialized Convolution Passes",
    "loop": "Loop Mapping, Reduction, Scan & Vectorization Passes",
    "floating": "Floating-Point Passes",
    "subgraph": "Certified Subgraph Lowerings",
    "memory": "Memory Passes",
    "index": "Index Passes",
    "sequence": "Sequence & Scheduling Passes",
    "integer": "Integer & Quantized Passes",
    "source": "Meta / Composite Passes",
}

_LIST_RE = re.compile(r"^\[(.*)\]$")


def _parse_frontmatter(text: str) -> tuple[dict[str, object], str]:
    """Parse minimal YAML frontmatter (scalars and inline `[a, b]` lists) without PyYAML."""
    if not text.startswith("---\n"):
        return {}, text.strip()
    end = text.find("\n---\n", 4)
    if end == -1:
        return {}, text.strip()
    raw_hdr = text[4:end]
    body = text[end + 5:].strip()
    meta: dict[str, object] = {}
    for line in raw_hdr.splitlines():
        line = line.strip()
        if not line or line.startswith("#") or ":" not in line:
            continue
        k, v = line.split(":", 1)
        k, v = k.strip(), v.strip()
        m = _LIST_RE.match(v)
        if m:
            inner = m.group(1).strip()
            meta[k] = [x.strip().strip("'\"") for x in inner.split(",") if x.strip()] if inner else []
        else:
            meta[k] = v.strip("'\"")
    return meta, body


def load_all_pass_docs(passes_dir: Path = PASSES_DIR) -> list[tuple[dict[str, object], str, Path]]:
    docs: list[tuple[dict[str, object], str, Path]] = []
    for p in sorted(passes_dir.glob("*.md")):
        if p.name.lower() == "readme.md":
            continue
        meta, body = _parse_frontmatter(p.read_text(encoding="utf-8"))
        docs.append((meta, body, p))
    return docs


def build_reference(
    *,
    target: str | None = "a100@v0",
    allowed_policies: Iterable[str] | None = None,
    dtypes: Iterable[str] | None = None,
    passes_dir: Path = PASSES_DIR,
) -> str:
    """Return a concatenated KCert Pass Reference Manual filtered by target, policies, and dtypes."""
    pol_set = set(allowed_policies) if allowed_policies is not None else None
    dtype_set = set(dtypes) if dtypes is not None else None

    grouped: dict[str, list[tuple[str, str]]] = {}
    selected_count = 0
    for meta, body, path in load_all_pass_docs(passes_dir):
        targets = meta.get("targets") or []
        if target and isinstance(targets, list) and targets and target not in targets:
            continue
        policies = meta.get("policies") or []
        if pol_set is not None and isinstance(policies, list) and policies:
            if not (pol_set & set(policies)):
                continue
        doc_dtypes = meta.get("dtypes") or []
        if dtype_set is not None and isinstance(doc_dtypes, list) and doc_dtypes:
            if not (dtype_set & set(doc_dtypes)):
                continue
        cat = str(meta.get("category") or meta.get("kind") or "other")
        name = str(meta.get("name") or path.stem)
        grouped.setdefault(cat, []).append((name, body))
        selected_count += 1

    header = [
        f"# KCert Pass Reference ({selected_count} passes"
        + (f", target={target}" if target else "")
        + (f", policies={sorted(pol_set)}" if pol_set else "")
        + ")",
        "",
    ]
    sections: list[str] = list(header)
    ordered_cats = [c for c in CATEGORY_ORDER if c in grouped] + sorted(
        c for c in grouped if c not in CATEGORY_ORDER
    )
    for cat in ordered_cats:
        title = CATEGORY_TITLES.get(cat, cat.title())
        sections.append(f"## {title}\n")
        for _, body in sorted(grouped[cat], key=lambda x: x[0]):
            sections.append(body)
            sections.append("\n---\n")
    return "\n".join(sections).strip() + "\n"


def main() -> int:
    ap = argparse.ArgumentParser("Concatenate filtered KCert pass reference docs")
    ap.add_argument("--target", default="a100@v0", help="Target profile (e.g. a100@v0, h100@v0, or '' for all)")
    ap.add_argument("--policies", default=None, help="Comma-separated allowed policies")
    ap.add_argument("--dtypes", default=None, help="Comma-separated dtypes (e.g. fp32,tf32)")
    ap.add_argument("--stats", action="store_true", help="Print selection stats instead of full markdown")
    ap.add_argument("-o", "--out", type=Path, default=None, help="Output markdown path")
    args = ap.parse_args()

    pols = [x.strip() for x in args.policies.split(",") if x.strip()] if args.policies else None
    dts = [x.strip() for x in args.dtypes.split(",") if x.strip()] if args.dtypes else None
    text = build_reference(target=args.target or None, allowed_policies=pols, dtypes=dts)
    if args.stats:
        n_headers = text.count("\n### `") + (1 if text.startswith("### `") else 0)
        print(f"passes={n_headers} chars={len(text)} est_tokens~{len(text)//4}")
        return 0
    if args.out:
        args.out.write_text(text, encoding="utf-8")
        print(f"Wrote {len(text)} chars to {args.out}")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
