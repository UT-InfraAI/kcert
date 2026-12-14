"""Check local Markdown links and GitHub heading anchors in repository inputs.

Usage:
  python3 docs/check_manual.py              # check all tracked Markdown files
  python3 docs/check_manual.py --site       # check root docs, MkDocs nav & site pages, and docs/results/
  python3 docs/check_manual.py <path> ...   # check specific files or directories
"""
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]

SITE_DEFAULT_TARGETS = (
    "README.md",
    "CONTRIBUTING.md",
    "SECURITY.md",
    "docs/README.md",
    "docs/KERNELBENCH_RESULTS.md",
    "docs/API_STABILITY.md",
    "docs/ARCHITECTURE.md",
    "docs/TRUST_BOUNDARY.md",
    "docs/index.md",
    "docs/why.md",
    "docs/get-started",
    "docs/concepts",
    "docs/guides",
    "docs/reference",
    "docs/project",
    "docs/results",
)


def prose_lines(text):
    fenced = False
    for number, line in enumerate(text.splitlines(), 1):
        if re.match(r"^\s*(```|~~~)", line):
            fenced = not fenced
        elif not fenced:
            yield number, line


def anchors(path):
    text = path.read_text()
    result = set(re.findall(r"<a\s+(?:id|name)=[\"']([^\"']+)", text))
    counts = {}
    for _, line in prose_lines(text):
        match = re.match(r"^#{1,6}\s+(.+?)\s*#*$", line)
        if match:
            title = re.sub(r"<[^>]+>", "", match[1]).lower()
            slug = re.sub(r"[^\w\- ]", "", title).replace(" ", "-")
            count = counts.get(slug, 0)
            counts[slug] = count + 1
            result.add(slug + (f"-{count}" if count else ""))
    return result


def check_mkdocs_nav():
    mkdocs_yml = ROOT / "mkdocs.yml"
    if not mkdocs_yml.is_file():
        return []
    text = mkdocs_yml.read_text()
    m = re.search(r"^docs_dir:\s*(\S+)", text, re.M)
    docs_dir = ROOT / (m.group(1) if m else "docs")
    nav_start = re.search(r"^nav:\s*$", text, re.M)
    if not nav_start:
        return []
    failures = []
    for line in text[nav_start.end():].splitlines():
        if line and not line[0].isspace():
            break
        hit = re.search(r":\s*([^\s#]+\.md)\s*$|-\s*([^\s#:]+\.md)\s*$", line)
        if hit:
            rel = hit.group(1) or hit.group(2)
            if not (docs_dir / rel).is_file():
                failures.append(f"mkdocs.yml: missing nav file: {docs_dir.relative_to(ROOT) / rel}")
    return failures


def select_paths(argv):
    all_paths = set(subprocess.check_output(["git", "ls-files"], cwd=ROOT, text=True).splitlines())
    all_paths.update(subprocess.check_output(
        ["git", "ls-files", "--others", "--exclude-standard"], cwd=ROOT, text=True).splitlines())
    md_paths = sorted(p for p in all_paths if p.endswith(".md") and (ROOT / p).is_file())
    if not argv:
        return md_paths
    targets = SITE_DEFAULT_TARGETS if argv == ["--site"] else tuple(a.rstrip("/") for a in argv)
    selected = []
    for rel in md_paths:
        if any(rel == t or rel.startswith(t + "/") for t in targets):
            selected.append(rel)
    return selected


def main():
    argv = sys.argv[1:]
    paths = select_paths(argv)
    failures = check_mkdocs_nav()
    checked = 0
    heading_cache = {}
    for relative in paths:
        source = ROOT / relative
        for number, line in prose_lines(source.read_text()):
            for raw in re.findall(r"!?\[[^\]]*\]\(([^)]+)\)", line):
                href = raw.strip().split(' "', 1)[0].strip("<>")
                if re.match(r"^[a-z][a-z0-9+.-]*:", href, re.I):
                    continue
                url = urlsplit(href)
                target = (source.parent / unquote(url.path) if url.path else source).resolve()
                checked += 1
                reason = None
                if not target.exists():
                    reason = "missing file"
                elif url.fragment and target.is_file() and target.suffix == ".md":
                    if target not in heading_cache:
                        heading_cache[target] = anchors(target)
                    if unquote(url.fragment) not in heading_cache[target]:
                        reason = "missing heading anchor"
                if reason:
                    failures.append(f"{relative}:{number}: {reason}: {href}")
    if failures:
        raise SystemExit("\n".join(failures))
    print(f"PASSED: {checked} local Markdown links and heading anchors across {len(paths)} files.")


if __name__ == "__main__":
    main()
