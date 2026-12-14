#!/usr/bin/env python3
"""Op inventory of a printed Tf32MmaGemm or WgmmaTf32Gemm composite kernel (#1697, review 032 Q2, review 041 D2).

Usage: check_op_inventory.py [--wgmma] KERNEL.mlir...

Every line of the function body is classified, and the check fails on any line it cannot place:
- the wrapper: the module, gpu.module and gpu.func lines, ^bb0 and the closing lines;
- the enumerated prelude before `// kcert.dynamic_smem_bytes`: the software prefix and the contract's bound and
  alignment plans (emit/ContractBoundsPrinter.v). Each `llvm.intr.assume` must be one of these, on a fact about a
  block argument (review 031: index bounds and pointer alignment from the caller contract);
- after the marker: exactly three `memref.extract_aligned_pointer_as_index` lines on block arguments (the composite's
  prelude), then the body up to `gpu.return`;
- with `--wgmma` (the WgmmaTf32Gemm composite): no such lines; instead the body holds, once and consecutively, exactly
  the seven descriptor lines of review 041 D2 (`DESC_LINES`, docs/TRUST_BOUNDARY.md), and no other line defines
  `%kc_desc_base` or `%kc_desc_stride`.

In the body an op is accepted only if it is
- a generic-form primitive `"name"(...)` with `name` in `async_prim_names` (analyses/staged/AsyncPrimGuard.v), and
  not a `memref.load` / `memref.store` of workgroup memory;
- a custom-form op whose name the typed-op printers print (analyses/staged/NvvmOps.v and the printer extension
  analyses/staged/AsyncKernelExt.v), read from those files' string literals;
- `scf.for`, `scf.if`, `scf.yield` and the region closers `}` and `} else {`.
No `llvm.intr.assume` and no raw `memref.load` / `memref.store` on address space 3 may appear in the body.
"""
import os
import pathlib
import re
import sys

ROOT = pathlib.Path(os.environ.get("KCERT_ROOT", pathlib.Path(__file__).resolve().parents[2]))
OP = re.compile(r"\b((?:nvvm|llvm|gpu|arith|memref|scf|vector|math)\.[a-z_][a-z_.0-9]*)")


def prim_names() -> set:
    src = (ROOT / "src/analyses/staged/AsyncPrimGuard.v").read_text()
    body = src[src.index("Definition async_prim_names"):]
    body = body[:body.index("].") + 1]
    body = re.sub(r"\(\*.*?\*\)", "", body, flags=re.S)
    return set(re.findall(r'"([a-z_]+\.[a-z_.0-9]+)"', body))


def typed_names() -> set:
    """Op names in string literals of the typed-op and extension printers, as an op token: at the start of a
    literal or after `= `, followed by a space or the end of the literal."""
    names = set()
    for rel in ("src/analyses/staged/NvvmOps.v", "src/analyses/staged/AsyncOpConsistency.v", "src/analyses/staged/AsyncKernelExt.v"):
        src = re.sub(r"\(\*.*?\*\)", "", (ROOT / rel).read_text(), flags=re.S)
        for lit in re.findall(r'"((?:[^"]|"")*)"', src):
            for m in re.finditer(r'(?:^|= )((?:nvvm|llvm|gpu|arith|memref|vector|math)\.[a-z_][a-z_.0-9]*)(?= |$)', lit):
                names.add(m.group(1))
    return names


WRAPPER = [
    re.compile(r'^"builtin\.module"\(\) \(\{$'),
    re.compile(r'^"gpu\.module"\(\) <\{sym_name = "\w+"\}> \(\{$'),
    re.compile(r'^"gpu\.func"\(\) <\{.*\}> \(\{$'),
    re.compile(r'^module \{$'),
    re.compile(r'^gpu\.module @\w+ \{$'),
    re.compile(r'^gpu\.func @\w+\(.*\) kernel attributes \{.*\} \{$'),
    re.compile(r'^\^bb0\(.*\):$'),
    re.compile(r'^\}$'),
    re.compile(r'^\}\) \{sym_name = "\w+", .*\} : \(\) -> \(\)$'),
    re.compile(r'^\}\) : \(\) -> \(\)$'),
    re.compile(r'^\}\) \{gpu\.container_module\} : \(\) -> \(\)$'),
]
SOFTWARE = re.compile(r'^%__kcert_software_true = arith\.constant true$')
BOUND = [
    re.compile(r'^(%__kcert_upper_\d+) = "arith\.constant"\(\) <\{value = \d+ : index\}> : \(\) -> index$'),
    re.compile(r'^(%__kcert_in_range_\d+) = "arith\.cmpi"\((%v\d+), (%__kcert_upper_\d+)\) <\{predicate = 6 : i64\}> : \(index, index\) -> i1$'),
]
ALIGN = [
    re.compile(r'^(%__kcert_align_pointer_\d+) = memref\.extract_aligned_pointer_as_index (%v\d+) : memref<[^>]*> -> index$'),
    re.compile(r'^(%__kcert_align_mask_\d+) = arith\.constant \d+ : index$'),
    re.compile(r'^(%__kcert_align_residue_\d+) = arith\.andi (%__kcert_align_pointer_\d+), (%__kcert_align_mask_\d+) : index$'),
    re.compile(r'^(%__kcert_align_zero_\d+) = arith\.constant 0 : index$'),
    re.compile(r'^(%__kcert_align_aligned_\d+) = arith\.cmpi eq, (%__kcert_align_residue_\d+), (%__kcert_align_zero_\d+) : index$'),
]
ASSUME = re.compile(r'^"llvm\.intr\.assume"\((%__kcert_(?:in_range_\d+|align_aligned_\d+))\) <\{op_bundle_sizes = array<i32>\}> : \(i1\) -> \(\)$')
MARKER = re.compile(r'^// kcert\.dynamic_smem_bytes = [1-9][0-9]*$')
PRELUDE = re.compile(r'^(%v\d+) = memref\.extract_aligned_pointer_as_index (%v\d+) : memref<\d+xf32> -> index$')
DESC_LINES = [
    "%kc_desc_mask = arith.constant 262143 : i64",
    "%kc_desc_lo = arith.andi %kc_dsm_al, %kc_desc_mask : i64",
    "%kc_desc_c4 = arith.constant 4 : i64",
    "%kc_desc_addr = arith.shrui %kc_desc_lo, %kc_desc_c4 : i64",
    "%kc_desc_hi = arith.constant -4611685949707845632 : i64",
    "%kc_desc_base = arith.ori %kc_desc_hi, %kc_desc_addr : i64",
    "%kc_desc_stride = arith.constant 256 : i64",
]
DESC_DEF = re.compile(r"^%kc_desc_(?:mask|lo|c4|addr|hi|base|stride)\b")
SCF = re.compile(
    r'^(?:\}(?: \{kcert\.active_roles = array<i64: [\d, ]+>, kcert\.elected = (?:true|false)\}| \{loop_annotation = #llvm\.loop_annotation<unroll = <disable = true>>\})?|\} else \{|scf\.yield\b.*|(?:[%\w, ]+ = )?scf\.(?:for|if)\b.*\{)$'
)
GENERIC = re.compile(r'^(?:%[\w.]+(?:, %[\w.]+)* = )?"([a-z_]+\.[a-z_.0-9]+)"\(')
CUSTOM = re.compile(r'^(?:%[\w.]+(?:, %[\w.]+)* = )?((?:nvvm|llvm|gpu|arith|memref|vector|math)\.[a-z_][a-z_.0-9]*)\b')
WORKGROUP = re.compile(r"memref<[^>]*(?:, 3>|workgroup)")


def check(path: pathlib.Path, prims: set, typed: set, wgmma: bool = False, phased: bool = False) -> list:
    errors = []
    lines = [l.strip() for l in path.read_text().splitlines()]
    args = set()
    for l in lines:
        if l.startswith("^bb0("):
            args = set(re.findall(r"(%v\d+):", l))
    try:
        marker = next(i for i, l in enumerate(lines) if MARKER.match(l))
    except StopIteration:
        return ["no // kcert.dynamic_smem_bytes marker"]
    facts = {}
    seen_assume = 0
    for i, l in enumerate(lines[:marker]):
        if any(p.match(l) for p in WRAPPER) or SOFTWARE.match(l) or not l:
            continue
        m = BOUND[0].match(l) or ALIGN[1].match(l) or ALIGN[3].match(l)
        if m:
            continue
        m = BOUND[1].match(l)
        if m:
            if m.group(2) not in args:
                errors.append(f"line {i+1}: bound on {m.group(2)}, not a block argument")
            facts[m.group(1)] = ("bound", m.group(2))
            continue
        m = ALIGN[0].match(l)
        if m:
            if m.group(2) not in args:
                errors.append(f"line {i+1}: alignment of {m.group(2)}, not a block argument")
            continue
        m = ALIGN[2].match(l)
        if m:
            continue
        m = ALIGN[4].match(l)
        if m:
            facts[m.group(1)] = ("alignment", m.group(2))
            continue
        m = ASSUME.match(l)
        if m:
            seen_assume += 1
            if m.group(1) not in facts:
                errors.append(f"line {i+1}: assume of {m.group(1)}, which no bound or alignment line defines")
            continue
        errors.append(f"line {i+1}: unplaced prelude line: {l[:120]}")
    body = lines[marker + 1:]
    skip = set()
    if phased:
        first = 0
    elif wgmma:
        start = [i for i, l in enumerate(body) if l == DESC_LINES[0]]
        if len(start) != 1 or body[start[0]:start[0] + len(DESC_LINES)] != DESC_LINES:
            errors.append("expected the seven descriptor lines of review 041 D2, once and consecutively")
        else:
            skip = set(range(start[0], start[0] + len(DESC_LINES)))
        for i, l in enumerate(body):
            if i not in skip and DESC_DEF.match(l):
                errors.append(f"line {marker+2+i}: a descriptor field defined outside the D2 lines: {l[:120]}")
        first = 0
    else:
        for j in range(3):
            m = PRELUDE.match(body[j]) if j < len(body) else None
            if not m or m.group(2) not in args:
                errors.append(f"line {marker+2+j}: expected the composite prelude (aligned base of a block argument)")
        first = 3
    try:
        ret = max(i for i, l in enumerate(body) if l == "gpu.return")
    except ValueError:
        return errors + ["no gpu.return"]
    counts = {}
    if skip:
        counts["desc-prelude"] = len(skip)
    for k, l in enumerate(body[first:ret], start=marker + 2 + first):
        if k - marker - 2 in skip or not l or l.startswith("//"):
            continue
        if "llvm.intr.assume" in l:
            errors.append(f"line {k}: llvm.intr.assume in the body")
            continue
        if SCF.match(l):
            name = "scf"
        else:
            g = GENERIC.match(l)
            if g:
                name = g.group(1)
                if name not in prims:
                    errors.append(f"line {k}: generic op {name} not in async_prim_names")
                elif name in ("memref.load", "memref.store") and WORKGROUP.search(l):
                    errors.append(f"line {k}: workgroup {name}")
            else:
                c = CUSTOM.match(l)
                if not c:
                    errors.append(f"line {k}: unparsed line: {l[:120]}")
                    continue
                name = c.group(1)
                if name not in typed:
                    errors.append(f"line {k}: custom-form op {name} not printed by the typed ops")
                elif name in ("memref.load", "memref.store") and WORKGROUP.search(l):
                    errors.append(f"line {k}: workgroup {name}")
        counts[name] = counts.get(name, 0) + 1
    for l in body[ret + 1:]:
        if not any(p.match(l) for p in WRAPPER):
            errors.append(f"unplaced line after gpu.return: {l[:120]}")
    print(f"{path.name}: {seen_assume} prelude assumes, ops " +
          ", ".join(f"{n}={c}" for n, c in sorted(counts.items())))
    return errors


def main(paths) -> int:
    wgmma = "--wgmma" in paths
    phased = "--phased" in paths
    paths = [p for p in paths if p not in ("--wgmma", "--phased")]
    prims, typed = prim_names(), typed_names()
    if not prims or not typed:
        print("FAIL: could not read the op lists")
        return 1
    bad = 0
    for p in map(pathlib.Path, paths):
        errors = check(p, prims, typed, wgmma, phased)
        for e in errors[:20]:
            print(f"FAIL {p.name}: {e}")
        bad += bool(errors)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
