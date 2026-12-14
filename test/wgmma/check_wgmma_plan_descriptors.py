#!/usr/bin/env python3
"""CPU check of the printed wgmma descriptors and staging against the Rocq plan and CuTe (#581, #583).

For the stage of emit/WgmmaTf32GemmPrinter.v (A: 64 x 32 TF32 words at byte 0, B: 128 x 32 at byte 8192,
K-major with the 128-byte swizzle, #583) this compares, for each of the four 8-column K slices (instruction steps):

- the descriptor constants printed in each given emission (%kwg_ka<st>, %kwg_kb<st>: the base-0 encodings
  the kernel adds to the shifted shared address);
- the Rocq values, evaluated with vm_compute from analyses/wgmma/WgmmaGemmPlan.v (no transcription):
  wg_descriptor_encode (wgg_a_descriptor 0 st) and (wgg_b_descriptor 0 st), wg_descriptor_validb of both,
  wg_k_address of every element (r, k), and the printer's store addresses 4 * wgg_a_word_index r (8*st+k)
  and 4 * wgg_b_word_index r (8*st+k);
- CuTe's make_gmma_desc<Major::K> descriptor and element addresses of the same tile
  (test/wgmma/cute_plan_oracle.cpp, Layout_K_SW128_Atom<tfloat32_t> tiled M first).

It also checks, from the Rocq addresses, that the two ring stages of the pipeline (#583: slices 0-1 and 2-3)
address disjoint words and together cover the 6144 words of the buffer once each.

For each emission it then evaluates the printed staging arithmetic itself (#583): the straight-line `index`
operations of the MLIR (constants, gpu.thread_id, addi, subi, muli, divui, remui, xori), for each of the 128
threads, at tile 0, chunk 0 and pad 0. For every staged word of the three half stages (s0: half 0 of chunk 0;
s1: half 1; s2: half 0 of the next chunk) it decodes the operand element (r, kk) of the printed load index and
checks that the printed store index is wgg_a_word_index r kk or wgg_b_word_index r kk (from Rocq), and that
each half stage stores every element of its 16 positions exactly once. The emission must carry the 1024-byte
alignment of the buffer and `wgmma.wait.group` 1 and 0.

Usage: check_wgmma_plan_descriptors.py <oracle.jsonl> <work directory> <report.json> <candidate.mlir[.gz]>...
Run under the toolchain activation after building analyses/wgmma/WgmmaGemmPlan.vo.
"""
import gzip
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CONSTANT = re.compile(r"%kwg_k([ab])([0-3]) = arith\.constant (-?\d+) : i64")
INDEX_OP = re.compile(r"^\s*(%kwg_\w+) = arith\.(addi|subi|muli|divui|remui|xori) (%kwg_\w+), (%kwg_\w+) : index$")
INDEX_CONSTANT = re.compile(r"^\s*(%kwg_\w+) = arith\.constant (-?\d+) : index$")
OPS = {"addi": lambda a, b: a + b, "subi": lambda a, b: a - b, "muli": lambda a, b: a * b,
       "divui": lambda a, b: a // b, "remui": lambda a, b: a % b, "xori": lambda a, b: a ^ b}


def rocq_values(work):
    source = "\n".join([
        "From Stdlib Require Import ZArith Lists.List.",
        "From Kcert.Spec.machine Require Import WgmmaTf32Contraction.",
        "From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan.",
        "Import ListNotations.", "Open Scope Z_scope.", "Set Printing Width 1000000.",
        "Definition pairs (rows:nat) := flat_map (fun r=>map (fun k=>(r,k)) (seq 0 8)) (seq 0 rows).",
        "Definition stage (d:nat->wg_descriptor) (index:nat->nat->Z) (rows st:nat) :=",
        "  (wg_descriptor_encode (d st),wg_descriptor_validb (d st) rows,",
        "   map (fun p=>wg_k_address (d st) (fst p) (snd p)) (pairs rows),",
        "   map (fun p=>4*index (fst p) (8*st+snd p)%nat) (pairs rows)).",
    ] + [f"Eval vm_compute in stage (wgg_a_descriptor 0) wgg_a_word_index 64 {st}." for st in range(4)]
      + [f"Eval vm_compute in stage (wgg_b_descriptor 0) wgg_b_word_index 128 {st}." for st in range(4)]) + "\n"
    vfile = work / "WgmmaPlanCheck.v"
    vfile.write_text(source)
    flags = []
    for line in (ROOT / "_CoqProject").read_text().splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] == "-Q":
            flags += ["-Q", str(ROOT / parts[1]), parts[2]]
    run = subprocess.run(["rocq", "compile"] + flags + [str(vfile)], capture_output=True, text=True, cwd=work)
    (work / "rocq_output.txt").write_text(run.stdout + run.stderr)
    if run.returncode != 0:
        raise SystemExit("FAILED: Rocq evaluation: " + run.stderr[-2000:])
    values, current = [], None
    for line in run.stdout.splitlines():
        if line.startswith("     = "):
            current = [line[len("     = "):]]
        elif current is not None and line.startswith("     : "):
            values.append(" ".join(current))
            current = None
        elif current is not None:
            current.append(line.strip())
    parsed = []
    for value in values:
        match = re.fullmatch(r"\((-?\d+), (true|false), \[(.*)\], \[(.*)\]\)", value.strip())
        if not match:
            raise SystemExit("FAILED: unparsed Rocq output: " + value[:200])
        numbers = lambda text: [int(x) for x in re.findall(r"-?\d+", text)]
        parsed.append({"descriptor": int(match.group(1)), "valid": match.group(2) == "true",
                       "addresses": numbers(match.group(3)), "stores": numbers(match.group(4))})
    if len(parsed) != 8:
        raise SystemExit(f"FAILED: expected 8 Rocq evaluations, parsed {len(parsed)}")
    return {"A": parsed[:4], "B": parsed[4:]}


def emission_text(path):
    data = Path(path).read_bytes()
    return (gzip.decompress(data) if path.endswith(".gz") else data).decode()


def printed_constants(text, path):
    found = {}
    for operand, step, value in CONSTANT.findall(text):
        key = (operand.upper(), int(step))
        if key in found and found[key] != int(value):
            raise SystemExit(f"FAILED: two values for %kwg_k{operand}{step} in {path}")
        found[key] = int(value)
    if len(found) != 8:
        raise SystemExit(f"FAILED: {path} names {len(found)} of the 8 descriptor constants")
    return found


def word_map(rocq):
    """(operand, row, kk) -> Rocq word index of the printer's store (wgg_*_word_index)."""
    words = {}
    for operand, rows in (("A", 64), ("B", 128)):
        for step in range(4):
            stores = rocq[operand][step]["stores"]
            for r in range(rows):
                for k in range(8):
                    words[(operand, r, 8 * step + k)] = stores[8 * r + k] // 4
    return words


def ring_check(words):
    """The two ring stages address disjoint words and cover the buffer once each."""
    halves = [sorted(w for (op, r, kk), w in words.items() if kk // 16 == h) for h in (0, 1)]
    every = halves[0] + halves[1]
    return {"half_words": [len(h) for h in halves], "disjoint": not (set(halves[0]) & set(halves[1])),
            "covers_buffer_once": sorted(every) == list(range(6144))}


class Arithmetic:
    """The straight-line index arithmetic of an emission, evaluated per thread."""

    def __init__(self, text):
        self.defs = {}
        for line in text.splitlines():
            m = INDEX_OP.match(line)
            if m:
                self.defs[m.group(1)] = (m.group(2), m.group(3), m.group(4))
                continue
            m = INDEX_CONSTANT.match(line)
            if m:
                self.defs[m.group(1)] = ("constant", int(m.group(2)))

    def multiplier(self, name):
        op = self.defs[name]
        if op[0] != "muli":
            raise SystemExit(f"FAILED: {name} is not a product")
        return self.value(op[2], {})

    def value(self, name, seeds):
        if name in seeds:
            return seeds[name]
        op = self.defs.get(name)
        if op is None:
            raise SystemExit(f"FAILED: no index definition of {name}")
        if op[0] == "constant":
            return op[1]
        a, b = self.value(op[1], seeds), self.value(op[2], seeds)
        result = OPS[op[0]](a, b)
        seeds[name] = result
        return result


def tma_staging_check(text, words):
    """TMA staging (#585): each thread's rounding pass reads a staged box word and stores it at the Rocq word.

    The staged word index is decoded with the box layout of analyses/wgmma/WgmmaTmaStaging.v (A box
    [20 x 64] at word 6144; B box [128 x 16] row-major or [20 x 128] transposed at word 7424, row-major
    in shared memory; #597: a K-inner box starts sh = (4 - pad mod 4) mod 4 positions early, so element
    kl of the half is at inner offset kl + sh), for every pad mod 4; the element's store must be
    wgg_a_word_index / wgg_b_word_index of its chunk position, and each half stage must read every
    half element once."""
    arith = Arithmetic(text)
    transposed = re.search(r"box\[%kwg_s0tai, %kwg_col0i\]", text) is not None
    problems, counts = [], {}
    for stage, half, pad in ((s, h, p) for s, h in (("s0", 0), ("s1", 1), ("s2", 0)) for p in range(4)):
        shift = (4 - pad % 4) % 4
        seen = {"A": set(), "B": set()}
        for tid in range(128):
            seeds = {"%kwg_tid": tid, "%kwg_tile": 0, "%kwg_ch": 0, "%kwg_pad": pad}
            for operand, count in (("A", 8), ("B", 16)):
                for i in range(count):
                    p = f"%kwg_{stage}{operand.lower()}{i}"
                    src, dst = arith.value(p + "sx", seeds), arith.value(p + "d", seeds)
                    if operand == "A":
                        r, kl = divmod(src - 6144, 20)
                        kl -= shift
                        inside = 0 <= src - 6144 < 1280 and 0 <= kl < 16
                    elif transposed:
                        r, kl = divmod(src - 7424, 20)
                        kl -= shift
                        inside = 0 <= src - 7424 < 2560 and 0 <= kl < 16
                    else:
                        kl, r = divmod(src - 7424, 128)
                        inside = 0 <= src - 7424 < 2048
                    if not inside:
                        problems.append(f"{stage} thread {tid} {operand} word {i}: read {src} outside the box")
                        continue
                    kk = 16 * half + kl
                    if (r, kk) in seen[operand]:
                        problems.append(f"{stage} {operand} element {(r, kk)} read twice")
                    seen[operand].add((r, kk))
                    if words.get((operand, r, kk)) != dst:
                        problems.append(f"{stage} thread {tid} {operand} ({r},{kk}): store {dst}, "
                                        f"Rocq {words.get((operand, r, kk))}")
        for operand, rows in (("A", 64), ("B", 128)):
            expected = {(r, kk) for r in range(rows) for kk in range(16 * half, 16 * half + 16)}
            if seen[operand] != expected:
                problems.append(f"{stage} {operand}: {len(seen[operand])} elements read, {len(expected)} expected")
        counts[f"{stage}-pad{pad}"] = {operand: len(elements) for operand, elements in seen.items()}
    for needle in ("llvm.align = 1024 : i64", "nvvm.wgmma.wait.group.sync.aligned 1",
                   "nvvm.wgmma.wait.group.sync.aligned 0", "memref<9984xi32, 3>", "nvvm.mbarrier.init",
                   "nvvm.mbarrier.arrive.expect_tx", "nvvm.mbarrier.try_wait.parity", "nvvm.fence.mbarrier.init"):
        if needle not in text:
            problems.append(f"missing {needle!r}")
    return {"tma": True, "b_transposed": transposed, "elements": counts, "problems": problems[:20],
            "passed": not problems}


def staging_check(text, words):
    if "nvvm.cp.async.bulk.tensor" in text:
        return tma_staging_check(text, words)
    arith = Arithmetic(text)
    transposed = "%kwg_bcb0" in arith.defs
    pitch_a = arith.multiplier("%kwg_arb0")
    pitch_b = arith.multiplier("%kwg_bcb0") if transposed else arith.multiplier("%kwg_s0b0jn")
    problems, counts = [], {}
    for stage, half in (("s0", 0), ("s1", 1), ("s2", 0)):
        seen = {"A": set(), "B": set()}
        for tid in range(128):
            seeds = {"%kwg_tid": tid, "%kwg_tile": 0, "%kwg_ch": 0, "%kwg_pad": 0}
            for operand, count in (("A", 8), ("B", 16)):
                for i in range(count):
                    p = f"%kwg_{stage}{operand.lower()}{i}"
                    src, dst = arith.value(p + "src", seeds), arith.value(p + "d", seeds)
                    if operand == "A" or transposed:
                        r, k = divmod(src, pitch_a if operand == "A" else pitch_b)
                    else:
                        k, r = divmod(src, pitch_b)
                    kk = k % 32
                    if kk // 16 != half:
                        problems.append(f"{stage} thread {tid} {operand} word {i}: position {kk} outside half {half}")
                        continue
                    if (r, kk) in seen[operand]:
                        problems.append(f"{stage} {operand} element {(r, kk)} staged twice")
                    seen[operand].add((r, kk))
                    if words.get((operand, r, kk)) != dst:
                        problems.append(f"{stage} thread {tid} {operand} ({r},{kk}): store {dst}, "
                                        f"Rocq {words.get((operand, r, kk))}")
        for operand, rows in (("A", 64), ("B", 128)):
            expected = {(r, kk) for r in range(rows) for kk in range(16 * half, 16 * half + 16)}
            if seen[operand] != expected:
                problems.append(f"{stage} {operand}: {len(seen[operand])} elements staged, "
                                f"{len(expected)} expected")
        counts[stage] = {operand: len(elements) for operand, elements in seen.items()}
    for needle in ("llvm.align = 1024 : i64", "nvvm.wgmma.wait.group.sync.aligned 1",
                   "nvvm.wgmma.wait.group.sync.aligned 0"):
        if needle not in text:
            problems.append(f"missing {needle!r}")
    return {"b_transposed": transposed, "pitch_a": pitch_a, "pitch_b": pitch_b, "elements": counts,
            "problems": problems[:20], "passed": not problems}


def main():
    oracle, work, report_path = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    emissions = sys.argv[4:]
    work.mkdir(parents=True, exist_ok=True)
    cute = {}
    for line in oracle.read_text().splitlines():
        if line.strip():
            record = json.loads(line)
            cute[(record["operand"], record["slice"])] = record
    rocq = rocq_values(work)
    texts = {path: emission_text(path) for path in emissions}
    printed = {path: printed_constants(text, path) for path, text in texts.items()}
    rows, failures = [], []
    for operand in ("A", "B"):
        for step in range(4):
            r, c = rocq[operand][step], cute[(operand, step)]
            row = {"operand": operand, "step": step, "rocq_descriptor": r["descriptor"], "cute_descriptor": c["descriptor"],
                   "rocq_descriptor_hex": hex(r["descriptor"]), "rocq_valid": r["valid"],
                   "elements": len(c["addresses"]),
                   "rocq_addresses_equal_cute": r["addresses"] == c["addresses"],
                   "printer_stores_equal_rocq_addresses": r["stores"] == r["addresses"],
                   "printed": {Path(path).parent.name: values[(operand, step)] for path, values in printed.items()}}
            problems = []
            if r["descriptor"] != c["descriptor"]:
                problems.append("Rocq and CuTe descriptors differ")
            if not r["valid"]:
                problems.append("wg_descriptor_validb is false")
            if not row["rocq_addresses_equal_cute"]:
                problems.append("element addresses differ from CuTe")
            if not row["printer_stores_equal_rocq_addresses"]:
                problems.append("printer store addresses differ from wg_k_address")
            for name, value in row["printed"].items():
                if value != r["descriptor"]:
                    problems.append(f"printed constant of {name} differs")
            if problems:
                failures.append({"operand": operand, "step": step, "problems": problems})
            rows.append(row)
    words = word_map(rocq)
    ring = ring_check(words)
    if not (ring["disjoint"] and ring["covers_buffer_once"]):
        failures.append({"ring": ring})
    staging = {}
    for path, text in texts.items():
        staging[Path(path).parent.name] = result = staging_check(text, words)
        if not result["passed"]:
            failures.append({"emission": Path(path).parent.name, "staging": result["problems"]})
    report = {"schema": "kcert.wgmma-plan-descriptor-check/v2", "passed": not failures, "steps": rows,
              "ring": ring, "staging": staging,
              "emissions": [str(Path(p).parent.name) for p in emissions], "failures": failures}
    report_path.write_text(json.dumps(report, indent=1) + "\n")
    for row in rows:
        print(row["operand"], row["step"], row["rocq_descriptor_hex"], "cute", hex(row["cute_descriptor"]),
              "addresses", row["rocq_addresses_equal_cute"], "stores", row["printer_stores_equal_rocq_addresses"],
              "printed", sorted(set(row["printed"].values())))
    print("ring", json.dumps(ring))
    for name, result in staging.items():
        print("staging", name, "transposed" if result["b_transposed"] else "row-major", result["elements"],
              "PASSED" if result["passed"] else "FAILED " + "; ".join(result["problems"][:3]))
    print("PASSED" if not failures else "FAILED " + json.dumps(failures)[:4000])
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
