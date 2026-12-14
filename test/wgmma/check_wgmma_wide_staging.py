#!/usr/bin/env python3
"""CPU check of the wide wgmma kernels' staging arithmetic against the Rocq plan (#598, with #597's aligned starts).

For each wide emission (emit/WgmmaWideGemmPrinter.v), this evaluates the printed straight-line `index`
arithmetic of the consumers' rounding pass (constants, gpu.thread_id, addi, subi, muli, divui, remui, xori) for
each of the 256 consumer threads, at the first two chunks (operand stages 0 and 1, raw stages 0 and 1) and for
every `pad mod 4`, and checks:

- every raw read decodes, with the raw box layout of the printed tensor maps (A [W x 128] and the transposed B
  [W x NT] row-major with W = CH + 4 and the start shift sh = (4 - pad mod 4) mod 4; the row-major B [NT x CH]),
  to an element of the chunk, and each element of the A block tile and the B tile is read exactly once;
- every store index is the Rocq word index of that element in the chunk's operand stage
  (analyses/wgmma/WgmmaWidePlan.v: `ww_a_word_index`, `ww_b_word_index`; split: the hi word at
  `ww_split_position p 0` and the lo word at `ww_split_position p 1`), evaluated with vm_compute;
- the vectorised pass of the single kernel (P2, taken when sh = 0, i.e. pad mod 4 = 0): every printed 16-byte
  vector (`llvm.load`/`llvm.store` through the pointers built from the index values `%kww_vacr`, `%kww_vacd`,
  `%kww_vbcr`, `%kww_vbcd`, `%kww_nbi`, `%kww_nb<g>d` and the constant `llvm.getelementptr` offsets) is 16-byte
  aligned, reads 4 consecutive K positions of one raw row inside the box (the row-major B: four scalar words of one
  column), and stores them at the 4 consecutive Rocq word indices of those 4 elements; each element is read once; and
  every warp-level access (quarter warps for 16-byte accesses) touches each shared-memory bank once, with no conflict;
- the producer's printed TMA destinations (`%kww_lra`, `%kww_lrba`, `%kww_lrb`) and transaction bytes
  (`%kww_tx`) agree with where the consumers read (raw stage r at raw0 + r * lrb, B at + lrba) and with the box
  sizes, and the A and transposed-B box starts are the aligned `k - pad - sh`.

- the order of the raw-stage release (trusted detail of emit/WgmmaWideGemmPrinter.v, `ww_pass`): the one
  `nvvm.mbarrier.arrive` on the raw stage's empty mbarrier follows every raw read and every operand-stage store of the
  pass (vector and scalar branches, single and split) and follows the async-proxy fence, which itself follows
  every such access (#1702 Part 2, Option A: the fence orders the generic reads before the TMA refill);
- the paired epilogue (`ww_epilogue_pairs`): present exactly in the single kernel's pair option (request `wide-pair`) when N is even; the default and
  the split kernel keep the scalar epilogue; for each of the 256 consumer threads
  the pairs of registers (2m, 2m+1) are the outputs (r, c) and (r, c+1) with c even, the scalar epilogue's own
  addresses, an even element offset (8-byte aligned for an 8-byte aligned base), and together the pairs cover every
  element of the 64 x NT machine tile exactly once.

Usage: check_wgmma_wide_staging.py <work directory> <report.json> <candidate.mlir[.gz]>...
Run under the toolchain activation after building analyses/wgmma/WgmmaWidePlan.vo.
"""
import gzip
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
INDEX_OP = re.compile(r"^\s*(%kw[wg]_\w+) = arith\.(addi|subi|muli|divui|remui|xori|maxui) (%kw[wg]_\w+), (%kw[wg]_\w+) : index$")
INDEX_CONSTANT = re.compile(r"^\s*(%kw[wg]_\w+) = arith\.constant (-?\d+) : index$")
I64_CONSTANT = re.compile(r"^\s*(%kww_\w+) = arith\.constant (-?\d+) : (?:i64|i32)$")
OPS = {"addi": lambda a, b: a + b, "subi": lambda a, b: a - b, "muli": lambda a, b: a * b,
       "divui": lambda a, b: a // b, "remui": lambda a, b: a % b, "xori": lambda a, b: a ^ b, "maxui": max}


class Arithmetic:
    def __init__(self, text):
        self.defs, self.scalars = {}, {}
        for line in text.splitlines():
            m = INDEX_OP.match(line)
            if m:
                self.defs[m.group(1)] = (m.group(2), m.group(3), m.group(4))
                continue
            m = INDEX_CONSTANT.match(line)
            if m:
                self.defs[m.group(1)] = ("constant", int(m.group(2)))
                continue
            m = I64_CONSTANT.match(line)
            if m:
                self.scalars[m.group(1)] = int(m.group(2))

    def value(self, name, seeds):
        if name in seeds:
            return seeds[name]
        op = self.defs.get(name)
        if op is None:
            raise SystemExit(f"FAILED: no index definition of {name}")
        if op[0] == "constant":
            return op[1]
        result = OPS[op[0]](self.value(op[1], seeds), self.value(op[2], seeds))
        seeds[name] = result
        return result


def rocq_words(work):
    """ww_a_word_index / ww_b_word_index of both kinds and both operand stages, by vm_compute."""
    lines = ["From Stdlib Require Import ZArith Lists.List.", "From Kcert.Analyses.wgmma Require Import WgmmaWidePlan.",
             "Import ListNotations.", "Set Printing Width 1000000."]
    for kind, n in (("WwSingle", 256), ("WwSplit", 192)):
        for stage in (0, 1):
            lines.append(f"Eval vm_compute in flat_map (fun r=>map (fun kk=>ww_a_word_index {kind} {stage} r kk) (seq 0 32)) (seq 0 128).")
            lines.append(f"Eval vm_compute in flat_map (fun r=>map (fun kk=>ww_b_word_index {kind} {stage} r kk) (seq 0 32)) (seq 0 {n}).")
    lines.append("Eval vm_compute in flat_map (fun p=>[ww_split_position p 0;ww_split_position p 1]) (seq 0 16).")
    vfile = work / "WgmmaWideStagingCheck.v"
    vfile.write_text("\n".join(lines) + "\n")
    flags = []
    for line in (ROOT / "_CoqProject").read_text().splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] == "-Q":
            flags += ["-Q", str(ROOT / parts[1]), parts[2]]
    run = subprocess.run(["rocq", "compile"] + flags + [str(vfile)], capture_output=True, text=True, cwd=work)
    (work / "rocq_wide_output.txt").write_text(run.stdout + run.stderr)
    if run.returncode != 0:
        raise SystemExit("FAILED: Rocq evaluation: " + run.stderr[-2000:])
    values, current = [], None
    for line in run.stdout.splitlines():
        if line.startswith("     = "):
            current = [line[len("     = "):]]
        elif current is not None and line.startswith("     : "):
            values.append([int(x) for x in re.findall(r"-?\d+", " ".join(current))])
            current = None
        elif current is not None:
            current.append(line.strip())
    if len(values) != 9:
        raise SystemExit("FAILED: unparsed Rocq output")
    words = {}
    for index, (split, n) in enumerate(((False, 256), (True, 192))):
        for stage in (0, 1):
            a, b = values[4 * index + 2 * stage], values[4 * index + 2 * stage + 1]
            words[(split, stage, "A")] = {(r, kk): a[32 * r + kk] for r in range(128) for kk in range(32)}
            words[(split, stage, "B")] = {(r, kk): b[32 * r + kk] for r in range(n) for kk in range(32)}
    positions = values[8]
    split_position = {(p, lo): positions[2 * p + lo] for p in range(16) for lo in (0, 1)}
    return words, split_position


def read(path):
    data = Path(path).read_bytes()
    return gzip.decompress(data).decode() if str(path).endswith(".gz") else data.decode()


GEP = re.compile(r"^\s*(%kww_\w+) = llvm\.getelementptr (%kww_\w+)\[(\d+)\] : \(!llvm\.ptr<3>\) -> !llvm\.ptr<3>, i32$", re.M)


def wavefronts(lane_words, phase):
    """Shared-memory wavefronts of one warp access: lane_words[l] are the 4-byte words lane l touches. A phase is
    32 lanes of 4-byte accesses or 8 lanes (a quarter warp) of 16-byte accesses; a wavefront serves one word per bank."""
    total = 0
    for start in range(0, 32, phase):
        banks = {}
        for words in lane_words[start:start + phase]:
            for w in words:
                banks.setdefault(w % 32, set()).add(w)
        total += max(len(v) for v in banks.values())
    return total


def vector_check(text, arith, words, transposed, bn, ch, problems):
    """The vectorised pass (sh = 0): see the module docstring."""
    geps = {m.group(1): (m.group(2), int(m.group(3))) for m in GEP.finditer(text)}
    width = ch + 4
    raw_a, s = 4 * width * 128, arith.scalars
    stage_words = (16384 + 128 * bn) // 4
    seen = {"A": {}, "B": {}}
    conflicts = {}
    for gg in (0, 1):
        seeds_common = {"%kww_pad": 0, "%kww_gg": gg}
        accesses = {}
        for tid in range(128, 384):
            seeds = dict(seeds_common, **{"%kww_tid": tid})
            craw, cob = arith.value("%kww_craw", seeds), arith.value("%kww_cob", seeds)
            stage = gg % 2
            ct = tid - 128

            def vec(operand, src_idx, src_geps, dst_getter, count, rows, row_major=False):
                for i in range(count):
                    src_name, n = src_geps(i)
                    src = arith.value(src_idx, seeds) + n
                    dst, group = dst_getter(i, seeds)
                    rel = src - craw - (0 if operand == "A" else raw_a // 4)
                    if row_major:
                        raise SystemExit("row-major vectors are built from scalar loads")
                    r, kk = divmod(rel, width)
                    if not (0 <= r < rows and 0 <= kk <= ch - 4 and kk % 4 == 0 and src % 4 == 0 and dst % 4 == 0):
                        problems.append(f"gg {gg} tid {tid} {operand} vector {i}: raw word {rel}, row {r}, position {kk}, dst {dst}")
                        continue
                    dst_rel = dst - cob + stage * stage_words
                    table = words[(False, stage, operand)]
                    for u in range(4):
                        if seen[operand].setdefault((r, kk + u), tid) != tid or table[(r, kk + u)] != dst_rel + u:
                            problems.append(f"gg {gg} tid {tid} {operand} ({r},{kk + u}): store {dst_rel + u}, Rocq {table[(r, kk + u)]}")
                    accesses.setdefault((operand, "ld", i), {})[tid] = [src + u for u in range(4)]
                    accesses.setdefault((operand, "st", i), {})[tid] = [dst + u for u in range(4)]

            vec("A", "%kww_vacr", lambda i: geps[f"%kww_va{i}p"],
                lambda i, sd: (arith.value("%kww_vacd", sd) + geps[f"%kww_va{i}q"][1], i), 4, 128)
            if transposed:
                vec("B", "%kww_vbcr", lambda i: geps[f"%kww_vb{i}p"],
                    lambda i, sd: (arith.value("%kww_vbcd", sd) + geps[f"%kww_vb{i}q"][1], i), 8, bn)
            else:
                for g in range(8):
                    dst = arith.value(f"%kww_nb{g}d", seeds)
                    dst_rel = dst - cob + stage * stage_words
                    if dst % 4:
                        problems.append(f"tid {tid} NN B group {g}: unaligned dst {dst}")
                    table = words[(False, stage, "B")]
                    for u in range(4):
                        kk0 = 4 * g + u
                        src = arith.value("%kww_nbi", seeds) + geps[f"%kww_nb{kk0}p"][1]
                        rel = src - craw - raw_a // 4
                        kk, n = divmod(rel, bn)
                        if kk != kk0 or not 0 <= n < bn:
                            problems.append(f"tid {tid} NN B word {kk0}: raw word {rel} is ({kk},{n})")
                            continue
                        if seen["B"].setdefault((n, kk0), tid) != tid or table[(n, kk0)] != dst_rel + u:
                            problems.append(f"gg {gg} tid {tid} B ({n},{kk0}): store {dst_rel + u}, Rocq {table[(n, kk0)]}")
                        accesses.setdefault(("B", "ld", kk0), {})[tid] = [src]
                    accesses.setdefault(("B", "st", g), {})[tid] = [dst + u for u in range(4)]
        for key, per_thread in accesses.items():
            if len(per_thread) != 256:
                continue    # a vector that did not decode is already a problem
            for warp in range(4, 12):
                lanes = [per_thread[32 * warp + l] for l in range(32)]
                w = wavefronts(lanes, 8 if len(lanes[0]) == 4 else 32)
                ideal = 4 if len(lanes[0]) == 4 else 1
                conflicts[key] = max(conflicts.get(key, 0), w)
                if w != ideal:
                    problems.append(f"bank conflict {key} warp {warp}: {w} wavefronts, ideal {ideal}")
    for operand, rows in (("A", 128), ("B", bn)):
        expected = {(r, kk) for r in range(rows) for kk in range(ch)}
        if set(seen[operand]) != expected:
            problems.append(f"vector pass {operand}: {len(seen[operand])} elements, {len(expected)} expected")
    return conflicts


def order_check(text, split, problems):
    """One release of the raw stage per chunk, after the async-proxy fence, which follows every raw read and stage
    store (#1702 Part 2, Option A)."""
    lines = text.splitlines()
    arrive = [i for i, l in enumerate(lines) if re.search(r"= nvvm\.mbarrier\.arrive %kww_ce : ", l)]
    if len(arrive) != 1:
        problems.append(f"{len(arrive)} raw-stage releases, expected one")
        return
    fence = next(i for i, l in enumerate(lines) if "nvvm.fence.proxy" in l)
    accesses = [i for i, l in enumerate(lines[:arrive[0]])
                if re.search(r"memref\.(load|store) .*%kww_sm\[|llvm\.(load|store) ", l)]
    if not accesses or max(accesses) > fence or fence > arrive[0]:
        problems.append("the fence is not after every raw read and stage store, or the release is not after the fence")


def epilogue_check(text, arith, bn, split, problems):
    n = re.search(r"%kww_e0ck = arith\.cmpi ult, %kww_e0c, (%kww_c\d+) : index", text)
    if n is None:
        problems.append("no epilogue")
        return False
    cols = arith.value(n.group(1), {})
    paired = "%kww_cvok" in text
    option = "%kww_pv2" in text      # the pair option ("wide-pair"); off by default (the text of P2)
    if paired != (cols % 2 == 0 and not split and option):
        problems.append(f"paired epilogue present {paired} for N = {cols}, pair option {option}")
        return paired
    if not paired:
        return False
    regs = bn // 2
    stores = re.findall(r"llvm\.store (%kww_e(\d+)i1), %kww_e\d+p \{alignment = 8 : i64\} : vector<2xf32>, !llvm\.ptr", text)
    if sorted(int(m[1]) for m in stores) != list(range(0, regs, 2)):
        problems.append("the paired stores are not registers 0, 2, .., regs-2")
    for m in range(regs // 2):
        i = 2 * m
        a = re.search(rf"%kww_e{i}v = llvm\.extractvalue %[\w#]+\[{i}\] : .*\n.*%kww_e{i}w = llvm\.extractvalue %[\w#]+\[{i + 1}\]", text)
        if a is None:
            problems.append(f"pair {m}: not the registers {i} and {i + 1}")
    # The pairs cover the machine tile exactly once, with the scalar epilogue's own addresses.
    seen = set()
    for j in (0, 1):
        for lt in range(128):
            seeds = {"%kww_tid": 128 * (j + 1) + lt, "%kww_row0": 64 * j, "%kww_col0": 0}
            for m in range(regs // 2):
                r0, c0 = arith.value(f"%kww_e{2 * m}r", dict(seeds)), arith.value(f"%kww_e{2 * m}c", dict(seeds))
                r1, c1 = arith.value(f"%kww_e{2 * m + 1}r", dict(seeds)), arith.value(f"%kww_e{2 * m + 1}c", dict(seeds))
                if r1 != r0 or c1 != c0 + 1 or c0 % 2 or (r0 * cols + c0) % 2:
                    problems.append(f"pair {m} thread {lt}: ({r0},{c0}) and ({r1},{c1})")
                    return True
                for e in ((r0, c0), (r1, c1)):
                    if e in seen:
                        problems.append(f"output {e} stored twice")
                        return True
                    seen.add(e)
    if seen != {(r, c) for r in range(128) for c in range(bn)}:
        problems.append("the pairs do not cover the 128 x NT tile once")
    return True


def check(text, words, split_position):
    arith = Arithmetic(text)
    split = "#nvvm.shape<m = 64, n = 192, k = 8>" in text
    if not split and "#nvvm.shape<m = 64, n = 256, k = 8>" not in text:
        raise SystemExit("FAILED: not a wide emission")
    transposed = re.search(r"box\[%kww_pka, %kww_pcoli\]", text) is not None
    bn, ch = (192, 16) if split else (256, 32)
    width = ch + 4
    s = arith.scalars
    problems = []
    # The producer: destinations, box sizes and the aligned starts.
    raw_a = 4 * width * 128
    raw_b = 4 * (width if transposed else ch) * bn
    if s.get("%kww_lrba") != raw_a or s.get("%kww_lrb") != raw_a + raw_b or s.get("%kww_tx") != raw_a + raw_b:
        problems.append(f"raw stage sizes: lrba {s.get('%kww_lrba')} lrb {s.get('%kww_lrb')} tx {s.get('%kww_tx')}, "
                        f"expected {raw_a}, {raw_a + raw_b}")
    if re.search(r"box\[%kww_pka, %kww_prowi\]", text) is None:
        problems.append("the A box does not start at the aligned K coordinate")
    if not transposed and re.search(r"box\[%kww_pcoli, %kww_pkx\]", text) is None:
        problems.append("the row-major B box does not start at its K coordinate")
    for gg in (0, 1):
        for pad in range(4):
            shift = (4 - pad % 4) % 4
            seen = {"A": {}, "B": {}}
            for tid in range(128, 384):
                seeds = {"%kww_tid": tid, "%kww_pad": pad, "%kww_gg": gg}
                if arith.value("%kww_sh", seeds) != shift:
                    problems.append(f"sh at pad {pad} is {arith.value('%kww_sh', seeds)}")
                    break
                craw = arith.value("%kww_craw", seeds)
                cob = arith.value("%kww_cob", seeds)
                stage = gg % (3 if split else 2)
                if 4 * craw != s["%kww_lra"] + (gg % (4 if split else 2)) * s["%kww_lrb"]:
                    problems.append(f"raw stage base {4 * craw} differs from the producer's destination")
                ct = tid - 128
                for operand, count in (("A", ch // 2), ("B", (ch * bn // 256) if transposed or split else ch)):
                    for i in range(count):
                        p = f"%kww_r{operand.lower()}{i}"
                        src = arith.value(p + "s", seeds) - craw
                        if operand == "A":
                            r, rest = divmod(src, width)
                            kk = rest - shift
                            inside = 0 <= src < raw_a // 4 and 0 <= kk < ch and 0 <= r < 128
                        else:
                            src -= raw_a // 4
                            if transposed:
                                r, rest = divmod(src, width)
                                kk = rest - shift
                            else:
                                kk, r = divmod(src, bn)
                            inside = 0 <= src < raw_b // 4 and 0 <= kk < ch and 0 <= r < bn
                        if not inside:
                            problems.append(f"gg {gg} pad {pad} tid {tid} {operand} word {i}: read {src} outside the box")
                            continue
                        key = (r, kk)
                        if key in seen[operand]:
                            problems.append(f"gg {gg} pad {pad} {operand} element {key} read twice")
                        seen[operand][key] = tid
                        table = words[(split, stage, operand)]
                        dst = arith.value(p + "d", seeds) - cob + stage * ((16384 + 128 * bn) // 4)
                        if split:
                            want = table[(r, split_position[(kk, 0)])]
                            lo = arith.value(p + "e", seeds) - cob + stage * ((16384 + 128 * bn) // 4)
                            if lo != table[(r, split_position[(kk, 1)])]:
                                problems.append(f"{operand} {key} lo store {lo}, Rocq {table[(r, split_position[(kk, 1)])]}")
                        else:
                            want = table[(r, kk)]
                        if dst != want:
                            problems.append(f"gg {gg} pad {pad} tid {tid} {operand} {key}: store {dst}, Rocq {want}")
            for operand, rows in (("A", 128), ("B", bn)):
                expected = {(r, kk) for r in range(rows) for kk in range(ch)}
                if set(seen[operand]) != expected:
                    problems.append(f"gg {gg} pad {pad} {operand}: {len(seen[operand])} elements read, {len(expected)} expected")
    vectorised = "%kww_shz" in text
    if vectorised:
        if split:
            problems.append("a split emission has the vectorised pass")
        else:
            vector_check(text, arith, words, transposed, bn, ch, problems)
    elif not split:
        problems.append("a single emission without the vectorised pass")
    order_check(text, split, problems)
    paired = epilogue_check(text, arith, bn, split, problems)
    return {"split": split, "b_transposed": transposed, "vectorised": vectorised, "paired_epilogue": paired, "problems": problems[:20],
            "passed": not problems}


def main():
    work, report_path = Path(sys.argv[1]), Path(sys.argv[2])
    work.mkdir(parents=True, exist_ok=True)
    words, split_position = rocq_words(work)
    results = {}
    for path in sys.argv[3:]:
        results[path] = result = check(read(path), words, split_position)
        print(path, "PASSED" if result["passed"] else "FAILED " + "; ".join(result["problems"][:3]), flush=True)
    passed = all(r["passed"] for r in results.values())
    Path(report_path).write_text(json.dumps({"schema": "kcert.wgmma-wide-staging-check/v1", "passed": passed,
                                             "emissions": results}, indent=1) + "\n")
    print("PASSED" if passed else "FAILED")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
