#!/usr/bin/env python3
"""CPU check of the pre-split wgmma kernel's printed staging arithmetic against the Rocq plan (#798, B3).

No selection prints the kernel yet (it waits for the pre-split recipe), so this evaluates the printed text itself:
a Rocq file prints `wp_native_body` (emit/WgmmaPresplitGemmPrinter.v) for sample print plans, the plan's word
indices (analyses/wgmma/WgmmaPresplitPlan.v) and the tensor maps (`wp_tma_maps`), with vm_compute. Then, for each
sample, it evaluates the straight-line `index` and `i32` arithmetic of the text (constants, gpu.thread_id, addi,
subi, muli, divui, remui, maxui, shrui, the index casts, select of a constant condition; the consumers count chunks
and form addresses in `i32`, whose values here are far below 2^31) and checks:

- the vote reads: for every operand stage (`wpl_stages`), every word a consumer thread loads (16-byte `vector.load`s)
  is a multiple of 4 and inside its stage; consumer warpgroup j reads exactly the words its own wgmma instructions read from the A
  tiles of the stage (both planes of its half; the Rocq element addresses `wpl_a_address` of every step of a chunk),
  and the two warpgroups together read every word of the B tiles (`wpl_b_address`) exactly once;
- the 12 instructions of a chunk read, in order, the planes and K slices of the plan (`wpl_a_lo`, `wpl_b_lo`,
  `wpl_slice` of steps 0..11), and the printed descriptor constants are the plan's (`ww_slice_descriptor` encodings,
  the lo-plane offsets `wpl_a_bytes`/16 and `wpl_b_bytes`/16), and the consumers' descriptor bases of every stage
  and both halves are the plan's A and B tiles (`(stage*SB + 8192*j) / 16` and `(stage*SB + 32768) / 16` from the
  arena base);
- the issue order of a chunk: its 12 instructions, their commit and `wgmma.wait_group 1` and the release of the
  previous chunk's stage come before the chunk's vote reads (the fold runs while the group does), and the
  promotion's `wgmma.wait_group 0` follows the chunk loop of a promotion group;
- the producer's TMA destinations (stage base `lsb * stage`, B at `lboff`) are the plan's tiles (`wpl_a_tile`,
  `wpl_b_tile` of plane 0), the transaction bytes are the bytes of the two boxes of the tensor maps, and the K
  coordinate of chunk c is `wpl_box_k pad c` for several kact (the printed pad is `wgg_pad kact`);
- the mbarriers and vote words lie after the ring and inside the arena of `kcert.dynamic_smem_bytes - 1024` bytes,
  and the consumers' full and empty mbarriers are the producer's.

Usage: check_wgmma_presplit_staging.py <work directory> [report.json]
Run under the toolchain activation after building emit/WgmmaPresplitGemmPrinter.vo.
The plan's stage count and tile N (`wpl_stages`, `wpl_tile_n`) are read from Rocq; STAGES is the stage count the
generated evaluations cover and must equal `wpl_stages`.
"""
import json
import re
import resource
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
NAME = r"%kwp_\w+"
INDEX_OP = re.compile(rf"^\s*({NAME}) = arith\.(addi|subi|muli|divui|remui|xori|maxui|shrui) ({NAME}|%v\d+), ({NAME}|%v\d+) : (?:index|i32)$")
CAST = re.compile(rf"^\s*({NAME}) = arith\.index_cast(?:ui)? ({NAME}) : (?:index to i32|i32 to index)$")
INDEX_SELECT = re.compile(rf"^\s*({NAME}) = arith\.select ({NAME}), ({NAME}), ({NAME}) : index$")
INDEX_CMP = re.compile(rf"^\s*({NAME}) = arith\.cmpi (eq|ult|ugt), ({NAME}|%v\d+), ({NAME}|%v\d+) : (?:index|i32)$")
CONSTANT = re.compile(rf"^\s*({NAME}) = arith\.constant (-?\d+) : (index|i64|i32)$")
VLOAD = re.compile(rf"^\s*({NAME}) = vector\.load %kwp_sm\[({NAME})\] \{{alignment = 16\}} : memref<(\d+)xi32, 3>, vector<4xi32>$")
MMA = re.compile(rf"^\s*(%kwp_u\d+) = nvvm\.wgmma\.mma_async (%kwp_d\w+), (%kwp_d\w+), ")
OPS = {"addi": lambda a, b: a + b, "subi": lambda a, b: a - b, "muli": lambda a, b: a * b,
       "divui": lambda a, b: a // b, "remui": lambda a, b: a % b, "xori": lambda a, b: a ^ b, "maxui": max,
       "shrui": lambda a, b: a >> b}
CMPS = {"eq": lambda a, b: a == b, "ult": lambda a, b: a < b, "ugt": lambda a, b: a > b}

STAGES = 3
# Sample plans: (rows cap, N, Kp, grid, kact values whose pad and box start are checked).
SAMPLES = [(300, 400, 64, 7, [64, 60, 33, 32]), (128, 192, 4096, 132, [4096, 4092, 4000]), (5, 6, 32, 1, [20, 32, 1])]


class Arithmetic:
    def __init__(self, text):
        self.defs, self.scalars = {}, {}
        for line in text.splitlines():
            for pattern, kind in ((INDEX_OP, "op"), (INDEX_SELECT, "select"), (INDEX_CMP, "cmp")):
                m = pattern.match(line)
                if m:
                    self.defs[m.group(1)] = (kind,) + m.groups()[1:]
                    break
            else:
                m = CAST.match(line)
                if m:
                    self.defs[m.group(1)] = ("cast", m.group(2))
                    continue
                m = CONSTANT.match(line)
                if m:
                    if m.group(3) in ("index", "i32"):
                        self.defs[m.group(1)] = ("constant", int(m.group(2)))
                    if m.group(3) != "index":
                        self.scalars[m.group(1)] = int(m.group(2))

    def value(self, name, seeds):
        if name in seeds:
            return seeds[name]
        op = self.defs.get(name)
        if op is None:
            raise SystemExit(f"FAILED: no index definition of {name}")
        if op[0] == "constant":
            result = op[1]
        elif op[0] == "op":
            result = OPS[op[1]](self.value(op[2], seeds), self.value(op[3], seeds))
        elif op[0] == "cast":
            result = self.value(op[1], seeds)
        elif op[0] == "cmp":
            result = CMPS[op[1]](self.value(op[2], seeds), self.value(op[3], seeds))
        else:
            result = self.value(op[2], seeds) if self.value(op[1], seeds) else self.value(op[3], seeds)
        seeds[name] = result
        return result


def rocq(work):
    lines = ["From Stdlib Require Import ZArith Lists.List Strings.String.",
             "From Kcert.Spec.machine Require Import WgmmaTf32Contraction PresplitTf32Gemm.",
             "From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan WgmmaWidePlan WgmmaPresplitPlan.",
             "From Kcert.Emit Require Import WgmmaTf32GemmPrinter WgmmaPresplitGemmPrinter.",
             "Import ListNotations.", "Open Scope string_scope.", "Set Printing Width 1000000."]
    for rows, n, kp, grid, _ in SAMPLES:
        lines.append(f"Definition sample_{rows}_{n}_{kp} := {{|wpp_shape:={{|gps_rows_cap:={rows};gps_columns:={n};"
                     f"gps_pitch:={kp};gps_a_lo:={rows * kp};gps_b_lo:={n * kp};gps_batch_rows:=0;gps_batch_stride:=0|}};wpp_grid:={grid};"
                     f"wpp_a:=0;wpp_b:=1;wpp_c:=2;wpp_rows:=3;wpp_count:=4;wpp_a_extent:={2 * rows * kp};"
                     f"wpp_b_extent:={2 * n * kp};wpp_c_extent:={rows * n};wpp_a_position:=0;wpp_b_position:=1;"
                     f"wpp_rows_position:=3;wpp_count_position:=4;wpp_c_position:=2|}}.")
    # words read by the A descriptors of half h and the B descriptors at stage `stage` (base 0), steps 0..11
    lines += [
        "Definition a_words (stage h:nat) := flat_map (fun st=>flat_map (fun m=>map (fun k=>"
        "((wpl_a_tile 0 stage (wpl_a_lo st)+4*wgg_swizzle_word (Z.of_nat (32*(64*h+m)+(8*wpl_slice st+k))))/4)%Z)"
        " (seq 0 8)) (seq 0 64)) (seq 0 12).",
        "Definition b_words (stage:nat) := flat_map (fun st=>flat_map (fun n=>map (fun k=>"
        "((wpl_b_tile 0 stage (wpl_b_lo st)+4*wgg_swizzle_word (Z.of_nat (32*n+(8*wpl_slice st+k))))/4)%Z)"
        " (seq 0 8)) (seq 0 wpl_tile_n)) (seq 0 12).",
    ]
    evals = ["[wpl_stages;wpl_tile_n]"]
    for stage in range(STAGES):
        evals += [f"a_words {stage} 0", f"a_words {stage} 1", f"b_words {stage}"]
    evals += [f"map (fun st=>[Z.of_nat (wpl_a_lo st);Z.of_nat (wpl_b_lo st);Z.of_nat (wpl_slice st)]) (seq 0 12)",
              "map (fun q=>wg_descriptor_encode (ww_slice_descriptor q)) (seq 0 4)",
              "[wpl_a_bytes;wpl_b_bytes;wpl_b_offset;wpl_stage_bytes;wpl_ring_bytes;wpl_a_tile 0 1 0;wpl_b_tile 0 1 0]"]
    for rows, n, kp, grid, kacts in SAMPLES:
        evals.append("[" + ";".join(f"wpl_box_k (wgg_pad {k}) {c}" for k in kacts for c in (0, 1, 2)) + "]")
        evals.append(f"map (fun m=>[Z.of_nat (wgm_box_inner m);Z.of_nat (wgm_box_outer m);Z.of_nat (wgm_stage_word m);"
                     f"Z.of_nat (wgm_plane_stride m);Z.of_nat (wgm_stride m)]) (wp_tma_maps sample_{rows}_{n}_{kp})")
        evals.append(f"wp_native_body sample_{rows}_{n}_{kp} false")
        evals.append(f"wp_native_body sample_{rows}_{n}_{kp} true")
    lines += [f"Eval vm_compute in {e}." for e in evals]
    vfile = work / "WgmmaPresplitStagingCheck.v"
    vfile.write_text("\n".join(lines) + "\n")
    flags = []
    for line in (ROOT / "_CoqProject").read_text().splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] == "-Q":
            flags += ["-Q", str(ROOT / parts[1]), parts[2]]
    # The printed text is long: evaluating and printing it needs a deep OCaml stack.
    hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
    run = subprocess.run(["rocq", "compile"] + flags + [str(vfile)], capture_output=True, text=True, cwd=work,
                         preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_STACK, (hard, hard)))
    (work / "rocq_presplit_output.txt").write_text(run.stdout + run.stderr)
    if run.returncode != 0:
        raise SystemExit("FAILED: Rocq evaluation: " + run.stderr[-3000:])
    values, current = [], None
    for line in run.stdout.split("\n"):
        if current is None and line.startswith("     = "):
            current = [line[len("     = "):]]
        elif current is not None and line.startswith("     : "):
            values.append("\n".join(current))
            current = None
        elif current is not None:
            current.append(line)
    if len(values) != len(evals):
        raise SystemExit(f"FAILED: unparsed Rocq output ({len(values)} of {len(evals)})")
    return values


def ints(text):
    return [int(x) for x in re.findall(r"-?\d+", text)]


def string_value(text):
    text = text.strip()
    if not text.startswith('"') or not text.endswith('"'):
        raise SystemExit("FAILED: the kernel text is not a string")
    return text[1:-1].replace('""', '"')


def check_sample(sample, text, words, steps, slices, consts, boxk, maps, geometry, report):
    rows, n, kp, grid, kacts = sample
    stages, tile_n = geometry
    arith = Arithmetic(text)
    a_bytes, b_bytes, b_off, stage_bytes, ring_bytes, a_tile1, b_tile1 = consts
    # --- the arena
    m = re.search(r"// kcert\.dynamic_smem_bytes = (\d+)", text)
    total = int(m.group(1)) - 1024
    sm_words = {int(x) for x in re.findall(r"memref<(\d+)xi32, 3>", text)}
    if sm_words != {total // 4}:
        raise SystemExit("FAILED: the shared view differs from the arena")
    full0, empty0 = arith.scalars["%kwp_lfull"], arith.scalars["%kwp_lempty"]
    if not (ring_bytes <= full0 < empty0 and empty0 + 16 <= total and full0 + 16 <= empty0):
        raise SystemExit("FAILED: the mbarriers overlap the ring or leave the arena")
    vote_word = None
    for line in text.splitlines():
        mm = re.match(r"^\s*%kwp_vbase = arith\.addi %kwp_vp16, (%kwp_c\d+) : index$", line)
        if mm:
            vote_word = arith.value(mm.group(1), {})
    if vote_word is None or 4 * vote_word < empty0 + 16 or 4 * vote_word + 128 > total:
        raise SystemExit("FAILED: the vote words overlap the mbarriers or leave the arena")
    # --- the vote reads
    loads = [(mm.group(1), mm.group(2)) for mm in map(VLOAD.match, text.splitlines()) if mm]
    expected_loads = 8 + 2 * tile_n * 32 // 1024
    if len(loads) != expected_loads:
        raise SystemExit(f"FAILED: {len(loads)} vector loads per chunk, expected {expected_loads}")
    for stage in range(stages):
        base = stage * stage_bytes // 4
        a_read = {0: [], 1: []}
        b_read = []
        for tid in range(128, 384):
            seeds = {"%kwp_tid": tid, "%kwp_hg": stage}
            for name, index in loads:
                w = arith.value(index, dict(seeds))
                if w % 4 or not base <= w < base + stage_bytes // 4:
                    raise SystemExit(f"FAILED: vote load {name} of thread {tid} at word {w}")
                four = [w + i for i in range(4)]
                if name.startswith("%kwp_kb"):
                    b_read += four
                else:
                    a_read[(tid - 128) // 128] += four
        for h in (0, 1):
            expect = words[(stage, "A", h)]
            if sorted(a_read[h]) != sorted(set(expect)) or len(set(a_read[h])) != len(a_read[h]):
                raise SystemExit(f"FAILED: warpgroup {h} does not check exactly its A words at stage {stage}")
        expect = words[(stage, "B")]
        if sorted(b_read) != sorted(set(expect)):
            raise SystemExit(f"FAILED: the consumers do not check every B word exactly once at stage {stage}")
    report["vote_reads"] = f"each A half and the B tiles, exactly once, at all {stages} stages"
    # --- the instructions of a chunk
    mmas = [mm for mm in map(MMA.match, text.splitlines()) if mm]
    if len(mmas) != 12:
        raise SystemExit("FAILED: a chunk has not 12 instructions")
    for st, mm in enumerate(mmas):
        a_lo, b_lo, q = steps[st]
        da, db = mm.group(2), mm.group(3)
        if da != f"%kwp_da{'l' if a_lo else 'h'}{q}" or db != f"%kwp_db{'l' if b_lo else 'h'}{q}":
            raise SystemExit(f"FAILED: step {st} reads {da}, {db}")
    if [arith.scalars[f"%kwp_ks{q}"] for q in range(4)] != slices:
        raise SystemExit("FAILED: the slice encodings differ from the plan")
    if arith.scalars["%kwp_lalo"] * 16 != a_bytes or arith.scalars["%kwp_lblo"] * 16 != b_bytes:
        raise SystemExit("FAILED: the plane offsets differ from the plan")
    # the descriptor bases (hi planes) of each stage and half, from the arena base smw = 0
    for stage in range(stages):
        for j in (0, 1):
            seeds = {"%kwp_tid": 128 * (j + 1), "%kwp_hg": stage, "%kwp_smw": 0}
            if arith.value("%kwp_caw", dict(seeds)) * 16 != stage * stage_bytes + j * (a_bytes // 2) or \
                    arith.value("%kwp_cbw", dict(seeds)) * 16 != stage * stage_bytes + b_off:
                raise SystemExit(f"FAILED: the descriptor bases of stage {stage}, half {j}")
    for line in ("%kwp_cah = arith.extui %kwp_caw : i32 to i64", "%kwp_cbh = arith.extui %kwp_cbw : i32 to i64",
                 f"%kwp_cfo = arith.addi %kwp_smw, %kwp_w{full0} : i32",
                 f"%kwp_rpeo = arith.addi %kwp_smw, %kwp_w{empty0} : i32",
                 f"%kwp_rleo = arith.addi %kwp_smw, %kwp_w{empty0} : i32",
                 "%kwp_smw = arith.trunci %kwp_smq : i64 to i32"):
        if line not in text:
            raise SystemExit(f"FAILED: missing {line}")
    for name in ("%kwp_cfm", "%kwp_rpem", "%kwp_rlem"):
        if not re.search(rf"{name} = arith\.muli %kwp_\w+, %kwp_w8 : i32", text) or arith.scalars["%kwp_w8"] != 8:
            raise SystemExit(f"FAILED: the mbarrier stride of {name}")
    if arith.scalars["%kwp_lsb"] != stage_bytes or arith.scalars["%kwp_lboff"] != b_off:
        raise SystemExit("FAILED: the stage geometry differs from the plan")
    if a_tile1 != stage_bytes or b_tile1 != stage_bytes + b_off:
        raise SystemExit("FAILED: the plan's tiles moved")
    for line in ("%kwp_csw = arith.muli %kwp_cs, %kwp_w" + str(stage_bytes // 4) + " : i32",
                 "%kwp_cal = arith.addi %kwp_csw, %kwp_w" + str(a_bytes // 4) + " : i32",
                 "%kwp_bw0 = arith.addi %kwp_ct4, %kwp_c" + str(b_off // 4) + " : index"):
        if line not in text:
            raise SystemExit(f"FAILED: missing {line}")
    # --- the producer
    (ai, ao, aw, ap, astr), (bi, bo, bw, bp, bstr) = maps
    if aw != 0 or bw != b_off // 4 or (ai, ao, bi, bo) != (32, 128, 32, tile_n) or (ap, bp) != (rows * kp, n * kp) or \
            astr != kp or bstr != kp:
        raise SystemExit("FAILED: the tensor maps differ from the stage")
    if arith.scalars["%kwp_tx"] != 4 * 2 * (ai * ao + bi * bo) or arith.scalars["%kwp_tx"] != stage_bytes:
        raise SystemExit("FAILED: the transaction bytes differ from the boxes")
    for frag in ("%kwp_pkx = arith.subi %kwp_pki, %kwp_padi : i32", "box[%kwp_pkx, %kwp_prowi, %kwp_zplane]",
                 "box[%kwp_pkx, %kwp_pcoli, %kwp_zplane]", "%kwp_pbq = arith.addi %kwp_paq, %kwp_lboff : i64",
                 "%kwp_prm = arith.muli %kwp_prk, %kwp_lsb : i64", "%kwp_pk = arith.muli %kwp_pc, %kwp_c32 : index"):
        if frag not in text:
            raise SystemExit(f"FAILED: missing {frag}")
    i = 0
    for kact in kacts:
        seeds = {"%v4": kact}
        pad = arith.value("%kwp_pad", dict(seeds))
        fast = arith.value("%kwp_fast", dict(seeds))
        if fast != (kact % 4 == 0):
            raise SystemExit(f"FAILED: the fast path condition at kact {kact}")
        for c in (0, 1, 2):
            if 32 * c - pad != boxk[i]:
                raise SystemExit(f"FAILED: the box start of chunk {c} at kact {kact}")
            if fast and boxk[i] % 4:
                raise SystemExit(f"FAILED: an unaligned box start on the fast path at kact {kact}")
            i += 1
    report["producer"] = "stage bases, B offset, transaction bytes and box starts match the plan"
    # --- the issue order of a chunk: issue, wait_group 1, release of the previous stage, then the vote reads
    lines = text.splitlines()
    first = lambda pred: next(i for i, line in enumerate(lines) if pred(line))
    mma0 = first(lambda line: MMA.match(line))
    commit = first(lambda line: "nvvm.wgmma.commit.group.sync.aligned" in line)
    wait1 = first(lambda line: "nvvm.wgmma.wait.group.sync.aligned 1" in line)
    release = first(lambda line: "%kwp_rpt = nvvm.mbarrier.arrive" in line)
    load0 = first(lambda line: VLOAD.match(line))
    wait0 = first(lambda line: "nvvm.wgmma.wait.group.sync.aligned 0" in line)
    inner = first(lambda line: "%kwp_in:4 = scf.for" in line)
    if not inner < mma0 < commit < wait1 < release < load0 < wait0:
        raise SystemExit("FAILED: the issue order of a chunk")
    if sum("nvvm.wgmma.wait.group.sync.aligned" in line for line in lines) != 2:
        raise SystemExit("FAILED: a chunk loop has not one wait_group 1 and one wait_group 0")
    report["issue_order"] = "wait full, 12 wgmma, commit, wait_group 1, release, vote reads; wait_group 0 per group"


PAIR_STORE = re.compile(r"^\s*vector\.store (%kwp_xp(\d+)v), %v2\[(%kwp_xp\d+i)\] \{alignment = 8\} : "
                        r"memref<\d+xf32>, vector<2xf32>$")
SCALAR_STORE = re.compile(r"^\s*memref\.store %kwp_e(\d+)v, %v2\[%kwp_e\d+i\] : memref<\d+xf32>$")


def check_pairs(sample, text, paired, report):
    """The paired epilogue (wp_epilogue_pairs, printed when wp_c_pairsb holds) against the 4-byte one: the two texts
    differ only in the epilogue; per consumer thread and tile, pair p writes words (r*N + c, r*N + c + 1) with
    (r, c) and (r, c + 1) the outputs of registers 2p and 2p + 1 of the 4-byte epilogue, from those registers, with
    an 8-byte aligned store (r*N + c even for an even N), under the active-row test and c + 1 < N."""
    rows, n, kp, grid, _ = sample
    def strip(t):
        a, b = t.index("%kwp_row0w = "), t.index("} else {", t.index("%kwp_row0w = "))
        return t[:a] + t[b:]
    if strip(text) != strip(paired):
        raise SystemExit("FAILED: the paired kernel differs from the 4-byte kernel outside the epilogue")
    scalar = [int(m.group(1)) for m in map(SCALAR_STORE.match, text.splitlines()) if m]
    stores = [m for m in map(PAIR_STORE.match, paired.splitlines()) if m]
    if sorted(scalar) != list(range(80)) or sorted(int(m.group(2)) for m in stores) != list(range(40)):
        raise SystemExit("FAILED: the epilogues do not store 80 words and 40 pairs")
    if any(SCALAR_STORE.match(line) for line in paired.splitlines()):
        raise SystemExit("FAILED: the paired kernel keeps a 4-byte epilogue store")
    for p in range(40):
        if f"%kwp_xp{p}a = llvm.extractvalue %kwp_res#0[{2 * p}]" not in paired or \
                f"%kwp_xp{p}b = llvm.extractvalue %kwp_res#0[{2 * p + 1}]" not in paired or \
                f"%kwp_xp{p}v = vector.from_elements %kwp_xp{p}a, %kwp_xp{p}b : vector<2xf32>" not in paired or \
                f"%kwp_xp{p}ck = arith.cmpi ult, %kwp_xp{p}d, %kwp_c{n} : index" not in paired or \
                f"%kwp_xp{p}rk = arith.cmpi ult, %kwp_xp{p}r, %v3 : index" not in paired:
            raise SystemExit(f"FAILED: pair {p} does not publish registers {2 * p}, {2 * p + 1} under its guard")
    one, two = Arithmetic(text), Arithmetic(paired)
    tiles = -(-rows // 128) * -(-n // 160)
    for bid in sorted({0, min(grid, tiles) - 1}):
        for tid in range(128, 384):
            seeds = {"%kwp_tid": tid, "%kwp_bid": bid, "%kwp_tt": 0}
            for p in range(40):
                r, c = two.value(f"%kwp_xp{p}r", dict(seeds)), two.value(f"%kwp_xp{p}c", dict(seeds))
                for e in (0, 1):
                    if (one.value(f"%kwp_e{2 * p + e}r", dict(seeds)), one.value(f"%kwp_e{2 * p + e}c", dict(seeds))) != (r, c + e):
                        raise SystemExit(f"FAILED: pair {p} of thread {tid} is not the outputs of registers {2 * p}, {2 * p + 1}")
                word = two.value(f"%kwp_xp{p}i", dict(seeds))
                if word != r * n + c or two.value(f"%kwp_xp{p}d", dict(seeds)) != c + 1 or (n % 2 == 0 and word % 2):
                    raise SystemExit(f"FAILED: pair {p} of thread {tid} has word {word}")
    report["paired_epilogue"] = "40 aligned 8-byte stores of the 80 outputs, the rest of the kernel unchanged"


def main():
    if len(sys.argv) not in (2, 3):
        raise SystemExit(__doc__)
    work = Path(sys.argv[1])
    work.mkdir(parents=True, exist_ok=True)
    values = rocq(work)
    geometry = tuple(ints(values[0]))
    if geometry[0] != STAGES:
        raise SystemExit(f"FAILED: the plan has {geometry[0]} stages, the check covers {STAGES}")
    values = values[1:]
    words = {}
    for stage in range(STAGES):
        words[(stage, "A", 0)] = ints(values[3 * stage])
        words[(stage, "A", 1)] = ints(values[3 * stage + 1])
        words[(stage, "B")] = ints(values[3 * stage + 2])
    o = 3 * STAGES
    steps = [tuple(ints(x)) for x in re.findall(r"\[([^\[\]]*)\]", values[o])]
    slices = ints(values[o + 1])
    consts = ints(values[o + 2])
    report = {"samples": [], "stages": geometry[0], "tile_n": geometry[1]}
    for j, sample in enumerate(SAMPLES):
        boxk = ints(values[o + 3 + 4 * j])
        maps = [tuple(ints(x)) for x in re.findall(r"\[([^\[\]]*)\]", values[o + 4 + 4 * j])]
        text = string_value(values[o + 5 + 4 * j])
        paired = string_value(values[o + 6 + 4 * j])
        entry = {"sample": list(sample[:4])}
        check_sample(sample, text, words, steps, slices, consts, boxk, maps, geometry, entry)
        check_sample(sample, paired, words, steps, slices, consts, boxk, maps, geometry, {})
        check_pairs(sample, text, paired, entry)
        report["samples"].append(entry)
    report["status"] = "passed"
    if len(sys.argv) == 3:
        Path(sys.argv[2]).write_text(json.dumps(report, indent=2) + "\n")
    print("PASSED: pre-split staging arithmetic matches the Rocq plan for", len(SAMPLES), "samples")


if __name__ == "__main__":
    main()
