#!/usr/bin/env python3
"""CPU cross-check of the TF32 wgmma layouts against NVIDIA CuTe (#578).

The oracle (cute_gmma_oracle.cpp, built by build_oracle.sh from an untrusted CUTLASS checkout) prints
CuTe's own values: Swizzle<B,4,3>::apply, CLayout_64xN and ALayout_64x8, and for every K-major TF32
atom (no swizzle, 32B, 64B, 128B), row count R in {8, ..., 256}, two atom orders and several base
addresses, the GmmaDescriptor of make_gmma_desc<Major::K> and the swizzled address of every element.

This script evaluates the Rocq definitions of spec/machine/WgmmaTf32Contraction.v on the same inputs
with vm_compute (no transcription) and compares:
- wg_xor_swizzle B x with Swizzle<B,4,3>::apply(x) for x < 8192;
- (wg_d_row t i, wg_d_col t i) with CLayout_64xN(t, i) = m + 64*n, for every N;
- (wg_a_row t i, wg_a_col t i) with ALayout_64x8(t, i) = m + 64*k;
- wg_k_address (wg_descriptor_decode word) r k with CuTe's address, for every element of every case,
  wg_descriptor_encode (wg_descriptor_decode word) with word, and wg_descriptor_validb with true.

Usage: check_wgmma_cute_layouts.py <oracle.jsonl> <work directory> [report.json]
The work directory receives the generated Rocq file and its output; run under the toolchain activation.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load(path):
    records = [json.loads(line) for line in Path(path).read_text().splitlines() if line.strip()]
    return ([r for r in records if r["kind"] == "swizzle"], [r for r in records if r["kind"] == "fragment"],
            [r for r in records if r["kind"] == "smem"])


def rocq_source(swizzles, fragments, cases):
    lines = ["From Stdlib Require Import ZArith Lists.List.",
             "From Kcert.Spec.machine Require Import WgmmaTf32Contraction.",
             "Import ListNotations.", "Open Scope Z_scope.",
             "Set Printing Width 1000000.",
             "Definition pairs (rows:nat) := flat_map (fun r=>map (fun k=>(r,k)) (seq 0 8)) (seq 0 rows).",
             "Definition case (word:Z) (rows:nat) := let d:=wg_descriptor_decode word in",
             "  (wg_descriptor_validb d rows,wg_descriptor_encode d=?word,",
             "   map (fun p=>wg_k_address d (fst p) (snd p)) (pairs rows)).",
             "Definition dmap (n:nat) := flat_map (fun t=>map (fun i=>Z.of_nat (wg_d_row t i+64*wg_d_col t i))",
             "  (seq 0 (wg_d_registers n))) (seq 0 128).",
             "Definition amap := flat_map (fun t=>map (fun i=>Z.of_nat (wg_a_row t i+64*wg_a_col t i)) (seq 0 4)) (seq 0 128).",
             "Definition swz (bits:Z) := map (fun x=>wg_xor_swizzle bits (Z.of_nat x)) (seq 0 8192)."]
    labels = []
    for record in swizzles:
        labels.append(("swizzle", record))
        lines.append(f"Eval vm_compute in swz {record['bits']}.")
    for record in fragments:
        labels.append(("fragment", record))
        lines.append(f"Eval vm_compute in dmap {record['n']}%nat." if record["operand"] == "D" else "Eval vm_compute in amap.")
    seen = {}
    for record in cases:
        key = (record["descriptor"], record["rows"])
        if key not in seen:
            seen[key] = len(seen)
            lines.append(f"Eval vm_compute in case {record['descriptor']} {record['rows']}%nat.")
    return "\n".join(lines) + "\n", labels, seen


def parse_outputs(text):
    """The value of each Eval, in order: the text between '= ' and the type line ': ...'."""
    values, current = [], None
    for line in text.splitlines():
        if line.startswith("     = "):
            current = [line[len("     = "):]]
        elif current is not None and line.startswith("     : "):
            values.append(" ".join(current))
            current = None
        elif current is not None:
            current.append(line.strip())
    return values


def numbers(text):
    return [int(x) for x in re.findall(r"-?\d+", text)]


def main():
    oracle, work = Path(sys.argv[1]), Path(sys.argv[2])
    report_path = Path(sys.argv[3]) if len(sys.argv) > 3 else None
    work.mkdir(parents=True, exist_ok=True)
    swizzles, fragments, cases = load(oracle)
    source, labels, keys = rocq_source(swizzles, fragments, cases)
    vfile = work / "WgmmaCuteCheck.v"
    vfile.write_text(source)
    flags = []
    for line in (ROOT / "_CoqProject").read_text().splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] == "-Q":
            flags += ["-Q", str(ROOT / parts[1]), parts[2]]
    run = subprocess.run(["rocq", "compile"] + flags + [str(vfile)], capture_output=True, text=True, cwd=work)
    (work / "rocq_output.txt").write_text(run.stdout + run.stderr)
    if run.returncode != 0:
        print("FAILED: Rocq evaluation: " + run.stderr[-2000:])
        return 1
    values = parse_outputs(run.stdout)
    expected = len(labels) + len(keys)
    if len(values) != expected:
        print(f"FAILED: expected {expected} evaluations, parsed {len(values)}")
        return 1
    failures = []
    for (kind, record), value in zip(labels, values):
        got = numbers(value)
        if got != record["values"]:
            mismatch = next(i for i, (a, b) in enumerate(zip(got + [None] * len(record["values"]), record["values"])) if a != b)
            failures.append({"kind": kind, "case": {k: v for k, v in record.items() if k != "values"},
                             "first_mismatch": mismatch})
    case_values = values[len(labels):]
    by_key = {}
    for key, index in keys.items():
        value = case_values[index]
        match = re.fullmatch(r"\((true|false), (true|false), \[(.*)\]\)", value.strip())
        if not match:
            print("FAILED: unparsed case output: " + value[:200])
            return 1
        by_key[key] = (match.group(1) == "true", match.group(2) == "true", numbers(match.group(3)))
    elements = 0
    for record in cases:
        valid, encoded, addresses = by_key[(record["descriptor"], record["rows"])]
        elements += len(record["addresses"])
        problems = []
        if not valid:
            problems.append("wg_descriptor_validb is false")
        if not encoded:
            problems.append("encode (decode word) differs from word")
        if addresses != record["addresses"]:
            problems.append("address mismatch at element " + str(next(
                i for i, (a, b) in enumerate(zip(addresses, record["addresses"])) if a != b)))
        if problems:
            failures.append({"kind": "smem", "case": {k: v for k, v in record.items() if k != "addresses"},
                             "problems": problems})
    modes = sorted({r["mode"] for r in cases})
    rows = sorted({r["rows"] for r in cases})
    summary = {"schema": "kcert.wgmma-cute-crosscheck/v1", "passed": not failures,
               "swizzle_functions": len(swizzles), "fragment_layouts": len(fragments),
               "smem_cases": len(cases), "distinct_descriptors": len(keys), "elements": elements,
               "modes": modes, "rows": rows, "failures": failures[:50], "failure_count": len(failures)}
    if report_path:
        report_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps({k: v for k, v in summary.items() if k != "failures"}))
    for failure in failures[:20]:
        print("MISMATCH " + json.dumps(failure))
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
