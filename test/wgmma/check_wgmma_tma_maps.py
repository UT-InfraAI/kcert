#!/usr/bin/env python3
"""CPU check of the TMA tensor maps against the printer and the Rocq staging plan (#585).

For each compile-only case directory (study/compiler_requests/h100-wgmma-tma/results/<case>, holding
build.json.gz, candidate.mlir.gz and caller.json.gz), this checks:

- the Rocq staging constants, evaluated with vm_compute from analyses/wgmma/WgmmaTmaStaging.v (no
  transcription): the A and B staging words (wgt_stage_a, wgt_stage_b), the half's K positions and the
  K-inner box width (#597), the tile N, the transaction bytes of both layouts (wgt_tx_bytes) and the
  box word of every A and B element for every start shift sh < 4 (wgt_a_stage_index,
  wgt_b_stage_index of both layouts);
- that the receipt's binding carries the description's tensor maps and an argument ABI ending in one
  "tensormap" per map, and that the PTX check accepted it (the build succeeded);
- that each described map's box and shared offset are the Rocq box (A [20 x 64] at 4*wgt_stage_a; B
  [128 x 16] row-major or [20 x 128] transposed at 4*wgt_stage_b), that its box is row-major in the
  printed staging (Rocq box words are y*box_inner + x, the K-inner ones shifted by sh), and that the
  boxes total wgt_tx_bytes of the layout;
- that the emission prints the same: the staging offsets (%kwg_lsa, %kwg_lsb), the expect_tx byte count
  (%kwg_mtx), the coordinate order of each cp.async.bulk.tensor (inner coordinate first: the aligned K
  start for A and transposed B, the column for row-major B), the 9984-word buffer and two tensor-map
  parameters;
- runtime/launch/tensor_map.py's encoding parameters for the case's caller: extents (kact, rows) for A,
  (N, kact) or (kact, N) for B, the outer stride 4*pitch (a 16-byte multiple), the box, FP32, no swizzle,
  no interleave, out-of-bounds fill none (zeros);
- negative controls: the helper refuses a swapped box, a tensor map naming another argument, an
  allocation one byte too small, a zero extent and a stride that is not a 16-byte multiple; and it
  accepts a K extent that is not a multiple of 4 words (#597: the box starts are aligned instead).

The driver's cuTensorMapEncodeTiled cannot run here: an A100 refuses it (CUDA_ERROR_NOT_SUPPORTED).

Usage: check_wgmma_tma_maps.py <work directory> <report.json> <case directory>...
Run under the toolchain activation after building analyses/wgmma/WgmmaTmaStaging.vo.
"""
import copy
import gzip
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from runtime.launch.tensor_map import TensorMapRejected, tensor_map_parameters  # noqa: E402


def rocq_values(work):
    source = "\n".join([
        "From Stdlib Require Import ZArith Lists.List.",
        "From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan WgmmaTmaStaging.",
        "Import ListNotations.", "Set Printing Width 1000000.",
        "Eval vm_compute in (wgt_stage_a,wgt_stage_b,wgt_box_k,wgt_box_w,wgg_tile_n,wgt_tx_bytes true,wgt_tx_bytes false,"
        "wgt_buffer_words).",
        "Eval vm_compute in flat_map (fun sh=>flat_map (fun m=>map (fun kl=>wgt_a_stage_index sh m kl) (seq 0 16)) (seq 0 64)) (seq 0 4).",
        "Eval vm_compute in flat_map (fun sh=>flat_map (fun n=>map (fun kl=>wgt_b_stage_index true sh n kl) (seq 0 16)) (seq 0 128)) (seq 0 4).",
        "Eval vm_compute in flat_map (fun n=>map (fun kl=>wgt_b_stage_index false 0 n kl) (seq 0 16)) (seq 0 128).",
    ]) + "\n"
    vfile = work / "WgmmaTmaCheck.v"
    vfile.write_text(source)
    flags = []
    for line in (ROOT / "_CoqProject").read_text().splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] == "-Q":
            flags += ["-Q", str(ROOT / parts[1]), parts[2]]
    run = subprocess.run(["rocq", "compile"] + flags + [str(vfile)], capture_output=True, text=True, cwd=work)
    (work / "rocq_tma_output.txt").write_text(run.stdout + run.stderr)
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
    numbers = [[int(x) for x in re.findall(r"-?\d+", value)] for value in values]
    if len(numbers) != 4 or len(numbers[0]) != 8:
        raise SystemExit("FAILED: unparsed Rocq output")
    stage_a, stage_b, box_k, box_w, tile_n, tx_tn, tx_nn, words = numbers[0]
    return {"stage_a": stage_a, "stage_b": stage_b, "box_k": box_k, "box_w": box_w, "tile_n": tile_n,
            "tx_bytes_tn": tx_tn, "tx_bytes_nn": tx_nn, "buffer_words": words,
            "a_words": numbers[1], "b_words_tn": numbers[2], "b_words_nn": numbers[3]}


def read(path):
    data = Path(path).read_bytes()
    return gzip.decompress(data) if str(path).endswith(".gz") else data


def layout_check(rocq):
    """The Rocq box words are the row-major box layout of the described boxes, for every start shift."""
    w = rocq["box_w"]
    a = [rocq["stage_a"] + m * w + kl + sh for sh in range(4) for m in range(64) for kl in range(16)]
    tn = [rocq["stage_b"] + n * w + kl + sh for sh in range(4) for n in range(128) for kl in range(16)]
    nn = [rocq["stage_b"] + kl * 128 + n for n in range(128) for kl in range(16)]

    def parts(words, count):
        return [words[i * count:(i + 1) * count] for i in range(4)]

    def inside(part, low, high):
        return len(set(part)) == len(part) and low <= min(part) and max(part) < high
    return {"a_row_major": rocq["a_words"] == a, "b_transposed_row_major": rocq["b_words_tn"] == tn,
            "b_row_major_row_major": rocq["b_words_nn"] == nn, "box_width": w == 20,
            "a_box_words": all(inside(part, rocq["stage_a"], rocq["stage_b"]) for part in parts(a, 64 * 16)),
            "b_box_words": all(inside(part, rocq["stage_b"], rocq["buffer_words"]) for part in parts(tn, 128 * 16) + [nn])}


def expected_parameters(shape, transposed):
    rows, n, k = shape["rows"], shape["n"], shape["k"]
    a = {"global_dim": [k, rows], "global_strides": [4 * k], "box_dim": [20, 64]}
    b = ({"global_dim": [k, n], "global_strides": [4 * k], "box_dim": [20, 128]} if transposed else
         {"global_dim": [n, k], "global_strides": [4 * n], "box_dim": [128, 16]})
    return [a, b]


def case_check(case, rocq):
    receipt = json.loads(read(case / "build.json.gz"))
    emission = read(case / "candidate.mlir.gz").decode()
    caller = json.loads(read(case / "caller.json.gz"))
    shape = json.loads((case / "shape.json").read_text())
    binding = receipt["binding"]
    description = receipt["compiler_provenance"]["description"]
    problems = []
    maps = binding.get("tensor_maps", {}).get("maps", [])
    if binding.get("tensor_maps") != description.get("tensor_maps"):
        problems.append("the binding's tensor maps differ from the description")
    if binding["argument_abi"][-2:] != ["tensormap", "tensormap"] or len(maps) != 2:
        problems.append("the ABI does not end in two tensormap arguments")
    transposed = shape["b_transposed"]
    expected_box = {"A": ([rocq["box_w"], 64], 4 * rocq["stage_a"]),
                    "B": (([rocq["box_w"], rocq["tile_n"]] if transposed else [rocq["tile_n"], rocq["box_k"]]),
                          4 * rocq["stage_b"])}
    total = 0
    for entry in maps:
        box, offset = expected_box[entry["operand"]]
        if entry["box"] != box or entry["shared_offset_bytes"] != offset:
            problems.append(f"{entry['operand']}: box {entry['box']} at {entry['shared_offset_bytes']}, Rocq {box} at {offset}")
        total += 4 * box[0] * box[1]
    tx_bytes = rocq["tx_bytes_tn"] if transposed else rocq["tx_bytes_nn"]
    if total != tx_bytes:
        problems.append(f"the boxes total {total} bytes, wgt_tx_bytes {tx_bytes}")
    printed = {
        "lsa": re.search(r"%kwg_lsa = arith\.constant (\d+) : i64", emission),
        "lsb": re.search(r"%kwg_lsb = arith\.constant (\d+) : i64", emission),
        "mtx": re.search(r"%kwg_mtx = arith\.constant (\d+) : i32", emission)}
    if any(match is None for match in printed.values()):
        problems.append("the emission lacks a staging constant")
    else:
        if int(printed["lsa"].group(1)) != 4 * rocq["stage_a"] or int(printed["lsb"].group(1)) != 4 * rocq["stage_b"]:
            problems.append("printed staging offsets differ from Rocq")
        if int(printed["mtx"].group(1)) != tx_bytes:
            problems.append("printed expect_tx bytes differ from wgt_tx_bytes")
    copies = re.findall(r"nvvm\.cp\.async\.bulk\.tensor\.shared\.cluster\.global (%kwg_s[ab]p), (%kwg_tm[ab]p), %kwg_mbp, "
                        r"box\[(%kwg_\w+), (%kwg_\w+)\]", emission)
    if len(copies) != 8:
        problems.append(f"{len(copies)} bulk tensor copies printed, 8 expected (4 half stages x 2 operands)")
    for destination, tensor_map, inner, outer in copies:
        operand = "A" if tensor_map == "%kwg_tmap" else "B"
        if destination != {"A": "%kwg_sap", "B": "%kwg_sbp"}[operand]:
            problems.append(f"{operand} copied to {destination}")
        k_inner = operand == "A" or transposed
        if (k_inner and (re.fullmatch(r"%kwg_s\dtai", inner) is None or outer not in ("%kwg_row0i", "%kwg_col0i"))) or \
                (not k_inner and (inner != "%kwg_col0i" or re.fullmatch(r"%kwg_s\dtxi", outer) is None)):
            problems.append(f"{operand} coordinates {inner}, {outer} differ from the map's dimension order")
    for needle in ("memref<9984xi32, 3>", "%kwg_tma: memref<32xi32>, %kwg_tmb: memref<32xi32>"):
        if needle not in emission:
            problems.append(f"missing {needle!r}")
    parameters = tensor_map_parameters(description, caller)
    for got, want in zip(parameters, expected_parameters(shape, transposed)):
        for key, value in want.items():
            if got[key] != value:
                problems.append(f"{got['operand']} {key} {got[key]}, expected {value}")
        if (got["data_type"], got["swizzle"], got["interleave"], got["oob_fill"]) != (7, 0, 0, 0) or got["global_strides"][0] % 16:
            problems.append(f"{got['operand']} encoding flags differ")
    controls = negative_controls(description, caller)
    if not all(controls.values()):
        problems.append(f"negative controls: {controls}")
    return {"parameters": parameters, "maps": maps, "negative_controls": controls, "problems": problems,
            "passed": not problems}


def negative_controls(description, caller):
    def refused(d, c):
        try:
            tensor_map_parameters(d, c)
        except TensorMapRejected:
            return True
        return False
    result = {}
    d = copy.deepcopy(description)
    d["tensor_maps"]["maps"][0]["box"] = list(reversed(d["tensor_maps"]["maps"][0]["box"]))
    result["swapped_box"] = refused(d, caller)
    d = copy.deepcopy(description)
    d["tensor_maps"]["maps"][0]["argument"] -= 1
    result["other_argument"] = refused(d, caller)
    d = copy.deepcopy(description)
    a = d["tensor_maps"]["maps"][0]
    params = tensor_map_parameters(description, caller)[0]
    need = (params["global_dim"][1] - 1) * params["global_strides"][0] + 4 * params["global_dim"][0]
    c = copy.deepcopy(caller)
    view = c["arguments"][a["view"]]["allocation"]
    for entry in c["allocations"]:
        if entry["identity"] == view:
            entry["size"] = need - 1
    result["allocation_too_small"] = refused(description, c)
    c = copy.deepcopy(caller)
    c["arguments"][a["extents"][0]["argument"]]["integer"] = 0
    result["zero_extent"] = refused(description, c)
    # #597: a K extent that is not a multiple of 4 words is accepted (the box starts are aligned instead).
    c = copy.deepcopy(caller)
    c["arguments"][a["extents"][0]["argument"]]["integer"] -= 1
    result["any_inner_extent_accepted"] = not refused(description, c)
    d = copy.deepcopy(description)
    d["tensor_maps"]["maps"][0]["outer_stride_bytes"] += 4
    result["unaligned_stride"] = refused(d, caller)
    return result


def main():
    work, report_path = Path(sys.argv[1]), Path(sys.argv[2])
    cases = [Path(p) for p in sys.argv[3:]]
    work.mkdir(parents=True, exist_ok=True)
    rocq = rocq_values(work)
    layout = layout_check(rocq)
    failures = [] if all(layout.values()) else [{"layout": layout}]
    results = {}
    for case in cases:
        results[case.name] = result = case_check(case, rocq)
        if not result["passed"]:
            failures.append({"case": case.name, "problems": result["problems"]})
        print(case.name, "PASSED" if result["passed"] else "FAILED " + "; ".join(result["problems"][:3]),
              [(p["operand"], p["global_dim"], p["global_strides"], p["box_dim"]) for p in result["parameters"]])
    report = {"schema": "kcert.wgmma-tma-map-check/v1", "passed": not failures,
              "rocq": {key: value for key, value in rocq.items() if not key.endswith("words")},
              "layout": layout, "cases": results, "failures": failures,
              "driver_encoding": "not run: cuTensorMapEncodeTiled returns CUDA_ERROR_NOT_SUPPORTED on an A100"}
    report_path.write_text(json.dumps(report, indent=1) + "\n")
    print("layout", json.dumps(layout))
    print("PASSED" if not failures else "FAILED " + json.dumps(failures)[:3000])
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
