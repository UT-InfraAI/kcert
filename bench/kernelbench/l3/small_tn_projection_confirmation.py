"""Build and authenticate original captured linear projections through the public Hopper exporter.

    python -m bench.kernelbench.l3.small_tn_projection_confirmation build BUNDLE --executable SOURCE_CORE
    python -m bench.kernelbench.l3.small_tn_projection_confirmation verify BUNDLE

The two #3 slices have different reduction lengths. All eight supported #31,
#43, and #44 slices retain their individual source contracts and recipes.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path


CASES = {3: (0, 2), 31: (1, 10), 43: (0, 12), 44: (2, 14, 18, 27)}
TRACKS = ("strict", "small-tn")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dump(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def capture(model, index):
    construction = Path(f"outputs/l3-source-constructions/models/{model:02d}-sources.json.gz")
    archive = Path(f"outputs/l3-cpu-start/graphs/{model:02d}-graph.json.gz")
    with gzip.open(archive) as handle:
        graph = json.load(handle)
    with gzip.open(construction) as handle:
        sequence = json.load(handle)["sequence"]
    item = sequence[index]
    node = next(n for n in graph["nodes"] if n["index"] == item["node"])
    if node["op"] not in ("aten.addmm.default", "aten.mm.default") or node["kwargs"]:
        raise ValueError(f"unsupported capture {model}, {index}, {node}")
    values = graph["values"]
    inputs = [values[x["tensor"]] for x in node["args"]]
    y = values[node["outputs"]["tensor"]]
    bias = inputs[0] if len(inputs) == 3 else None
    a, w = inputs[-2:]
    m, k = a["shape"]
    n = w["shape"][1]
    roles = {"a": a, "w": w, "out": y}
    if bias:
        roles["bias"] = bias
    if (w["shape"] != [k, n] or y["shape"] != [m, n] or
            a["stride"] != [k, 1] or w["stride"] != [1, k] or y["stride"] != [n, 1] or
            (bias and (bias["shape"] != [n] or bias["stride"] != [1])) or
            any(v["storage_offset"] != 0 or v["dtype"] != "torch.float32" for v in roles.values())):
        raise ValueError(f"unsupported captured storage {model}, {index}")
    return {"model": model, "stage": index, "graph_node": node["index"], "op": node["op"],
            "shape": [m, n, k], "storages": {name: v["storage"] for name, v in roles.items()},
            "views": {name: {field: v[field] for field in ("shape", "stride", "storage_offset", "words")}
                      for name, v in roles.items()}, "upstream_sha256": graph["upstream_sha256"],
            "graph_archive_sha256": digest(archive), "construction_archive_sha256": digest(construction)}


def build_one(bundle, executable, model, index):
    from bench.export.l3 import export_l3_model
    from bench.export.materialize import apply_hints_or_auto_lower
    from kcert import Session
    from kcert.launch import CompiledPipeline

    case = capture(model, index)
    base = bundle / f"model{model}-stage{index}"
    base.mkdir(parents=True, exist_ok=True)
    case["tracks"] = {}
    for track in TRACKS:
        native = track == "small-tn"
        opts = {"hopper_small_tn": (64, 128)} if native else {}
        program = export_l3_model(model, stage_slice=(index, index + 1), target_profile="h100@v0",
                                  tf32=native, prefer_wgmma=True, **opts)
        producer = program.stage_hints[0]
        if bool(producer.notes.get("small_tn")) != native:
            raise ValueError(f"unexpected selection {model}, {index}, {track}")
        if case["shape"] != [producer.notes[x] for x in ("m", "n", "k")]:
            raise ValueError("captured dimensions disagree with public export")
        dest = base / track
        session = program.open_session(target="h100@v0", device="gh200-projection", executable=executable)
        candidate = apply_hints_or_auto_lower(session, program)
        recipe = candidate.recipe()
        replay = Session.replay(program.mlir, program.contract, recipe, device="gh200-projection", executable=executable)
        if candidate.candidate_identity != replay.candidate_identity:
            raise ValueError("source replay did not reproduce candidate identity")
        receipt = candidate.build(dest)
        with CompiledPipeline.from_build(dest) as pipe:
            manifest = json.loads(receipt.manifest_path.read_text())
            ids = [s.stage_id for s in pipe.plan.stages]
        symbols = [s["symbol"] for s in manifest["stages"]]
        expected = ["wide_tma_rne_small_tn"] + (["split_reduce"] if "bias" in case["storages"] else [])
        if native and symbols != expected:
            raise ValueError(f"incorrect small TN launch group {symbols}")
        public = {b["name"]: b for b in manifest["buffers"] if b["kind"] == "public"}
        params = {role: public[name]["param"] for role, name in case["storages"].items()}
        if set(public) != set(case["storages"].values()) or any(
                public[case["storages"][role]]["extent"] != v["words"] for role, v in case["views"].items()):
            raise ValueError("exported ABI differs from captured storage")
        if native:
            facts = {(cl["argument"], cl["kind"], cl.get("magnitude_below_power")) for cl in program.contract["values"]}
            if facts != {(params[role], kind, power) for role in ("a", "w") for kind, power in
                         (("no-subnormal", None), ("finite-magnitude", 54))}:
                raise ValueError("unexpected native input word contract")
        for st in manifest["stages"]:
            st["artifact"] = Path(st["artifact"]).name
        dump(dest / "manifest.json", manifest)
        dump(dest / "recipe.json", recipe)
        dump(dest / "source-contract.json", program.contract)
        (dest / "source.mlir").write_text(program.mlir.decode() if isinstance(program.mlir, bytes) else program.mlir)
        paths = ["manifest.json", "source.mlir", "source-contract.json", "recipe.json"]
        paths += [st["artifact"] for st in manifest["stages"]]
        paths += [f"cubins/{stage_id}.cubin" for stage_id in ids]
        case["tracks"][track] = {"params": params, "symbols": symbols, "stage_ids": ids,
                                 "candidate": manifest["candidate_identity"], "problem": manifest["problem_identity"],
                                 "sha256": {p: digest(dest / p) for p in paths}}
    dump(base / "case.json", case)
    return base


def build(args):
    from concurrent.futures import ThreadPoolExecutor
    chosen = [(m, i) for m, indices in CASES.items() for i in indices if args.model in (None, m)]
    with ThreadPoolExecutor(args.jobs) as executor:
        futures = [executor.submit(build_one, args.bundle, args.executable, m, i) for m, i in chosen]
        for future in futures:
            print(future.result(), flush=True)


def inspect(bundle, case, track):
    from kcert.launch import CompiledPipeline
    dest = bundle / f"model{case['model']}-stage{case['stage']}" / track
    signed = case["tracks"][track]
    for name, expected in signed["sha256"].items():
        if digest(dest / name) != expected:
            raise ValueError(f"artifact checksum mismatch for {dest / name}")
    pipe = CompiledPipeline.from_build(dest, compile_cubins=False)
    pipe.cubins = {s.stage_id: dest / "cubins" / f"{s.stage_id}.cubin" for s in pipe.plan.stages}
    return pipe


def verify(bundle, model):
    for number, indices in CASES.items():
        if model not in (None, number):
            continue
        for index in indices:
            case = json.loads((bundle / f"model{number}-stage{index}" / "case.json").read_text())
            archived = capture(number, index)
            if any(case[field] != value for field, value in archived.items()):
                raise ValueError(f"source capture mismatch for model {number}, stage {index}")
            for track in TRACKS:
                with inspect(bundle, case, track) as pipeline:
                    symbols = [stage.symbol for stage in pipeline.plan.stages]
                if symbols != case["tracks"][track]["symbols"]:
                    raise ValueError(f"launch group mismatch for {number}, {index}, {track}")
            print(f"Verified model {number} stage {index}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    make = commands.add_parser("build")
    make.add_argument("bundle", type=Path)
    make.add_argument("--executable", type=Path, required=True)
    make.add_argument("--model", type=int, choices=CASES)
    make.add_argument("--jobs", type=int, default=2)
    check = commands.add_parser("verify")
    check.add_argument("bundle", type=Path)
    check.add_argument("--model", type=int, choices=CASES)
    opts = parser.parse_args()
    if opts.action == "build":
        build(opts)
    else:
        verify(opts.bundle, opts.model)
