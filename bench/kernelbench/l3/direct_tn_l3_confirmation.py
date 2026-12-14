"""Build and time the ordinary Hopper L3 exports of models 1 and 3 and stages 2–3 of model 33.

Build with python -m bench.kernelbench.l3.direct_tn_l3_confirmation build BUNDLE.
On the GH200 copy the bundle and both direct_tn confirmation scripts into one
directory and run python direct_tn_l3_confirmation.py run BUNDLE.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

if __package__:
    from .direct_tn_confirmation import ARCHIVED_DEFAULT, SEEDS, graph_time
else:
    from direct_tn_confirmation import ARCHIVED_DEFAULT, SEEDS, graph_time


CASES = {33: (2, 4), 1: None, 3: None}
TRACKS = {"strict": ARCHIVED_DEFAULT, "tf32": (True, True)}


def build_case(bundle, model, track):
    return build_fragment(bundle / f"l3-{model}-{track}", model, track, CASES[model])


def build_fragment(dest, model, track, bounds, *, hopper_direct_tn=None):
    from bench.export.l3 import export_l3_model
    from bench.export.materialize import apply_hints_or_auto_lower
    from kcert import Session
    from kcert.launch import CompiledPipeline

    tf32 = track == "tf32"
    program = export_l3_model(model, target_profile="h100@v0", prefer_wgmma=tf32,
                              tf32=tf32, stage_slice=bounds, hopper_direct_tn=hopper_direct_tn)
    original = program.open_session(target="h100@v0", device="gh200-direct-tn")
    lowered = apply_hints_or_auto_lower(original, program)
    replayed = Session.replay(program.mlir, program.contract, lowered.recipe(), device="gh200-direct-tn")
    assert replayed.candidate_identity == lowered.candidate_identity
    receipt = lowered.build(dest)
    CompiledPipeline.from_build(dest)
    manifest = json.loads(receipt.manifest_path.read_text())
    for stage in manifest["stages"]:
        stage["artifact"] = Path(stage["artifact"]).name
    receipt.manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    (dest / "public_buffers.json").write_text(json.dumps(program.public_buffers, indent=2) + "\n")
    (dest / "value_clauses.json").write_text(json.dumps(program.contract.get("values", []), indent=2) + "\n")
    print(f"Built {dest} with {len(manifest['stages'])} launches", flush=True)


def timing(torch, bundle, model, seed):
    from kcert.launch import CompiledPipeline

    # The ordinary L3 source records label the full MLP parameters as network.{2*j}.{weight,bias}.
    m = {1: 128, 3: 1024, 33: 256}[model]
    layers = {1: [16384, 16384, 16384, 8192], 3: [8192, *([1024] * 16), 8192],
              33: [32768, 16384]}[model]
    torch.manual_seed(seed)
    x = torch.randn(m, layers[0], device="cuda")
    params = {}
    pairs = []
    for i, (k, n) in enumerate(zip(layers, layers[1:])):
        prefix = "parameter:i2h." if model == 33 else f"parameter:network.{2*i}."
        w = torch.randn(n, k, device="cuda").mul_(k**-0.5)
        b = torch.randn(n, device="cuda").mul_(0.1)
        params[prefix+"weight"], params[prefix+"bias"] = w, b
        pairs.append((w,b))

    def eager():
        y = x
        for j, (w, b) in enumerate(pairs):
            y = torch.nn.functional.linear(y, w, b)
            if model == 33:
                y = y.tanh()
            elif j+1 < len(pairs):
                y = y.relu()
        return y

    torch.backends.cuda.matmul.allow_tf32 = torch.backends.cudnn.allow_tf32 = False
    oracle = eager()
    guarded = torch.full((m*layers[-1]+128,), -7777., device="cuda")
    c = guarded[64:-64].view(m, layers[-1])
    for track, (matmul, cudnn) in TRACKS.items():
        torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = matmul, cudnn
        torch._dynamo.reset()
        compiled = torch.compile(eager, options={"triton.cudagraphs": False})
        refs = {"strict": oracle, "eager": eager(), "compile": compiled()}
        dest = bundle / f"l3-{model}-{track}"
        buffers = {}
        for spec in json.loads((dest / "public_buffers.json").read_text()):
            label = spec.get("label", "")
            tensor = c if spec["role"] == "output" else x if label in ("input:0", "") else params[label]
            assert spec["extent"] == tensor.numel()
            buffers[spec["argument"]] = tensor
        with CompiledPipeline.from_build(dest, compile_cubins=False) as pipe:
            pipe.cubins = {s.stage_id: dest / "cubins" / f"{s.stage_id}.cubin" for s in pipe.plan.stages}
            launch = pipe.prepare(buffers, {})

            def candidate():
                launch.launch(stream=torch.cuda.current_stream().cuda_stream)

            c.fill_(-7777.)
            candidate()
            torch.cuda.synchronize()
            guards = bool((guarded[:64] == -7777.).all() and (guarded[-64:] == -7777.).all())
            metrics = {}
            for name, ref in refs.items():
                diff = c - ref
                metrics[name+"_relative_l2"] = (torch.linalg.vector_norm(diff) / torch.linalg.vector_norm(ref)).item()
                metrics[name+"_max_abs"] = diff.abs().max().item()
            limit = 1e-2 if track == "tf32" else 5e-5
            passed = guards and all(metrics[name+"_relative_l2"] <= limit for name in refs)
            yield dict(model=model, stage_slice=CASES[model], seed=seed, track=track, guards=guards, passed=passed,
                       candidate_graph_ms=graph_time(torch, candidate), torch_eager_graph_ms=graph_time(torch, eager),
                       torch_compile_graph_ms=graph_time(torch, compiled), matmul_allow_tf32=matmul,
                       cudnn_allow_tf32=cudnn, launches=len(pipe.plan.stages), device=torch.cuda.get_device_name(),
                       torch=torch.__version__, cuda=torch.version.cuda, **metrics)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "run"))
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--models", type=int, nargs="+", choices=CASES, default=list(CASES))
    parser.add_argument("--tracks", nargs="+", choices=TRACKS, default=list(TRACKS), help="build tracks")
    args = parser.parse_args()
    if args.action == "build":
        for model in args.models:
            for track in args.tracks:
                build_case(args.bundle, model, track)
        return 0
    import torch
    records = []
    with torch.inference_mode():
        for model in args.models:
            for seed in SEEDS:
                for row in timing(torch, args.bundle, model, seed):
                    records.append(row)
                    print(json.dumps(row), flush=True)
                    (args.bundle / "l3-results.json").write_text(json.dumps(records, indent=2) + "\n")
    return int(not all(r["passed"] for r in records))


if __name__ == "__main__":
    sys.exit(main())
