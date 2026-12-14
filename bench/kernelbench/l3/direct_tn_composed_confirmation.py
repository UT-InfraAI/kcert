"""Measure complete #1, #2, #3 and #33 by composing checked public L3 fragments.

Each fragment has its own source contract. Before capturing a fixed-input
replay we execute them in order and check every input-value clause against
the actual allocation at that boundary, including producer outputs.
"""
from __future__ import annotations

import argparse
from contextlib import ExitStack
import json
from pathlib import Path

if __package__:
    from .direct_tn_l3_confirmation import SEEDS, TRACKS, build_fragment, graph_time
else:
    from direct_tn_l3_confirmation import SEEDS, TRACKS, build_fragment, graph_time

SIZES = {
    1: (128, [16384, 16384, 16384, 8192]),
    2: (128, [16384, 32768, 32768, 16384]),
    3: (1024, [8192, *([1024] * 16), 8192]),
    33: (256, [32768, 16384, 8192]),
}
BOUNDS = {
    1: [(0, 2), (2, 4), (4, 5)],
    2: [(0, 2), (2, 4), (4, 5)],
    3: [(i, min(i + 2, 33)) for i in range(0, 33, 2)],
    33: [(0, 2), (2, 4), (4, 5)],
}
# Construction-record storage names for the caller-observable outputs, in Torch return order.
OUTPUTS = {1: ("s11",), 2: ("s11",), 3: ("s67",), 33: ("s10", "s9")}


def groups(model, track):
    return [None] if track == "strict" else BOUNDS[model]


def folder(bundle, model, track, index):
    return bundle / f"model{model}-{track}-group{index}"


def check_values(torch, buffers, clauses):
    tiny = torch.finfo(torch.float32).tiny
    for clause in clauses:
        words = buffers[clause["argument"]].view(-1)
        for batch in words.split(8 * 1024 * 1024):
            magnitude = batch.abs()
            if clause["kind"] == "finite-magnitude":
                check = magnitude < 2.0 ** clause["magnitude_below_power"]
            elif clause["kind"] == "no-subnormal":
                check = (magnitude == 0) | (magnitude >= tiny)
            else:
                raise ValueError(f"Unsupported value clause {clause!r}")
            if not check.all().item():
                raise ValueError(f"Input fails {clause!r}")


def make_problem(torch, model, seed):
    m, dims = SIZES[model]
    torch.manual_seed(seed)
    x = torch.randn(m, dims[0] // 2 if model == 33 else dims[0], device="cuda")
    labeled = {"input:0": x}
    if model == 33:
        h0 = torch.randn_like(x)
        torch_state = torch.empty_like(x)
        labeled.update({"input:1": h0, "state:.hidden": torch.empty_like(x)})
    pairs = []
    for i, (k, n) in enumerate(zip(dims, dims[1:])):
        pname = ("i2h" if i == 0 else "h2o") if model == 33 else f"network.{2 * i}"
        w = torch.randn(n, k, device="cuda").mul_(k ** -0.5)
        b = torch.randn(n, device="cuda").mul_(0.1)
        labeled[f"parameter:{pname}.weight"] = w
        labeled[f"parameter:{pname}.bias"] = b
        pairs.append((w, b))

    def eager():
        if model == 33:
            torch_state.copy_(h0)
            hidden = torch.nn.functional.linear(torch.cat((x, torch_state), dim=1), *pairs[0]).tanh()
            return torch.nn.functional.linear(hidden, *pairs[1]), hidden
        activation = x
        for i, (weight, bias) in enumerate(pairs):
            activation = torch.nn.functional.linear(activation, weight, bias)
            if i + 1 < len(pairs):
                activation = activation.relu()
        return (activation,)

    return labeled, eager


def prepare_fragment(torch, stack, dest, storages, labeled, guards):
    from kcert.launch import CompiledPipeline

    buffers = {}
    for spec in json.loads((dest / "public_buffers.json").read_text()):
        name = spec["name"]
        if name not in storages:
            if spec.get("label") in labeled:
                tensor = labeled[spec["label"]]
            else:
                if spec["role"] == "input":
                    raise ValueError(f"Missing producer for {name}")
                backing = torch.full((spec["extent"] + 128,), -7777., device="cuda")
                guards.append(backing)
                tensor = backing[64:-64]
            if tensor.numel() != spec["extent"]:
                raise ValueError(f"Wrong extent for {name}")
            storages[name] = tensor
        buffers[spec["argument"]] = storages[name]

    pipe = stack.enter_context(CompiledPipeline.from_build(dest, compile_cubins=False))
    pipe.cubins = {s.stage_id: dest / "cubins" / (s.stage_id + ".cubin") for s in pipe.plan.stages}
    launch = pipe.prepare(buffers, {})
    clauses = json.loads((dest / "value_clauses.json").read_text())
    check_values(torch, buffers, clauses)
    launch.launch(stream=torch.cuda.current_stream().cuda_stream)
    return launch, len(clauses), len(pipe.plan.stages)


def timing(torch, bundle, model, seed):
    labeled, eager = make_problem(torch, model, seed)
    torch.backends.cuda.matmul.allow_tf32 = torch.backends.cudnn.allow_tf32 = False
    oracle = eager()
    for track, (matmul, cudnn) in TRACKS.items():
        torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = matmul, cudnn
        torch._dynamo.reset()
        compiled = torch.compile(eager, options={"triton.cudagraphs": False})
        refs = {"strict": oracle, "eager": eager(), "compile": compiled()}
        storages, guards, launches = {}, [], []
        checked_clauses = 0
        kernel_count = 0
        with ExitStack() as stack:
            for index, _ in enumerate(groups(model, track)):
                dest = folder(bundle, model, track, index)
                launch, checked, kernels = prepare_fragment(torch, stack, dest, storages, labeled, guards)
                launches.append(launch)
                checked_clauses += checked
                kernel_count += kernels

            def candidate():
                stream = torch.cuda.current_stream().cuda_stream
                for launch in launches:
                    launch.launch(stream=stream)

            metrics = {}
            for name, tensors in refs.items():
                for j, (storage, ref) in enumerate(zip(OUTPUTS[model], tensors, strict=True)):
                    diff = storages[storage].view_as(ref) - ref
                    prefix = name + ("_hidden" if j else "")
                    metrics[prefix + "_relative_l2"] = (torch.linalg.vector_norm(diff) / torch.linalg.vector_norm(ref)).item()
                    metrics[prefix + "_max_abs"] = diff.abs().max().item()
            intact = all(bool((g[:64] == -7777.).all() and (g[-64:] == -7777.).all()) for g in guards)
            limit = 1e-2 if track == "tf32" else 5e-5
            passed = intact and all(v <= limit for key, v in metrics.items() if key.endswith("_relative_l2"))
            yield dict(
                model=model, track=track, seed=seed, fragments=len(launches), launches=kernel_count,
                input_value_checks=checked_clauses, guards=intact, passed=passed,
                candidate_graph_ms=graph_time(torch, candidate), torch_eager_graph_ms=graph_time(torch, eager),
                torch_compile_graph_ms=graph_time(torch, compiled), matmul_allow_tf32=matmul, cudnn_allow_tf32=cudnn,
                device=torch.cuda.get_device_name(), torch=torch.__version__, cuda=torch.version.cuda, **metrics,
            )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("build", "run"))
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--models", nargs="+", type=int, choices=SIZES, default=list(SIZES))
    args = parser.parse_args()
    if args.action == "build":
        for model in args.models:
            for track in TRACKS:
                for index, bounds in enumerate(groups(model, track)):
                    build_fragment(folder(args.bundle, model, track, index), model, track, bounds,
                                   hopper_direct_tn=True if model == 2 and track == "tf32" else None)
        return 0

    import torch
    rows = []
    with torch.inference_mode():
        for model in args.models:
            for seed in SEEDS:
                for row in timing(torch, args.bundle, model, seed):
                    rows.append(row)
                    print(json.dumps(row), flush=True)
                    (args.bundle / "composed-results.json").write_text(json.dumps(rows, indent=2) + "\n")
    return int(not all(row["passed"] for row in rows))


if __name__ == "__main__":
    raise SystemExit(main())
