"""Build and measure full Hopper L3 schedules against the pinned model, including its mutable state."""
import argparse
import ctypes
import hashlib
import importlib.util
import json
import os
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
from statistics import median

from kcert.launch import CompiledPipeline

GUARD = 256
POISON = 0xA5


def graph_ms(function, witness=None):
    stream = torch.cuda.Stream()
    stream.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(stream):
        for _ in range(2):
            function()
    stream.synchronize()
    graph = torch.cuda.CUDAGraph()
    with torch.cuda.graph(graph, stream=stream):
        function()
    if witness is not None:
        probe = witness.flatten()[:1]
        expected = probe.clone()
        probe.fill_(float('nan'))
        graph.replay()
        assert torch.equal(probe, expected), 'empty capture'
    samples = []
    for _ in range(9):
        start, end = [torch.cuda.Event(enable_timing=True) for _ in range(2)]
        start.record()
        for _ in range(4):
            graph.replay()
        end.record()
        end.synchronize()
        samples.append(start.elapsed_time(end) / 4)
    return median(samples)


def metrics(a, b):
    a, b = a.flatten(), b.reshape(-1)
    assert a.numel() == b.numel()
    delta = (a.double() - b.double()).abs()
    return {
        "max_abs": delta.max().item(),
        "relative_l2": (delta.norm() / b.double().norm().clamp_min(1e-20)).item(),
        "tight": bool((delta <= 1e-4 + 1e-4 * b.double().abs()).all()),
    }


def run_candidate(folder, inputs, model):
    original = CompiledPipeline.from_build(folder, compile_cubins=False)
    allocations, offsets, end = [], [], 0
    for alloc in original.plan.internal_buffers:
        start = -(-(end + GUARD) // alloc.alignment) * alloc.alignment
        offsets.extend((start - GUARD, start + alloc.nbytes))
        allocations.append(replace(alloc, arena_offset=start))
        end = offsets[-1] + GUARD
    cubins = {}
    for stage, digest in json.loads((folder / 'hashes.json').read_text()).items():
        cubin = folder / 'cubins' / f'{stage}.cubin'
        assert hashlib.sha256(cubin.read_bytes()).hexdigest() == digest
        cubins[stage] = cubin
    plan = replace(original.plan, internal_buffers=tuple(allocations), total_internal_bytes=end)
    with CompiledPipeline(plan, cubins=cubins) as pipe:
        buffers, raw, readonly, states = {}, [], [], {}
        out = None
        for spec in json.loads((folder / 'public_buffers.json').read_text()):
            ty = {'f32': torch.float32, 'i64': torch.int64, 'i32': torch.int32}[spec['elem']]
            size = spec['extent'] * torch.empty((), dtype=ty).element_size()
            base = torch.full((size + 2 * GUARD,), POISON, dtype=torch.uint8, device='cuda')
            raw.append(base)
            tensor = base[GUARD:-GUARD].view(ty)
            role = spec['role']
            if role == 'output':
                tensor.fill_(float('nan'))
                out = tensor
            else:
                source, name = spec['label'].split(':', 1)
                if source == 'input':
                    value = inputs[int(name)]
                elif source == 'buffer':
                    value = model.get_buffer(name)
                else:
                    value = model.get_parameter(name)
                tensor.copy_(value.reshape(-1))
                if role == 'state':
                    states[name] = tensor.view_as(value)
                else:
                    readonly.append((tensor, value))
            buffers[spec['argument']] = tensor
        assert out is not None
        prepared = pipe.prepare(buffers)
        cuda, check, _ = pipe._require_cuda()
        if end:
            check(cuda.cuMemsetD8_v2(pipe._scratch_ptr, POISON, end), 'poison scratch')
        def launch():
            prepared.launch(stream=torch.cuda.current_stream().cuda_stream)
        launch()
        direct = out.clone()
        state = {k: v.clone() for k, v in states.items()}
        elapsed = graph_ms(launch, out)
        torch.cuda.synchronize()
        assert torch.equal(out, direct)
        assert all((base[:GUARD] == POISON).all() and (base[-GUARD:] == POISON).all() for base in raw)
        assert all(torch.equal(t, v.reshape(-1)) for t, v in readonly)
        guard = ctypes.create_string_buffer(GUARD)
        for offset in offsets:
            check(cuda.cuMemcpyDtoH_v2(guard, pipe._scratch_ptr + offset, GUARD), 'read private guard')
            assert guard.raw == bytes([POISON]) * GUARD
        return dict(launches=len(pipe.plan.stages), graph_ms=elapsed, public_guards=len(raw), private_guards=len(allocations),
                    unchanged_inputs=len(readonly), candidate=pipe.plan.candidate_identity), direct, state


def build(args):
    from bench.export.l3 import export_l3_model
    from bench.export.materialize import apply_hints_or_auto_lower
    from kcert import Session

    for track in ("strict", "tf32"):
        for variant in ("original", "fused"):
            tf32 = track == "tf32"
            program = export_l3_model(
                args.model, target_profile="h100@v0", tf32=tf32, prefer_wgmma=tf32,
                **{args.candidate_option: variant == "fused"},
            )
            original = program.open_session(target="h100@v0", device="fusion-full")
            scheduled = apply_hints_or_auto_lower(original, program)
            replay = Session.replay(program.mlir, program.contract, scheduled.recipe(), device="fusion-full")
            if replay.candidate_identity != scheduled.candidate_identity:
                raise ValueError("recipe replay produced a different candidate")
            folder = args.root / f"model{args.model}-{track}-{variant}"
            receipt = scheduled.build(folder)
            with CompiledPipeline.from_build(folder) as pipeline:
                hashes = {name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in pipeline.cubins.items()}
            manifest = json.loads(receipt.manifest_path.read_text())
            for stage in manifest["stages"]:
                stage["artifact"] = Path(stage["artifact"]).name
            receipt.manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
            (folder / "public_buffers.json").write_text(json.dumps(program.public_buffers, indent=2) + "\n")
            (folder / "hashes.json").write_text(json.dumps(hashes, indent=2) + "\n")


def load_upstream(root, model_id):
    module_path, = root.glob(f"{model_id}_*.py")
    manifest = json.loads((root / "upstream_manifest.json").read_text())
    entry, = (entry for entry in manifest["files"] if entry["name"] == module_path.name)
    if hashlib.sha256(module_path.read_bytes()).hexdigest() != entry["sha256"]:
        raise ValueError(f"upstream fixture hash mismatch for {module_path}")
    spec = importlib.util.spec_from_file_location("upstream", module_path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module, entry["sha256"]


def compare_baselines(model, inputs, output, state):
    rows = {}
    for baseline in ("eager", "compile"):
        target = deepcopy(model)
        torch._dynamo.reset()
        call = torch.compile(target, fullgraph=True, options={"triton.cudagraphs": False}) if baseline == "compile" else target
        expected = call(*inputs)
        state_errors = {name: metrics(value, target.get_buffer(name)) for name, value in state.items()}
        rows[baseline] = dict(graph_ms=graph_ms(lambda: call(*inputs)), output=metrics(output, expected), state=state_errors)
    return rows


def measure(args):
    flags = torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32
    if flags != (False, True) or torch.cuda.get_device_capability() != (9, 0):
        raise RuntimeError("expected Hopper and the archived Torch Default TF32 settings")
    module, digest = load_upstream(args.root, args.model)
    report = dict(job=os.getenv("SLURM_JOB_ID"), model=args.model, device=torch.cuda.get_device_name(),
                  torch=torch.__version__, upstream_sha256=digest, measurements=[])
    for seed in (1907, 1234):
        torch.manual_seed(42)
        model = module.Model(*module.get_init_inputs()).cuda().train()
        torch.manual_seed(seed)
        inputs = [x.cuda() for x in module.get_inputs()]
        for track in ("strict", "tf32"):
            torch.backends.cuda.matmul.allow_tf32 = track == "tf32"
            torch.backends.cudnn.allow_tf32 = True
            row = dict(seed=seed, track=track, matmul_tf32=track == "tf32", cudnn_tf32=True)
            before = args.root / f"model{args.model}-{track}-original"
            after = args.root / f"model{args.model}-{track}-fused"
            row["original"], original, old_state = run_candidate(before, inputs, model)
            row["fused"], output, state = run_candidate(after, inputs, model)
            row["bitwise_output"] = torch.equal(output, original)
            row["bitwise_state"] = state.keys() == old_state.keys() and all(torch.equal(v, old_state[k]) for k, v in state.items())
            row["matched_kcert"] = metrics(output, original)
            assert torch.isfinite(output).all() and all(torch.isfinite(v).all() for v in state.values())
            assert row["bitwise_state"]
            if args.model == 18 and track == "tf32":
                assert row["matched_kcert"]["relative_l2"] <= 1e-2
            else:
                assert row["bitwise_output"]
            row.update(compare_baselines(model, inputs, output, state))
            report["measurements"].append(row)
            (args.root / f"results-{args.model}.json").write_text(json.dumps(report, indent=2) + "\n")
            print(json.dumps(row), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    builder = modes.add_parser("build")
    builder.add_argument("--candidate-option", required=True, choices=("hopper_l3_fusion", "hopper_cat_convolution", "hopper_depthwise_nhwc"))
    for p in (builder, modes.add_parser("run")):
        p.add_argument("root", type=Path)
        p.add_argument("model", type=int)
    args = parser.parse_args()
    if args.mode == "build":
        build(args)
    else:
        global torch
        import torch
        with torch.no_grad():
            measure(args)


if __name__ == "__main__":
    main()
