"""Build or measure small Hopper TN tiles, including a dense batched B and odd-N tile grids.

    python -m bench.kernelbench.l3.small_tn_confirmation build BUNDLE --executable SOURCE_CORE
    python small_tn_confirmation.py run BUNDLE

The run subcommand needs the bundle and the matching kcert/ and runtime/ packages.
"""
import argparse
import json
import statistics
from pathlib import Path


CASES = {
    "mlp3": (1024, 1024, 1024, 0),
    # #43/#44 Q.K^T dimensions with B already packed as [batch, N, K].
    "qk43-packed": (524288, 512, 96, 512),
    "row-cluster": (512, 64, 256, 256),
}
TILES = ((64, 64), (64, 128), (128, 64))
SEEDS = (20261026, 20261154)
DEFAULT = (False, True)


def candidates(n, rb):
    yield "strict", None
    for bm, bn in TILES:
        group = bm if n % (2 * bn) == 0 else 2 * bm
        if n % bn == 0 and rb % group == 0:
            yield f"tf32-{bm}x{bn}", (bm, bn)


def build(bundle, executable):
    from bench.export.l1 import export_l1_kernel
    from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
    from kcert import Session
    from kcert.launch import CompiledPipeline

    for name, (m, n, k, rb) in CASES.items():
        shape = LayoutShape(m, n, k, name, b_transposed=True, batch_rows=rb)
        contract = shape.contract()
        contract["values"] = [v for i in (0, 1) for v in (
            {"argument": i, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
            {"argument": i, "kind": "no-subnormal", "format": "f32"})]
        program = export_l1_kernel(shape.source(), contract, stage_id="gemm")
        sess = Session(program.mlir, program.contract, target="h100@v0", device="test-gh200-1427",
                       allowed_policies=("exact", "tf32-rne/v1"), executable=executable)
        source_tile = [128, 64, 16, 64, 32, 4, 2] if n == 64 else [128, 128, 16, 32, 64, 4, 2]
        sess = sess.lower("gemm", "contraction.ordered_fp32_tiles", integers=source_tile)
        for track, tile in candidates(n, rb):
            chosen = sess
            if tile:
                bm, bn = tile
                chosen = sess.lower("gemm", "contraction.strided_leaf", variant="direct_rne",
                                    tile_rows=bm, tile_columns=bn, grid=128)
            dest = bundle / f"{name}-{track}"
            receipt = chosen.build(dest)
            CompiledPipeline.from_build(dest)
            manifest = json.loads(receipt.manifest_path.read_text())
            for stage in manifest["stages"]:
                stage["artifact"] = Path(stage["artifact"]).name
            receipt.manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
            print(f"Built {name} {track}", flush=True)


def measure(torch, op):
    stream = torch.cuda.Stream()
    stream.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(stream):
        for _ in range(3):
            result = op()
    torch.cuda.current_stream().wait_stream(stream)
    graph = torch.cuda.CUDAGraph()
    with torch.cuda.graph(graph, stream=stream):
        result = op()
    graph.replay()
    samples = []
    for _ in range(7):
        start, end = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
        start.record()
        for _ in range(12):
            graph.replay()
        end.record()
        end.synchronize()
        samples.append(start.elapsed_time(end) / 12)
    return statistics.median(samples)


def inspect_case(torch, bundle, name, seed):
    from kcert.launch import CompiledPipeline

    m, n, k, rb = CASES[name]
    torch.manual_seed(seed)
    a = torch.randn((m//rb, rb, k) if rb else (m, k), device="cuda")
    b = torch.randn((m//rb, n, k) if rb else (n, k), device="cuda") * k**-0.5
    guarded = torch.full((m*n + 128,), -7777., device="cuda")
    out = guarded[64:-64].view(a.shape[:-1] + (n,))

    def eager():
        return torch.bmm(a, b.transpose(1, 2)) if rb else a @ b.T

    torch.backends.cuda.matmul.allow_tf32 = torch.backends.cudnn.allow_tf32 = False
    oracle = eager()
    for track, tile in candidates(n, rb):
        flags = (True, True) if tile else DEFAULT
        torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = flags
        torch._dynamo.reset()
        compiled = torch.compile(eager, options={"triton.cudagraphs": False})
        references = {"strict": oracle, "eager": eager(), "compile": compiled()}
        torch.cuda.synchronize()
        dest = bundle / f"{name}-{track}"
        with CompiledPipeline.from_build(dest, compile_cubins=False) as pipe:
            pipe.cubins = {s.stage_id: dest / "cubins" / f"{s.stage_id}.cubin" for s in pipe.plan.stages}
            launch = pipe.prepare({0: a, 1: b, 2: out}, {3: m, 4: n, 5: k})
            def run():
                launch.launch(stream=torch.cuda.current_stream().cuda_stream)

            guarded.fill_(-7777.)
            run()
            torch.cuda.synchronize()
            errors = {}
            for key, ref in references.items():
                diff = out - ref
                errors[key + "_relative_l2"] = (torch.linalg.vector_norm(diff) / torch.linalg.vector_norm(ref)).item()
                errors[key + "_max_abs"] = diff.abs().max().item()
            guards = bool((guarded[:64] == -7777.).all() and (guarded[-64:] == -7777.).all())
            passed = guards and all(errors[key + "_relative_l2"] < (0.003 if tile else 0.00005) for key in references)
            row = dict(stage=name, shape=[m,n,k,rb], track=track, seed=seed, guards=guards, passed=passed,
                       device=torch.cuda.get_device_name(), torch=torch.__version__, cuda=torch.version.cuda,
                       matmul_allow_tf32=flags[0], cudnn_allow_tf32=flags[1], candidate_graph_ms=measure(torch, run),
                       torch_eager_graph_ms=measure(torch, eager), torch_compile_graph_ms=measure(torch, compiled), **errors)
            print(json.dumps(row), flush=True)
            yield row


def run(bundle):
    import torch

    original = (torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32)
    if original != DEFAULT:
        raise RuntimeError(f"Archive requires Torch defaults {DEFAULT} (matmul, cuDNN), observed {original}")
    records = []
    try:
        with torch.no_grad():
            for seed in SEEDS:
                for name in CASES:
                    for row in inspect_case(torch, bundle, name, seed):
                        records.append(row)
                        (bundle / "results.json").write_text(json.dumps(records, indent=2) + "\n")
    finally:
        torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = original
    return all(row["passed"] for row in records)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    b = sub.add_parser("build")
    b.add_argument("bundle", type=Path)
    b.add_argument("--executable", type=Path, required=True)
    sub.add_parser("run").add_argument("bundle", type=Path)
    args = parser.parse_args()
    if args.action == "build":
        build(args.bundle, args.executable)
    else:
        raise SystemExit(0 if run(args.bundle) else 1)
