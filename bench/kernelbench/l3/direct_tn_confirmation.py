"""Build or time matched #3 bias/ReLU and #33 deep-K GEMM stages on Hopper.

Build on a machine with the repository's SM90a toolchain and source_core:
    python -m bench.kernelbench.l3.direct_tn_confirmation build BUNDLE --executable SOURCE_CORE
Copy the bundle, this script, kcert/, and runtime/ to the GH200 allocation:
    python direct_tn_confirmation.py run BUNDLE

Include --cases gelu256 tanh256 on both commands to measure the declared
software activation after the bias. The residual and split-residual cases
apply column bias, a scalar multiply and an output-shaped residual add.
Times are graph milliseconds per call.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import statistics
import sys
from pathlib import Path


CASES = {"mlp3": (1024, 1024, 1024), "rnn33": (256, 16384, 32768),
         "gelu256": (256, 256, 256), "tanh256": (256, 256, 256),
         "residual": (256, 256, 1024), "split-residual": (256, 256, 1024),
         "register-nn-residual": (256, 512, 128), "register-tt-residual": (512, 256, 128),
         "register-nn-short": (256, 512, 32), "register-tt-gelu": (512, 256, 128),
         "register-nn-tanh": (256, 512, 128)}
DEFAULT_CASES = ("mlp3", "rnn33")
SEEDS = (20261026, 20261154)
ARCHIVED_DEFAULT = (False, True)  # matmul, cuDNN


def build(bundle, executable, cases=DEFAULT_CASES):
    from bench.export.l1 import export_l1_kernel
    from bench.kernelbench.l1.gemm.gemm_epilogue.workload import BIAS_SCALE_RESIDUAL, EpilogueShape
    from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape
    from kcert import Session
    from kcert.launch import CompiledPipeline

    for name in cases:
        m, n, k = CASES[name]
        fused = name != "rnn33"
        split = name in ("rnn33", "split-residual")
        a_transposed = name.startswith("register-tt")
        b_transposed = not name.startswith("register-nn")
        if name in ("gelu256", "tanh256", "register-tt-gelu", "register-nn-tanh"):
            from bench.export.l3 import _import_l3_modules
            _, plans, _, _ = _import_l3_modules()
            shape = plans.ActivationEpilogueShape(m, n, k, "gemm", views=(("bias", "column"),),
                                                  steps=plans.epilogue(()), a_transposed=a_transposed,
                                                  b_transposed=b_transposed, activations=(name.split("-")[-1].removesuffix("256"),))
        elif name.endswith("residual"):
            views, steps = BIAS_SCALE_RESIDUAL
            shape = EpilogueShape(m, n, k, "gemm", views=views, steps=steps,
                                  a_transposed=a_transposed, b_transposed=b_transposed)
        elif fused:
            shape = EpilogueShape(m, n, k, "gemm", a_transposed=a_transposed, b_transposed=b_transposed,
                                  views=(("bias", "column"),),
                                  steps=(("load", "b", "bias", "column"), ("add", "sum", "dot", "b"),
                                         ("cmp", "p", "ole", "sum", 0.), ("select", "out", "p", 0., "sum")))
        else:
            shape = LayoutShape(m, n, k, "gemm", b_transposed=True)
        contract = shape.contract()
        contract["values"] = [v for i in (0, 1) for v in (
            {"argument": i, "kind": "finite-magnitude", "format": "f32", "magnitude_below_power": 54},
            {"argument": i, "kind": "no-subnormal", "format": "f32"})]
        program = export_l1_kernel(shape.source(), contract, stage_id="gemm")
        for track in ("strict", "tf32"):
            mlir = program.mlir
            if split and track == "tf32":
                at = mlir.index("    func.call ")
                mlir = mlir[:at] + f"    %partials = memref.alloc() : memref<{4*m*n}xf32>\n" + mlir[at:]
            sess = Session(mlir, program.contract, target="h100@v0", device="test-gh200-1594",
                           allowed_policies=("exact", "tf32-rne/v1"), executable=executable)
            step = "contraction.ordered_fp32_tiles_epilogue" if fused else "contraction.ordered_fp32_tiles"
            sess = sess.lower("gemm", step, integers=[128, 128, 16, 32, 64, 4, 2])
            if track == "tf32":
                params = {"variant": "direct_rne_epilogue" if fused else "direct_rne"}
                if name.startswith("register-"):
                    params["operand_path"] = "register-a"
                if split:
                    params.update(workspace="partials", split_k=4)
                # Small rectangular register-A probes use all four existing wide tiles.
                grid = 4 if name.startswith("register-") else 128
                sess = sess.lower("gemm", "contraction.strided_leaf", grid=grid, **params)
            dest = bundle / f"{name}-{track}"
            receipt = sess.build(dest)
            CompiledPipeline.from_build(dest)
            manifest = json.loads(receipt.manifest_path.read_text())
            for stage in manifest["stages"]:
                stage["artifact"] = Path(stage["artifact"]).name
            receipt.manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
            files = ["manifest.json"]
            for stage in manifest["stages"]:
                files.extend((stage["artifact"], f"cubins/{stage['id']}.cubin"))
            hashes = {f: hashlib.sha256((dest / f).read_bytes()).hexdigest() for f in files}
            (dest / "hashes.json").write_text(json.dumps(hashes, indent=2) + "\n")
            print(f"Built {name} {track}", flush=True)


def graph_time(torch, fn, witness=None):
    side = torch.cuda.Stream()
    side.wait_stream(torch.cuda.current_stream())
    with torch.cuda.stream(side):
        for _ in range(3):
            result = fn()
    torch.cuda.current_stream().wait_stream(side)
    graph = torch.cuda.CUDAGraph()
    with torch.cuda.graph(graph, stream=side):
        result = fn()
    if witness is not None:
        expected = witness.clone()
        witness.fill_(float("nan"))
    graph.replay()
    if witness is not None and not torch.equal(witness.view(torch.int32), expected.view(torch.int32)):
        raise ValueError("the captured GEMM failed to reproduce the full output")
    times = []
    for _ in range(7):
        start, end = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
        start.record()
        for _ in range(12):
            graph.replay()
        end.record()
        end.synchronize()
        times.append(start.elapsed_time(end) / 12)
    return statistics.median(times)


def timing(torch, bundle, name, seed):
    from kcert.launch import CompiledPipeline

    m, n, k = CASES[name]
    torch.manual_seed(seed)
    a = torch.randn((k, m) if name.startswith("register-tt") else (m, k), device="cuda")
    b = torch.randn((k, n) if name.startswith("register-nn") else (n, k), device="cuda") * k**-0.5
    guarded = torch.full((m*n + 128,), -7777., device="cuda")
    c = guarded[64:-64].view(m, n)
    bias = torch.randn(n, device="cuda")
    buffers = {0: a, 1: b, 2: c}
    if name != "rnn33":
        buffers[3] = bias
    residual = None
    input_words = {}
    if name.endswith("residual"):
        residual = torch.randn(m, n, device="cuda")
        buffers[4] = residual
    if residual is not None or name.startswith("register-"):
        for operand in (a, b):
            mag = operand.abs()
            if not ((mag < 2**54) & ((mag == 0) | (mag >= torch.finfo(operand.dtype).tiny))).all():
                raise ValueError("the runtime GEMM operand violates its finite-magnitude or no-subnormal premise")
        input_words = {i: v.view(torch.int32).clone() for i, v in buffers.items() if i != 2}
    scalars = dict(enumerate((m, n, k), start=len(buffers)))

    def eager():
        if name == "rnn33":
            return a @ b.T
        if name.startswith("register-"):
            raw = torch.addmm(bias, a.T if name.startswith("register-tt") else a,
                              b if name.startswith("register-nn") else b.T)
        else:
            raw = torch.nn.functional.linear(a, b, bias)
        if residual is not None:
            return raw * 0.5 + residual
        if name in ("gelu256", "register-tt-gelu"):
            return torch.nn.functional.gelu(raw, approximate="none")
        return raw.tanh() if name in ("tanh256", "register-nn-tanh") else raw.relu()

    torch.backends.cuda.matmul.allow_tf32 = torch.backends.cudnn.allow_tf32 = False
    oracle = eager()
    for track, (matmul, cudnn) in (("strict", ARCHIVED_DEFAULT), ("tf32", (True, True))):
        torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = matmul, cudnn
        torch._dynamo.reset()
        compiled = torch.compile(eager, options={"triton.cudagraphs": False})
        matched_eager, matched_compile = eager(), compiled()
        torch.cuda.synchronize()
        dest = bundle / f"{name}-{track}"
        hash_file = dest / "hashes.json"
        hashes = json.loads(hash_file.read_text()) if hash_file.exists() else {}
        if input_words and not hashes:
            raise ValueError(f"missing residual candidate digests for {dest}")
        for rel, digest in hashes.items():
            if hashlib.sha256((dest / rel).read_bytes()).hexdigest() != digest:
                raise ValueError(f"artifact hash mismatch in {dest / rel}")
        with CompiledPipeline.from_build(dest, compile_cubins=False) as pipe:
            pipe.cubins = {s.stage_id: dest / "cubins" / f"{s.stage_id}.cubin" for s in pipe.plan.stages}
            launch = pipe.prepare(buffers, scalars)

            def candidate():
                launch.launch(stream=torch.cuda.current_stream().cuda_stream)

            c.fill_(-7777.)
            candidate()
            torch.cuda.synchronize()
            strict_rel = (torch.linalg.vector_norm(c-oracle) / torch.linalg.vector_norm(oracle)).item()
            guard_ok = bool((guarded[:64] == -7777.).all() and (guarded[-64:] == -7777.).all())
            limit = 0.003 if track == "tf32" else 0.00005
            eager_rel = (torch.linalg.vector_norm(c-matched_eager) / torch.linalg.vector_norm(matched_eager)).item()
            compile_rel = (torch.linalg.vector_norm(c-matched_compile) / torch.linalg.vector_norm(matched_compile)).item()
            record = dict(stage=name, shape=[m, n, k], track=track, seed=seed,
                          candidate_graph_ms=graph_time(torch, candidate, c if input_words else None),
                          torch_eager_graph_ms=graph_time(torch, eager),
                          torch_compile_graph_ms=graph_time(torch, compiled), matmul_allow_tf32=matmul,
                          cudnn_allow_tf32=cudnn, strict_relative_l2=strict_rel, eager_relative_l2=eager_rel,
                          compile_relative_l2=compile_rel, strict_max_abs=(c-oracle).abs().max().item(),
                          eager_max_abs=(c-matched_eager).abs().max().item(),
                          compile_max_abs=(c-matched_compile).abs().max().item(), guards=guard_ok,
                          device=torch.cuda.get_device_name(), torch=torch.__version__, cuda=torch.version.cuda,
                          passed=guard_ok and max(strict_rel, eager_rel, compile_rel) < limit)
            if input_words:
                record["artifacts"] = hashes
                record["checked_operand_premises"] = 4
                record["captured_output_bitwise"] = True
                record["unchanged_inputs"] = all(torch.equal(buffers[i].view(torch.int32), words)
                                                  for i, words in input_words.items())
                record["passed"] = record["passed"] and record["unchanged_inputs"]
            print(json.dumps(record), flush=True)
            yield record


def run(bundle, cases=DEFAULT_CASES):
    import torch

    original = (torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32)
    if original != ARCHIVED_DEFAULT:
        raise RuntimeError(f"Torch defaults are {original}, archive requires {ARCHIVED_DEFAULT} (matmul, cuDNN)")
    records = []
    try:
        with torch.no_grad():
            for seed in SEEDS:
                for name in cases:
                    records.extend(timing(torch, bundle, name, seed))
                    (bundle / "results.json").write_text(json.dumps(records, indent=2) + "\n")
    finally:
        torch.backends.cuda.matmul.allow_tf32, torch.backends.cudnn.allow_tf32 = original
    return all(row["passed"] for row in records)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        raise SystemExit(0 if run(Path(__file__).resolve().parent) else 1)
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    b = sub.add_parser("build")
    b.add_argument("bundle", type=Path)
    b.add_argument("--executable", type=Path, required=True)
    r = sub.add_parser("run")
    r.add_argument("bundle", type=Path)
    for command in (b, r):
        command.add_argument("--cases", nargs="+", choices=CASES, default=DEFAULT_CASES)
    args = parser.parse_args()
    if args.action == "build":
        build(args.bundle, args.executable, args.cases)
    else:
        raise SystemExit(0 if run(args.bundle, args.cases) else 1)
