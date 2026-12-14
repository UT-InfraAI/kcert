"""Public registered Torque AWQ serial-to-distributed 7-pass lowering, replay, SASS check, and A100 verification."""
from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
import os
import re
import statistics
import struct
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from bench.quant.torque_awq.reference import (
    expected,
    finite_caller,
    serial_expected,
    serial_output_budgets,
)
from bench.quant.torque_awq.suite import Shape
from kcert import Session
from kcert.launch import CompiledPipeline
from runtime.numerics.dot_contract import finite_units


def serial_fold_sites(sess: Session) -> list[int]:
    st = sess._program["stages"][0]
    fn = sess._program["symbols"][st["symbol"]]
    ops = fn["body"]["operations"]
    outer_site, outer = next((i, op) for i, op in enumerate(ops) if op["name"] == "scf.for")
    row_site, row = next((i, op) for i, op in enumerate(outer["regions"][0]["operations"]) if op["name"] == "scf.for")
    fold_site, _ = next((i, op) for i, op in enumerate(row["regions"][0]["operations"]) if op["name"] == "scf.for")
    return [outer_site, row_site, fold_site]


def distribution_params_from_emitted(emitted: str, outer_site: int, row_site: int, fold_site: int) -> tuple[list[int], int, int]:
    lines = emitted.splitlines()
    idx = next(i for i, line in enumerate(lines) if '"scf.for"' in line and line.count("%v") > 20)
    body = lines[idx + 2 : idx + 14]
    m_sh = re.search(r'"arith\.shrui"\(%v\d+, %v(\d+)\)', body[4])
    m_gr = re.search(r'"arith\.addi"\(%v\d+, %v(\d+)\)', body[9])
    assert m_sh and m_gr, f"Failed to locate shrui/addi operands in:\n" + "\n".join(body)
    return [outer_site, row_site, fold_site], int(m_gr.group(1)), int(m_sh.group(1))


def exact_distribution_params(sess: Session) -> tuple[list[int], int, int]:
    st = sess._program["stages"][0]
    fn = sess._program["symbols"][st["symbol"]]
    ops = fn["body"]["operations"]
    outer_site, outer = next((i, op) for i, op in enumerate(ops) if op["name"] == "scf.for")
    row_site, row = next((i, op) for i, op in enumerate(outer["regions"][0]["operations"]) if op["name"] == "scf.for")
    fold_site, fold = next(
        (i, op)
        for i, op in enumerate(row["regions"][0]["operations"])
        if op["name"] == "scf.for" and len(op["results"]) == 32
    )
    comp = fold["regions"][0]["operations"]
    assert comp[4]["name"] == "arith.shrui" and comp[9]["name"] == "arith.addi"
    return [outer_site, row_site, fold_site], comp[9]["operands"][1][0], comp[4]["operands"][1][0]


def compile_serial_7pass(
    shape: Shape,
    *,
    coalesce: int = 8,
    coarsen: int = 2,
    scoped_fuse: bool = True,
    decoder: bool = True,
    vector_load: bool = True,
    device: str = "a100-native-check",
) -> tuple[Session, Session]:
    sess0 = Session(
        shape.serial_source().decode("utf-8"),
        shape.serial_contract(),
        target="a100@v0",
        allowed_policies=("fp16-reassociated-fma/v1", "exact"),
        device=device,
    )
    sid = sess0._program["stages"][0]["id"]
    sites = serial_fold_sites(sess0)
    s = sess0.lower(
        sid,
        "floating.reassociate_fma_carries",
        at=sites,
        integers=[32],
        policy="fp16-reassociated-fma/v1",
    )
    dist_sites, group_op, shift_op = distribution_params_from_emitted(
        s.mlir(stage=sid), sites[0] + 98, sites[1], sites[2]
    )
    s = s.lower(sid, "loop.distribute_carries", at=dist_sites, integers=[1, shape.columns, group_op, shift_op])
    if coalesce != 1:
        s = s.lower(sid, "gpu.coalesce_workgroups", at=[], integers=[coalesce])
    if coarsen != 1:
        s = s.lower(sid, "gpu.coarsen_participants", at=[], integers=[coarsen])
    if scoped_fuse:
        s = s.lower(sid, "loop.fuse_current_readonly_members", at=[])
    if decoder:
        s = s.lower(sid, "integer.pack_int4_fp32", at=[])
    if vector_load:
        s = s.lower(sid, "memory.fp16.vector_load", at=[])
    return sess0, s


def compile_exact_6pass(
    shape: Shape,
    *,
    coalesce: int = 8,
    coarsen: int = 2,
    scoped_fuse: bool = True,
    decoder: bool = True,
    vector_load: bool = True,
    device: str = "a100-native-check",
) -> tuple[Session, Session]:
    sess0 = Session(
        shape.source().decode("utf-8"),
        shape.contract(),
        target="a100@v0",
        allowed_policies=("exact",),
        device=device,
    )
    sid = sess0._program["stages"][0]["id"]
    dist_sites, group_op, shift_op = exact_distribution_params(sess0)
    s = sess0.lower(sid, "loop.distribute_carries", at=dist_sites, integers=[1, shape.columns, group_op, shift_op])
    if coalesce != 1:
        s = s.lower(sid, "gpu.coalesce_workgroups", at=[], integers=[coalesce])
    if coarsen != 1:
        s = s.lower(sid, "gpu.coarsen_participants", at=[], integers=[coarsen])
    if scoped_fuse:
        s = s.lower(sid, "loop.fuse_current_readonly_members", at=[])
    if decoder:
        s = s.lower(sid, "integer.pack_int4_fp32", at=[])
    if vector_load:
        s = s.lower(sid, "memory.fp16.vector_load", at=[])
    return sess0, s


_CUDA_CTX = None


def _init_cuda():
    global _CUDA_CTX
    from runtime.launch.launch_wrapper import check_cuda, cuda

    assert cuda is not None, "CUDA driver unavailable"
    if _CUDA_CTX is None:
        check_cuda(cuda.cuInit(0), "cuInit")
        dev = ctypes.c_int()
        check_cuda(cuda.cuDeviceGet(ctypes.byref(dev), 0), "cuDeviceGet")
        ctx = ctypes.c_void_p()
        check_cuda(cuda.cuDevicePrimaryCtxRetain(ctypes.byref(ctx), dev), "cuDevicePrimaryCtxRetain")
        check_cuda(cuda.cuCtxSetCurrent(ctx), "cuCtxSetCurrent")
        _CUDA_CTX = ctx
    return cuda, check_cuda


def _alloc_htod(cuda, check_cuda, data: bytes) -> int:
    ptr = ctypes.c_uint64()
    nbytes = max(16, len(data))
    check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(ptr), nbytes), "cuMemAlloc_v2")
    if data:
        buf = (ctypes.c_ubyte * len(data)).from_buffer_copy(data)
        check_cuda(cuda.cuMemcpyHtoD_v2(ptr.value, buf, len(data)), "cuMemcpyHtoD_v2")
    return int(ptr.value)


def _dtoh(cuda, check_cuda, ptr: int, nbytes: int) -> bytes:
    buf = (ctypes.c_ubyte * nbytes)()
    check_cuda(cuda.cuMemcpyDtoH_v2(buf, ptr, nbytes), "cuMemcpyDtoH_v2")
    return bytes(buf)


def run_on_gpu(build_dir: Path, shape: Shape, payloads: list[bytes], vectors: int, init_output: bytes) -> bytes:
    cuda, check_cuda = _init_cuda()
    ptrs = [_alloc_htod(cuda, check_cuda, p) for p in payloads]
    out_ptr = _alloc_htod(cuda, check_cuda, init_output)
    try:
        with CompiledPipeline.from_build(build_dir, pins_path=os.environ.get("KDSL_TOOLCHAIN_PINS")) as pipe:
            pipe.launch({0: ptrs[0], 1: ptrs[1], 2: ptrs[2], 3: ptrs[3], 4: out_ptr}, scalars={5: vectors})
            check_cuda(cuda.cuCtxSynchronize(), "cuCtxSynchronize")
        return _dtoh(cuda, check_cuda, out_ptr, len(init_output))
    finally:
        for p in ptrs + [out_ptr]:
            cuda.cuMemFree_v2(p)


def benchmark_cuda_graph_us(build_dir: Path, shape: Shape, *, graph_launches: int = 64, samples: int = 17) -> dict:
    cuda, check_cuda = _init_cuda()
    ptrs = [
        _alloc_htod(cuda, check_cuda, bytes(shape.sizes[i]))
        for i in range(5)
    ]
    stream = ctypes.c_void_p()
    check_cuda(cuda.cuStreamCreate(ctypes.byref(stream), 0), "cuStreamCreate")
    graph = ctypes.c_void_p()
    graph_exec = ctypes.c_void_p()
    ev_s = ctypes.c_void_p()
    ev_e = ctypes.c_void_p()
    check_cuda(cuda.cuEventCreate(ctypes.byref(ev_s), 0), "cuEventCreate")
    check_cuda(cuda.cuEventCreate(ctypes.byref(ev_e), 0), "cuEventCreate")
    try:
        with CompiledPipeline.from_build(build_dir, pins_path=os.environ.get("KDSL_TOOLCHAIN_PINS")) as pipe:
            prepared = pipe.prepare({0: ptrs[0], 1: ptrs[1], 2: ptrs[2], 3: ptrs[3], 4: ptrs[4]}, scalars={5: 1})
            for _ in range(16):
                prepared.launch(stream=stream.value)
            check_cuda(cuda.cuStreamSynchronize(stream), "warmup sync")

            # Capture 64-launch CUDA graph (matches pinned V9 benchmark protocol)
            cuda.cuStreamBeginCapture_v2.argtypes = [ctypes.c_void_p, ctypes.c_int]
            cuda.cuStreamEndCapture.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p)]
            check_cuda(cuda.cuStreamBeginCapture_v2(stream, 0), "cuStreamBeginCapture_v2")
            for _ in range(graph_launches):
                prepared.launch(stream=stream.value)
            check_cuda(cuda.cuStreamEndCapture(stream, ctypes.byref(graph)), "cuStreamEndCapture")
            if hasattr(cuda, "cuGraphInstantiateWithFlags"):
                cuda.cuGraphInstantiateWithFlags.argtypes = [
                    ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_uint64
                ]
                check_cuda(cuda.cuGraphInstantiateWithFlags(ctypes.byref(graph_exec), graph, 0), "cuGraphInstantiateWithFlags")
            else:
                cuda.cuGraphInstantiate_v2.argtypes = [
                    ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t
                ]
                check_cuda(cuda.cuGraphInstantiate_v2(ctypes.byref(graph_exec), graph, None, None, 0), "cuGraphInstantiate_v2")
            cuda.cuGraphLaunch.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
            for _ in range(5):
                check_cuda(cuda.cuGraphLaunch(graph_exec, stream), "warmup graph")
            check_cuda(cuda.cuStreamSynchronize(stream), "warmup graph sync")

            times_us = []
            elapsed_ms = ctypes.c_float()
            cuda.cuEventElapsedTime.argtypes = [ctypes.POINTER(ctypes.c_float), ctypes.c_void_p, ctypes.c_void_p]
            for _ in range(samples):
                check_cuda(cuda.cuEventRecord(ev_s, stream), "cuEventRecord start")
                check_cuda(cuda.cuGraphLaunch(graph_exec, stream), "cuGraphLaunch")
                check_cuda(cuda.cuEventRecord(ev_e, stream), "cuEventRecord end")
                check_cuda(cuda.cuEventSynchronize(ev_e), "cuEventSynchronize")
                check_cuda(cuda.cuEventElapsedTime(ctypes.byref(elapsed_ms), ev_s, ev_e), "cuEventElapsedTime")
                times_us.append(float(elapsed_ms.value) * 1000.0 / graph_launches)
            return {
                "median_us": round(statistics.median(times_us), 3),
                "min_us": round(min(times_us), 3),
                "max_us": round(max(times_us), 3),
                "samples_us": [round(x, 3) for x in times_us],
            }
    finally:
        if graph_exec.value:
            cuda.cuGraphExecDestroy(graph_exec)
        if graph.value:
            cuda.cuGraphDestroy(graph)
        cuda.cuEventDestroy_v2(ev_s)
        cuda.cuEventDestroy_v2(ev_e)
        cuda.cuStreamDestroy_v2(stream)
        for p in ptrs:
            cuda.cuMemFree_v2(p)


def sass_instructions(build_dir: Path) -> list[str]:
    with CompiledPipeline.from_build(build_dir, pins_path=os.environ.get("KDSL_TOOLCHAIN_PINS")) as pipe:
        cubin = next(iter(pipe.cubins.values()))
        out = subprocess.check_output(["cuobjdump", "--dump-sass", str(cubin)], text=True)
    insns = []
    for line in out.splitlines():
        m = re.match(r"\s*/\*[0-9a-fA-F]+\*/\s+(.*?)\s*;\s*/\*", line)
        if m:
            insns.append(m.group(1).strip())
    return insns


def check_within_fp16_budget(observed: bytes, reference: bytes, budgets: list[int]) -> dict:
    assert len(observed) == len(reference) == 2 * len(budgets)
    max_diff = 0
    max_budget = max(budgets) if budgets else 0
    nonzero_diffs = 0
    for col, budget in enumerate(budgets):
        obs_bits = struct.unpack_from("<H", observed, 2 * col)[0]
        ref_bits = struct.unpack_from("<H", reference, 2 * col)[0]
        u_obs = finite_units(obs_bits, "f16")
        u_ref = finite_units(ref_bits, "f16")
        assert u_obs is not None and u_ref is not None, f"Non-finite output at col {col}: obs={obs_bits:#x} ref={ref_bits:#x}"
        diff = abs(u_obs - u_ref)
        assert diff <= budget, f"Column {col} exceeded proved FP16 budget: diff={diff} > budget={budget} (units of 2^-24)"
        if diff > 0:
            nonzero_diffs += 1
        max_diff = max(max_diff, diff)
    return {
        "columns": len(budgets),
        "max_diff_fp16_units": max_diff,
        "max_proved_budget_fp16_units": max_budget,
        "nonzero_diff_columns": nonzero_diffs,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--k", type=int, default=1152)
    parser.add_argument("--columns", type=int, default=16)
    parser.add_argument("--coalesce", type=int, default=8)
    parser.add_argument("--coarsen", type=int, default=2)
    parser.add_argument("--compare-4096", action="store_true", help="Compare 7-pass serial vs 6-pass exact SASS & A100 latency on 4096x4096")
    parser.add_argument("--compile-only", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)

    shape = Shape(args.k, args.columns)
    t0 = time.monotonic()
    sess0, sess = compile_serial_7pass(shape, coalesce=args.coalesce, coarsen=args.coarsen)
    compile_s = time.monotonic() - t0
    sid = sess._program["stages"][0]["id"]
    emission = sess.mlir(stage=sid)
    recipe = sess.recipe()
    (args.output / "recipe_7pass.json").write_text(json.dumps(recipe, indent=2) + "\n")
    replayed = Session.replay(
        shape.serial_source().decode("utf-8"),
        shape.serial_contract(),
        recipe,
        device="a100-native-check",
    )
    assert replayed.mlir(stage=sid) == emission, "Replay emission mismatch"
    print(json.dumps({"event": "7pass-compiled-and-replayed", "K": shape.k, "N": shape.columns, "seconds": round(compile_s, 3), "stages": str(sess.stages())}), flush=True)
    if args.compile_only:
        return

    build_7 = args.output / "build_7pass"
    sess.build(build_7, argument_metadata="contract-facts")

    checks = []
    for seed in (19, 731):
        for vectors in (0, 1):
            caller = finite_caller(shape, seed, vectors=vectors)
            payloads = [bytes(caller["allocations"][i]["bytes"][: shape.sizes[i]]) for i in range(4)]
            init_out = bytes([0xA5] * shape.sizes[4])
            observed = run_on_gpu(build_7, shape, payloads, vectors, init_out)
            if vectors == 0:
                assert observed == init_out, "vectors=0 modified output buffer!"
                checks.append({"seed": seed, "vectors": 0, "passed": True, "untouched": True})
            else:
                oracle = serial_expected(shape, caller)
                ref_bytes = bytes(oracle["allocations"][4]["bytes"][: 2 * shape.columns])
                budgets = serial_output_budgets(shape, payloads)
                stats = check_within_fp16_budget(observed, ref_bytes, budgets)
                # Also verify bit-exact match with the 32-carry distributed oracle!
                dist_oracle = expected(shape, caller)
                dist_bytes = bytes(dist_oracle["allocations"][4]["bytes"][: 2 * shape.columns])
                assert observed == dist_bytes, "7-pass GPU output did not match 32-carry distributed oracle bit-for-bit!"
                checks.append({"seed": seed, "vectors": 1, "passed": True, "bit_exact_vs_32carry": True, **stats})
            print(json.dumps(checks[-1]), flush=True)

    summary = {"shape": [shape.k, shape.columns], "checks": checks}

    if args.compare_4096:
        s4096 = Shape(4096, 4096)
        _, sess7 = compile_serial_7pass(s4096, coalesce=8, coarsen=2)
        _, sess6 = compile_exact_6pass(s4096, coalesce=8, coarsen=2)
        b7 = args.output / "build_4096_7pass"
        b6 = args.output / "build_4096_6pass"
        sess7.build(b7, argument_metadata="contract-facts")
        sess6.build(b6, argument_metadata="contract-facts")
        sass7 = sass_instructions(b7)
        sass6 = sass_instructions(b6)
        print(json.dumps({"event": "sass-compare-4096", "sass_7pass": len(sass7), "sass_6pass": len(sass6), "extra_insns": len(sass7) - len(sass6), "identical_sass": sass7 == sass6}), flush=True)
        assert len(sass7) <= len(sass6), f"7-pass emitted {len(sass7) - len(sass6)} extra SASS instructions!"
        bench7 = benchmark_cuda_graph_us(b7, s4096)
        bench6 = benchmark_cuda_graph_us(b6, s4096)
        summary["compare_4096"] = {
            "sass_7pass": len(sass7),
            "sass_6pass": len(sass6),
            "extra_sass_insns": len(sass7) - len(sass6),
            "identical_sass": sass7 == sass6,
            "latency_7pass_us": bench7,
            "latency_6pass_us": bench6,
        }
        print(json.dumps({"event": "a100-4096-benchmark", **summary["compare_4096"]}), flush=True)

    (args.output / "result.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
