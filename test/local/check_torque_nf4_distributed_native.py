"""Public registered Torque NF4 serial-to-distributed 6-pass lowering, replay, SASS check, and A100 verification."""
from __future__ import annotations

import argparse
import ctypes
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

from bench.quant.torque_nf4.reference import (
    finite_caller,
    output_bytes,
    serial_output_budgets,
    serial_output_bytes,
)
from bench.quant.torque_nf4.suite import Shape
from kcert import Session
from kcert.launch import CompiledPipeline
from runtime.numerics.dot_contract import finite_units

EXE = Path(os.environ.get("KCERT_SOURCE_CORE", ROOT / "outputs/public-native/source_core")).resolve()


def serial_fold_sites(sess: Session) -> list[int]:
    st = sess._program["stages"][0]
    fn = sess._program["symbols"][st["symbol"]]
    ops = fn["body"]["operations"]
    outer_site, outer = next((i, op) for i, op in enumerate(ops) if op["name"] == "scf.for")
    row_site, row = next((i, op) for i, op in enumerate(outer["regions"][0]["operations"]) if op["name"] == "scf.for")
    fold_site, _ = next((i, op) for i, op in enumerate(row["regions"][0]["operations"]) if op["name"] == "scf.for")
    return [outer_site, row_site, fold_site]


def distribution_params_from_emitted(emitted: str, row_site: int, fold_site: int) -> tuple[list[int], int, int]:
    lines = emitted.splitlines()
    bb_start = next(i for i, l in enumerate(lines) if "^bb0(" in l)
    outer_line = next(i for i, l in enumerate(lines[bb_start + 1 :], bb_start + 1) if '"scf.for"' in l)
    outer_site = outer_line - (bb_start + 1)
    tile_line = next(i for i, l in enumerate(lines) if '"scf.for"' in l and l.count("%v") > 20)
    body = lines[tile_line + 2 : tile_line + 12]
    m_gr = re.search(r'"arith\.addi"\(%v(\d+), %v\d+\)', body[6])
    m_sh = re.search(r'"arith\.andi"\(%v(\d+), %v\d+\)', body[7])
    assert m_gr and m_sh, "Failed to locate capture operands in:\n" + "\n".join(body)
    return [outer_site, row_site, fold_site], int(m_gr.group(1)), int(m_sh.group(1))


def compile_serial_6pass(
    shape: Shape,
    *,
    coalesce: int = 8,
    coarsen: int = 2,
    scoped_fuse: bool = True,
    constant_lookup: bool = True,
    device: str = "a100-nf4-native-check",
) -> tuple[Session, Session]:
    sess0 = Session(
        shape.serial_source().decode("utf-8"),
        shape.serial_contract(),
        target="a100@v0",
        allowed_policies=("fp32-reassociated-fma/v1", "exact"),
        device=device,
        executable=EXE,
    )
    sid = sess0._program["stages"][0]["id"]
    sites = serial_fold_sites(sess0)
    s = sess0.lower(
        sid,
        "floating.reassociate_fma_carries",
        at=sites,
        integers=[32],
        policy="fp32-reassociated-fma/v1",
    )
    dist_sites, group_op, shift_op = distribution_params_from_emitted(
        s.emit_one(sid, argument_metadata="none").decode("utf-8"), sites[1], sites[2]
    )
    s = s.lower(sid, "loop.distribute_carries", at=dist_sites, integers=[1, shape.columns, group_op, shift_op])
    if coalesce != 1:
        s = s.lower(sid, "gpu.coalesce_workgroups", at=[], integers=[coalesce])
    if coarsen != 1:
        s = s.lower(sid, "gpu.coarsen_participants", at=[], integers=[coarsen])
    if scoped_fuse:
        s = s.lower(sid, "loop.fuse_current_readonly_members", at=[])
    if constant_lookup:
        s = s.lower(sid, "memory.constant_lookup", at=[])
    return sess0, s


def compile_exact_2pass(
    shape: Shape,
    *,
    device: str = "a100-nf4-native-check",
) -> tuple[Session, Session]:
    sess0 = Session(
        shape.source().decode("utf-8"),
        shape.contract(),
        target="a100@v0",
        allowed_policies=("exact",),
        device=device,
        executable=EXE,
    )
    sid = sess0._program["stages"][0]["id"]
    st = sess0._program["stages"][0]
    fn = sess0._program["symbols"][st["symbol"]]
    outer_site = next(i for i, op in enumerate(fn["body"]["operations"]) if op["name"] == "scf.for")
    s = sess0.lower(sid, "loop.map_output_folds", at=[outer_site], integers=[128, 32])
    s = s.lower(sid, "memory.constant_lookup", at=[])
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


def run_on_gpu(build_dir: Path, payloads: list[bytes], vectors: int, init_output: bytes) -> bytes:
    cuda, check_cuda = _init_cuda()
    ptrs = [_alloc_htod(cuda, check_cuda, p) for p in payloads]
    out_ptr = _alloc_htod(cuda, check_cuda, init_output)
    try:
        with CompiledPipeline.from_build(build_dir, pins_path=os.environ.get("KDSL_TOOLCHAIN_PINS")) as pipe:
            pipe.launch({0: ptrs[0], 1: ptrs[1], 2: ptrs[2], 3: out_ptr}, scalars={4: vectors})
            check_cuda(cuda.cuCtxSynchronize(), "cuCtxSynchronize")
        return _dtoh(cuda, check_cuda, out_ptr, len(init_output))
    finally:
        for p in ptrs + [out_ptr]:
            cuda.cuMemFree_v2(p)


def benchmark_cuda_graph_us(build_dir: Path, shape: Shape, *, graph_launches: int = 64, samples: int = 17) -> dict:
    cuda, check_cuda = _init_cuda()
    ptrs = [_alloc_htod(cuda, check_cuda, bytes(shape.sizes[i])) for i in range(4)]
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
            prepared = pipe.prepare({0: ptrs[0], 1: ptrs[1], 2: ptrs[2], 3: ptrs[3]}, scalars={4: 1})
            for _ in range(16):
                prepared.launch(stream=stream.value)
            check_cuda(cuda.cuStreamSynchronize(stream), "warmup sync")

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
                times_us.append(elapsed_ms.value * 1000.0 / graph_launches)
            return {
                "median_us": round(statistics.median(times_us), 3),
                "min_us": round(min(times_us), 3),
                "max_us": round(max(times_us), 3),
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


def check_within_fp32_budget(observed: bytes, reference: bytes, budgets: list[int]) -> dict:
    assert len(observed) == len(reference) == 4 * len(budgets)
    max_diff = 0
    max_budget = max(budgets) if budgets else 0
    nonzero_diffs = 0
    for col, budget in enumerate(budgets):
        obs_bits = struct.unpack_from("<I", observed, 4 * col)[0]
        ref_bits = struct.unpack_from("<I", reference, 4 * col)[0]
        u_obs = finite_units(obs_bits, "f32")
        u_ref = finite_units(ref_bits, "f32")
        assert u_obs is not None and u_ref is not None, f"Non-finite output at col {col}"
        diff = abs(u_obs - u_ref)
        assert diff <= budget, f"Column {col} exceeded proved FP32 budget: diff={diff} > budget={budget}"
        if diff > 0:
            nonzero_diffs += 1
        max_diff = max(max_diff, diff)
    return {
        "columns": len(budgets),
        "max_diff_fp32_units": max_diff,
        "max_proved_budget_fp32_units": max_budget,
        "nonzero_diff_columns": nonzero_diffs,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--k", type=int, default=1088)
    parser.add_argument("--columns", type=int, default=16)
    parser.add_argument("--compare-4096", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)

    shape = Shape(args.k, args.columns)
    t0 = time.monotonic()
    sess0, sess = compile_serial_6pass(shape)
    compile_s = time.monotonic() - t0
    sid = sess._program["stages"][0]["id"]
    recipe = sess.recipe()
    replayed = Session.replay(
        shape.serial_source().decode("utf-8"),
        shape.serial_contract(),
        recipe,
        device="a100-nf4-native-check",
        executable=EXE,
    )
    assert replayed.candidate_identity == sess.candidate_identity
    build_dir = args.output / f"build_{args.k}x{args.columns}"
    sess.build(build_dir)

    caller = finite_caller(shape, seed=731)
    payloads = [bytes(item["bytes"][: shape.sizes[i]]) for i, item in enumerate(caller["allocations"][:3])]
    init_out = bytes([0xA5] * shape.sizes[3])
    got = run_on_gpu(build_dir, payloads, 1, init_out)
    ref_serial = serial_output_bytes(shape, *payloads)
    ref_32 = output_bytes(shape, *payloads)
    budgets = serial_output_budgets(shape, *payloads)
    budget_report = check_within_fp32_budget(got, ref_serial, budgets)
    result = {
        "shape": [args.k, args.columns],
        "compile_s": round(compile_s, 3),
        "public_relation": sess.summary()["public_relation"],
        "bit_exact_vs_32carry": got == ref_32,
        "serial_budget_check": budget_report,
    }

    if args.compare_4096:
        s4096 = Shape(4096, 4096)
        _, ser_s = compile_serial_6pass(s4096)
        _, ex_s = compile_exact_2pass(s4096)
        ser_dir = args.output / "build_4096_serial_6pass"
        ex_dir = args.output / "build_4096_exact_2pass"
        ser_s.build(ser_dir)
        ex_s.build(ex_dir)
        ser_sass = sass_instructions(ser_dir)
        ex_sass = sass_instructions(ex_dir)
        ser_lat = benchmark_cuda_graph_us(ser_dir, s4096)
        ex_lat = benchmark_cuda_graph_us(ex_dir, s4096)
        result["compare_4096"] = {
            "serial_6pass_sass_count": len(ser_sass),
            "exact_2pass_sass_count": len(ex_sass),
            "serial_6pass_latency": ser_lat,
            "exact_2pass_latency": ex_lat,
        }

    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
