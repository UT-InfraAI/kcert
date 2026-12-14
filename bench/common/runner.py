"""Unified KCert benchmark runner built on `kcert.Session` and `kcert.launch`."""
from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass, field
import json
from pathlib import Path
import statistics
import tempfile
from typing import Any, Callable, Mapping

from bench.common import target as bench_target
from kcert import Session
from kcert.launch import CompiledPipeline

_VALID_MODES = ("compile", "replay", "build", "bench")


@dataclass(frozen=True)
class BenchmarkResult:
    """Structured result emitted by `run_program`."""

    name: str
    target: str
    mode: str
    stage_count: int
    program_digest: str
    recipe_steps: int
    replay_verified: bool
    cubin_paths: tuple[str, ...] = ()
    latency_ms: float | None = None
    extra: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        payload = asdict(self)
        payload["cubin_paths"] = list(self.cubin_paths)
        return payload


def _unpack_program(
    program: Any,
    contract: dict[str, Any] | Path | str | None,
    name: str,
    allowed_policies: tuple[str, ...] | None,
) -> tuple[bytes | str | Path, dict[str, Any] | Path | str, str, tuple[str, ...]]:
    if hasattr(program, "mlir") and hasattr(program, "contract"):
        mlir_src = program.mlir
        prog_contract = program.contract if contract is None else contract
        prog_name = getattr(program, "name", name) or name
        if allowed_policies is None:
            policies = tuple(getattr(program, "allowed_policies", ("exact",)))
        else:
            policies = tuple(allowed_policies)
        return mlir_src, prog_contract, prog_name, policies
    if contract is None:
        raise ValueError("contract is required when program is MLIR text or a Path")
    return program, contract, name, tuple(allowed_policies or ("exact",))


def _measure_gpu_latency_ms(
    pipeline: CompiledPipeline,
    inputs: Mapping[str, Any],
    *,
    warmup: int,
    reps: int,
) -> float:
    import ctypes
    from runtime.launch.launch_wrapper import check_cuda, cuda

    if cuda is None:
        raise RuntimeError("CUDA driver unavailable for bench mode")
    cuda.cuEventCreate.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_uint]
    cuda.cuEventCreate.restype = ctypes.c_int
    cuda.cuEventRecord.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
    cuda.cuEventRecord.restype = ctypes.c_int
    cuda.cuEventSynchronize.argtypes = [ctypes.c_void_p]
    cuda.cuEventSynchronize.restype = ctypes.c_int
    cuda.cuEventElapsedTime.argtypes = [ctypes.POINTER(ctypes.c_float), ctypes.c_void_p, ctypes.c_void_p]
    cuda.cuEventElapsedTime.restype = ctypes.c_int
    cuda.cuEventDestroy_v2.argtypes = [ctypes.c_void_p]
    cuda.cuEventDestroy_v2.restype = ctypes.c_int
    buffers = dict(inputs.get("buffers", {}))
    scalars = dict(inputs.get("scalars", {}))
    prepared = pipeline.prepare(buffers, scalars)
    for _ in range(max(0, warmup)):
        prepared.launch()
    start = ctypes.c_void_p()
    stop = ctypes.c_void_p()
    check_cuda(cuda.cuEventCreate(ctypes.byref(start), 0), "create start event")
    check_cuda(cuda.cuEventCreate(ctypes.byref(stop), 0), "create stop event")
    samples: list[float] = []
    try:
        for _ in range(max(1, reps)):
            check_cuda(cuda.cuEventRecord(start, None), "record start event")
            prepared.launch()
            check_cuda(cuda.cuEventRecord(stop, None), "record stop event")
            check_cuda(cuda.cuEventSynchronize(stop), "synchronize stop event")
            elapsed = ctypes.c_float()
            check_cuda(cuda.cuEventElapsedTime(ctypes.byref(elapsed), start, stop), "elapsed time")
            samples.append(float(elapsed.value))
    finally:
        cuda.cuEventDestroy_v2(start)
        cuda.cuEventDestroy_v2(stop)
    return float(statistics.median(samples))


def _record_cubin_metadata(
    pipeline: CompiledPipeline,
    build_dir: Path | str | None,
    extra: dict[str, Any],
) -> tuple[str, ...]:
    extra["cubin_count"] = len(pipeline.cubins)
    extra["cubin_bytes"] = sum(p.stat().st_size for p in pipeline.cubins.values())
    if build_dir is None:
        return ()
    return tuple(str(p) for p in pipeline.cubins.values())


def run_program(
    program: Any,
    contract: dict[str, Any] | Path | str | None = None,
    *,
    name: str = "program",
    target: str | None = None,
    allowed_policies: tuple[str, ...] | None = None,
    witness: dict[str, Any] | Path | str | None = None,
    schedule: Callable[[Session], Session] | None = None,
    mode: str = "compile",
    build_dir: Path | str | None = None,
    executable: Path | str | None = None,
    pins: Path | str | None = None,
    inputs: Mapping[str, Any] | None = None,
    warmup: int = 3,
    reps: int = 10,
) -> BenchmarkResult:
    """Admit, optionally lower, replay, build, or benchmark a KCert program.

    In build and bench modes `extra["emission_assurance"]` maps each stage id to the label of the printer that
    produced it, so every published number can be traced to its verified emission."""
    if mode not in _VALID_MODES:
        raise ValueError(f"Unsupported runner mode {mode!r}; expected one of {_VALID_MODES}")
    if mode == "bench" and inputs is None:
        raise ValueError("runner mode 'bench' requires `inputs` (buffers/scalars) to measure GPU latency")

    mlir_src, prog_contract, prog_name, policies = _unpack_program(
        program, contract, name, allowed_policies
    )
    eff_target = target or bench_target.PROFILE
    sess_kwargs: dict[str, Any] = {
        "target": eff_target,
        "allowed_policies": policies,
    }
    if witness is not None:
        sess_kwargs["witness"] = witness
    if executable is not None:
        sess_kwargs["executable"] = executable
    if pins is not None:
        sess_kwargs["pins"] = pins

    session = Session(mlir_src, prog_contract, **sess_kwargs)
    if schedule is not None:
        session = schedule(session)

    recipe = session.recipe()
    replay_verified = False
    if mode in ("replay", "build", "bench"):
        replay_kwargs: dict[str, Any] = {}
        if witness is not None:
            replay_kwargs["witness"] = witness
        if executable is not None:
            replay_kwargs["executable"] = executable
        if pins is not None:
            replay_kwargs["pins"] = pins
        replayed = Session.replay(mlir_src, prog_contract, recipe, **replay_kwargs)
        if replayed.candidate_identity != session.candidate_identity:
            raise AssertionError("Session replay candidate_identity mismatch")
        if replayed.mlir() != session.mlir():
            raise AssertionError("Session replay MLIR mismatch")
        replay_verified = True

    cubin_paths: tuple[str, ...] = ()
    latency_ms: float | None = None
    extra: dict[str, Any] = {
        "problem_identity": session.problem_identity,
        "generation": session.generation,
        "stages": [st.id for st in session.stages()],
    }

    if mode in ("build", "bench"):
        tmp_ctx = tempfile.TemporaryDirectory() if build_dir is None else None
        out_dir = Path(tmp_ctx.name) if tmp_ctx is not None else Path(build_dir)
        try:
            receipt = session.build(out_dir, allow_serial=(mode == "build"))
            extra["emission_assurance"] = {rec["id"]: rec["emission_assurance"] for rec in receipt.stages}
            if build_dir is not None:
                extra["manifest_path"] = str(receipt.manifest_path)
            if mode == "bench":
                assert inputs is not None
                with bench_target.gpu_lock():
                    pipeline = CompiledPipeline.from_build(
                        receipt.manifest_path,
                        pins_path=pins,
                        compile_cubins=True,
                    )
                    cubin_paths = _record_cubin_metadata(pipeline, build_dir, extra)
                    try:
                        latency_ms = _measure_gpu_latency_ms(
                            pipeline, inputs, warmup=warmup, reps=reps
                        )
                    finally:
                        pipeline.close()
            else:
                pipeline = CompiledPipeline.from_build(
                    receipt.manifest_path,
                    pins_path=pins,
                    compile_cubins=True,
                )
                cubin_paths = _record_cubin_metadata(pipeline, build_dir, extra)
        finally:
            if tmp_ctx is not None:
                tmp_ctx.cleanup()

    return BenchmarkResult(
        name=prog_name,
        target=eff_target,
        mode=mode,
        stage_count=len(session.stages()),
        program_digest=session.candidate_identity,
        recipe_steps=len(recipe.get("steps", ())),
        replay_verified=replay_verified,
        cubin_paths=cubin_paths,
        latency_ms=latency_ms,
        extra=extra,
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mlir", type=Path, required=True, help="Path to kcert.program/v1 MLIR file")
    parser.add_argument("--contract", type=Path, required=True, help="Path to contract JSON file")
    parser.add_argument("--name", default=None, help="Benchmark name")
    parser.add_argument("--target", default=None, help="Target profile (default: bench.common.target.PROFILE)")
    parser.add_argument("--mode", choices=_VALID_MODES, default="compile")
    parser.add_argument("--build-dir", type=Path, default=None)
    parser.add_argument("--json", action="store_true", help="Emit JSON result")
    args = parser.parse_args(argv)
    if args.mode == "bench":
        parser.error("--mode bench requires programmatic `inputs` via bench.common.runner.run_program(..., mode='bench', inputs=...)")

    result = run_program(
        args.mlir,
        args.contract,
        name=args.name or args.mlir.stem,
        target=args.target,
        mode=args.mode,
        build_dir=args.build_dir,
    )
    if args.json:
        print(json.dumps(result.to_dict(), indent=2, sort_keys=True))
    else:
        print(
            f"{result.name} [{result.target}] mode={result.mode} "
            f"stages={result.stage_count} replay={result.replay_verified} "
            f"digest={result.program_digest[:12]}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
