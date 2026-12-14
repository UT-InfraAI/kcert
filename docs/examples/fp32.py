"""Use shared passes for two-input FP32 addition via kcert.Session and kcert.launch."""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from kcert import Session
from kcert.launch import CompiledPipeline, prepare_launch_plan


def _run_native(manifest_path: Path, witness: dict, counts: list[int]) -> None:
    import ctypes
    from runtime.launch.launch_wrapper import CudaDeviceManager, check_cuda, cuda

    if cuda is None:
        raise RuntimeError("CUDA driver unavailable for --native execution")

    device = CudaDeviceManager(0)  # cuInit and a context on CUDA_VISIBLE_DEVICES' first GPU
    with CompiledPipeline.from_build(manifest_path) as pipeline:
        pipeline.load()
        for n in counts:
            caller = copy.deepcopy(witness)
            caller["arguments"][3]["integer"] = n
            ptrs: dict[int, int] = {}
            try:
                for alloc in caller["allocations"]:
                    aid = int(alloc["identity"])
                    raw = bytes(alloc["bytes"])
                    dptr = ctypes.c_uint64()
                    check_cuda(cuda.cuMemAlloc_v2(ctypes.byref(dptr), len(raw)), "cuMemAlloc")
                    ptrs[aid] = int(dptr.value)
                    buf = ctypes.create_string_buffer(raw)
                    check_cuda(cuda.cuMemcpyHtoD_v2(ptrs[aid], buf, len(raw)), "cuMemcpyHtoD")

                pipeline.launch(
                    buffers={0: ptrs[0], 1: ptrs[1], 2: ptrs[2]},
                    scalars={3: n},
                )
                check_cuda(cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            finally:
                for dptr in ptrs.values():
                    cuda.cuMemFree_v2(dptr)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("outputs/docs/fp32"))
    parser.add_argument("--target", default="a100@v0")
    parser.add_argument("--device", default="docs-a100-test")
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()

    package = ROOT / "bench/micro/pointwise_fp32_add"
    source = (package / "source.mlir").read_bytes()
    contract = json.loads((package / "contract.json").read_text(encoding="utf-8"))
    witness = json.loads((package / "witness.json").read_text(encoding="utf-8"))

    s0 = Session(source, contract, witness=witness, target=args.target, device=args.device)
    s1 = s0.lower("pointwise_add", "loop.parallelize", grid=2, block=8)
    s2 = s1.lower("pointwise_add", "loop.vectorize", width=4)

    emission = s2.emit_one("pointwise_add")
    recipe = s2.recipe()
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "candidate.mlir").write_bytes(emission)
    (args.output / "recipe.json").write_text(json.dumps(recipe, indent=2) + "\n", encoding="utf-8")

    replayed = Session.replay(source, contract, recipe, witness=witness, device=args.device)
    assert replayed.candidate_identity == s2.candidate_identity
    assert replayed.emit_one("pointwise_add") == emission

    counts = [0, 1, 3, 4, 5, 256]
    for n in counts:
        caller = copy.deepcopy(witness)
        caller["arguments"][3]["integer"] = n
        assert s2.execute(caller)["allocations"] == s0.execute(caller, original=True)["allocations"]

    build_receipt = s2.build(args.output / "build")
    launch_plan = prepare_launch_plan(build_receipt.manifest_path)

    if args.native:
        _run_native(build_receipt.manifest_path, witness, counts)

    print(
        json.dumps(
            {
                "example": "fp32",
                "target": args.target,
                "counts": counts,
                "generation": s2.generation,
                "public_relation": s2.summary()["public_relation"],
                "emission_sha256": hashlib.sha256(emission).hexdigest(),
                "launch_stages": len(launch_plan.stages),
                "native": args.native,
                "output": str(args.output),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
