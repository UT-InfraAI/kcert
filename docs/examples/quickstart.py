"""Execute the integer tutorial using kcert.Session and kcert.launch."""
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

from kcert import Rejected, Session
from kcert.launch import CompiledPipeline, prepare_launch_plan


def _run_native(manifest_path: Path, witness: dict, s0: Session, counts: list[int]) -> None:
    import ctypes
    from runtime.launch.launch_wrapper import CudaDeviceManager, check_cuda, cuda

    if cuda is None:
        raise RuntimeError("CUDA driver unavailable for --native execution")

    device = CudaDeviceManager(0)  # cuInit and a context on CUDA_VISIBLE_DEVICES' first GPU
    with CompiledPipeline.from_build(manifest_path) as pipeline:
        pipeline.load()
        for n in counts:
            caller = copy.deepcopy(witness)
            caller["arguments"][2]["integer"] = n
            expected = s0.execute(caller, original=True)["allocations"]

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
                    buffers={0: ptrs[0], 1: ptrs[1]},
                    scalars={2: n},
                )
                check_cuda(cuda.cuCtxSynchronize(), "cuCtxSynchronize")

                for exp_alloc in expected:
                    aid = int(exp_alloc["identity"])
                    raw_out = ctypes.create_string_buffer(len(exp_alloc["bytes"]))
                    check_cuda(cuda.cuMemcpyDtoH_v2(raw_out, ptrs[aid], len(exp_alloc["bytes"])), "cuMemcpyDtoH")
                    assert list(raw_out.raw) == exp_alloc["bytes"], f"GPU mismatch for alloc {aid} at n={n}"
            finally:
                for dptr in ptrs.values():
                    cuda.cuMemFree_v2(dptr)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("outputs/docs/increment"))
    parser.add_argument("--target", default="a100@v0")
    parser.add_argument("--device", default="docs-a100-test")
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()

    package = ROOT / "bench/micro/compiler_m2/increment"
    source = (package / "source.mlir").read_bytes()
    contract = json.loads((package / "contract.json").read_text(encoding="utf-8"))
    witness = json.loads((package / "witness.json").read_text(encoding="utf-8"))

    s0 = Session(source, contract, witness=witness, target=args.target, device=args.device)
    assert s0.validate_caller(witness)

    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "00-original.mlir").write_bytes(source)
    (args.output / "01-admitted.mlir").write_bytes(s0.emit_one("increment"))

    # Rejected passes leave the immutable Session completely untouched.
    try:
        s0.lower("increment", "integer.multiply.swap", at=[3, 1])
    except Rejected as error:
        assert error.code == "premise_missing", (error.code, str(error))
    else:
        raise AssertionError("an unproved pass was accepted")
    assert s0.generation == 0

    s1 = s0.lower("increment", "integer.add.swap", at=[3, 1])
    (args.output / "02-swap.mlir").write_bytes(s1.emit_one("increment"))

    s2 = s1.lower("increment", "loop.parallelize", at=[3], grid=2, block=8)
    (args.output / "03-parallel.mlir").write_bytes(s2.emit_one("increment"))

    s3 = s2.lower("increment", "loop.vectorize", at=[10], width=4)
    emission = s3.emit_one("increment")
    recipe = s3.recipe()
    (args.output / "04-vector.mlir").write_bytes(emission)
    (args.output / "recipe.json").write_text(json.dumps(recipe, indent=2) + "\n", encoding="utf-8")

    assert s3.generation == 3
    replayed = Session.replay(source, contract, recipe, witness=witness, device=args.device)
    assert replayed.candidate_identity == s3.candidate_identity
    assert replayed.emit_one("increment") == emission

    counts = list(range(5))
    for n in counts:
        caller = copy.deepcopy(witness)
        caller["arguments"][2]["integer"] = n
        observed = s3.execute(caller)
        assert observed["allocations"] == s0.execute(caller, original=True)["allocations"]
        output = next(item["bytes"] for item in observed["allocations"] if item["identity"] == 1)
        expected = list(caller["allocations"][1]["bytes"])
        values = (1, 0x80000000, 0x80000001, 0)
        for i in range(n):
            expected[4 * i : 4 * i + 4] = values[i].to_bytes(4, "little")
        assert output == expected

    build_receipt = s3.build(args.output / "build")
    launch_plan = prepare_launch_plan(build_receipt.manifest_path)

    if args.native:
        _run_native(build_receipt.manifest_path, witness, s0, counts)

    print(
        json.dumps(
            {
                "example": "increment",
                "target": args.target,
                "counts": counts,
                "generation": s3.generation,
                "candidate_identity": s3.candidate_identity,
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
