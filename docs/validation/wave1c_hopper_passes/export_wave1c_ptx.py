#!/usr/bin/env python3
"""Export and compile all Wave 1C Hopper (sm_90a) kernels to PTX + CUBIN for GH200 execution.

Emits all 6 GH200 validation variants for a real multi-tile, multi-K FP16 GEMM shape
(default M=128, N=64, K=48: 3 K-tiles exercising 2-stage ping-pong wrap-around and
odd/even cluster multicast parity flips), validates PTX, and assembles sm_90a cubins
with ``ptxas -arch=sm_90a -O3 --fmad=false`` (asserting 0 errors and 0 warnings).
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from kcert.hopper import emit_hopper_wgmma
from runtime import profiles, toolchain
from runtime.backend import mlir_nvvm
from runtime.toolchain import PINS

GH200_VARIANTS = (
    "fp16-ss",
    "fp16-rs",
    "fp16-rs-f16acc",
    "pingpong-stmatrix",
    "multicast-2x2",
    "multicast-4x2",
)


def compile_hopper_emission(emitted: dict, out_dir: Path) -> dict:
    pins = json.loads(PINS.read_text(encoding="utf-8"))
    resolved = profiles.resolve_pins(pins, pins.get("profile", "a100@v0"))
    tools, _, _ = toolchain.backend_toolchain(
        resolved,
        lambda name: profiles.expected_tool_sha256(resolved, name),
        lambda tool: subprocess.run([str(tool), "--version"], check=True, capture_output=True, text=True).stdout,
        tools=("mlir_opt", "ptxas"),
    )
    mlir_opt, ptxas = tools["mlir_opt"], tools["ptxas"]
    pipeline = mlir_nvvm.lowering_pipeline("baseline", "h100@v0")
    env = dict(os.environ)
    env["PATH"] = str(ptxas.parent) + os.pathsep + env.get("PATH", "")

    variant = emitted["variant"]
    mlir_bytes = emitted["mlir"].encode("ascii")
    ptx_path = out_dir / f"{variant}.ptx"
    cubin_path = out_dir / f"{variant}.cubin"

    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        src_path = d / f"{variant}.mlir"
        nvvm_path = d / f"{variant}.nvvm.mlir"
        asm_path = d / f"{variant}.asm.mlir"
        src_path.write_bytes(mlir_bytes)

        subprocess.run(
            [str(mlir_opt), str(src_path), f"--pass-pipeline={pipeline}", "-o", str(nvvm_path)],
            check=True,
            capture_output=True,
            env=env,
        )
        mlir_nvvm.externalize_dynamic_shared_memory(nvvm_path)
        subprocess.run(
            [
                str(mlir_opt),
                str(nvvm_path),
                f"--gpu-module-to-binary=format=assembly toolkit={ptxas.parent.parent}",
                "-o",
                str(asm_path),
            ],
            check=True,
            capture_output=True,
            env=env,
        )
        ptx_bytes = mlir_nvvm.extract_ptx(asm_path.read_text(encoding="utf-8"))
        mlir_nvvm.validate_ptx(
            ptx_bytes,
            emitted["entry_point"],
            emitted["argument_abi"],
            profile="h100@v0",
            source=mlir_bytes,
        )
        ptx_path.write_bytes(ptx_bytes)
        proc = subprocess.run(
            [str(ptxas), "-arch=sm_90a", "-O3", "--fmad=false", "-o", str(cubin_path), str(ptx_path)],
            capture_output=True,
            text=True,
            check=True,
            env=env,
        )
        if proc.stderr.strip():
            raise RuntimeError(f"ptxas produced warnings for {variant}: {proc.stderr}")

    return {
        "variant": variant,
        "entry_point": emitted["entry_point"],
        "shape": emitted["shape"],
        "grid_dim": emitted["grid_dim"],
        "block_dim": emitted["block_dim"],
        "cluster_dim": emitted["cluster_dim"],
        "dynamic_smem_bytes": emitted["dynamic_smem_bytes"],
        "output_element": emitted["output_element"],
        "tensor_maps": emitted["tensor_maps"],
        "theorem": emitted["theorem"],
        "ptx": ptx_path.name,
        "cubin": cubin_path.name,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, required=True, help="Output directory for PTX/CUBIN artifacts")
    parser.add_argument("--m", type=int, default=128)
    parser.add_argument("--n", type=int, default=64)
    parser.add_argument("--k", type=int, default=48)
    args = parser.parse_args()

    args.out_dir.mkdir(parents=True, exist_ok=True)
    manifest = []
    for variant in GH200_VARIANTS:
        sym = "kcert_" + variant.replace("-", "_")
        emitted = emit_hopper_wgmma(variant, args.m, args.n, args.k, target="h100@v0", symbol=sym)
        entry = compile_hopper_emission(emitted, args.out_dir)
        manifest.append(entry)
        print(
            f"[EXPORTED] {variant:18s} grid={entry['grid_dim']} block={entry['block_dim']} "
            f"cluster={entry['cluster_dim']} smem={entry['dynamic_smem_bytes']} -> {entry['cubin']}"
        )
    (args.out_dir / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
