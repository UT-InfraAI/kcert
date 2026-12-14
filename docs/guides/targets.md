# Targets: A100, H100, GH200

A target profile names one GPU target of the compiler: its backend recipe, its resource limits and the device premises that its proofs rely on.
This guide explains how to select a profile, what each profile contains, and how the toolchain is pinned.

## Available profiles

| Profile | Architecture | Devices | Status |
| --- | --- | --- | --- |
| `a100@v0` (default) | `sm_80` | NVIDIA A100 (compute capability 8.0) | Builds and runs natively |
| `h100@v0` | `sm_90a` | NVIDIA H100 and GH200 (compute capability 9.0) | Builds and runs natively on Hopper; builds compile-only elsewhere |

The device check of a profile requires the compute capability and a device name that contains the listed substring.
For `h100@v0`, the name must contain `H100` or `H200`, so a GH200 node runs `h100@v0` kernels.
An A100 is refused for `h100@v0`, and a Hopper GPU is refused for `a100@v0`.

## Select a profile

`Session(...)` defaults to `target="h100@v0"`; pass `target="a100@v0"` to target Ampere A100.
An unknown profile id is refused with `unknown_target_profile`.

| Interface | How to select |
| --- | --- |
| Python | `Session(..., target="h100@v0")` or `Session(..., target="a100@v0")` |
| CLI check | `python3 -m kcert.cli doctor --profile h100@v0` (or `kcert doctor --profile h100@v0`) |
| Environment | `KCERT_PROFILE=h100@v0` (used by benchmark harnesses and `runtime/profiles.py`) |
| Wire protocol | `{"operation": ..., "profile": "h100@v0", ...}` |

`session.registry()["profiles"]` (and the worker's `{"operation": "profiles"}` request) lists the admitted profiles, with their launch limits, resource limits and device premises.

Every session summary and recipe records `"target"`.
Two profiles never share a `problem_identity`.

## What a profile contains

The Python runtime reads each profile from
[runtime/target_profiles.json](https://github.com/ut-infraai/kcert/blob/main/runtime/target_profiles.json).
The Rocq development has a matching instance under
[spec/profiles/](https://github.com/ut-infraai/kcert/tree/main/src/spec/profiles).

| Field | `a100@v0` | `h100@v0` |
| --- | --- | --- |
| `sm_target` | `sm_80` | `sm_90a` |
| PTX version | 8.0 | 8.0 |
| Shared memory per SM | 167,936 B | 233,472 B |
| Opt-in shared memory per block | 166,912 B | 232,448 B |
| Static shared memory | 49,152 B | 49,152 B |
| Registers | 255 per thread, 65,536 per block | 255 per thread, 65,536 per block |
| Threads per block | 1,024 | 1,024 |
| Resident warps and blocks per SM | 64 and 32 | 64 and 32 |
| Grid | 2^31-1 x 65,535 x 65,535 | 2^31-1 x 65,535 x 65,535 |
| CUDA toolkit | 12.3 (`ptxas` 12.3.107) | 12.3 (`ptxas` 12.3.107) |

The checked limits come from the extracted target, not from the JSON file.
A test compares the two.

### Capabilities

`h100@v0` declares the A100 capabilities that apply, such as `dp4a`, the readonly cache and TF32 `mma.sync` m16n8k8.
It also declares Hopper capabilities: `wgmma`, TMA bulk tensor copies, `mbarrier` and thread-block clusters.

`h100@v0` does not declare the FP16 MMA capability, because the FP16 MMA output budget is stated for the A100 envelope only.

### Device premises

NVIDIA documents no accuracy bound for some instructions, such as TF32 `mma.sync`.
For these, a profile states a **device premise**: a named hypothesis about the instruction's behavior.
The proofs take each premise as an explicit hypothesis, and the project tests it on the device with probe programs.

Examples of `h100@v0` premises:

| Premise | What it states |
| --- | --- |
| `h100_mma_tf32_numerical_conformance` | A TF32 `mma.sync` error envelope for zero or normal operands |
| `h100_wgmma_tf32_documented_conformance` | A TF32 `wgmma` error envelope for zero or normal operands |
| `h100_fp32_approx_instructions_conformance` | `ex2`, `rcp` and `lg2.approx.f32` results lie in their documented permitted sets |
| `h100_tma_bulk_store_conformance` | Ordering and clipping of TMA bulk tensor stores |
| `h100_grid_barrier_conformance` | A cooperative grid barrier behaves as the collective machine model |

!!! warning "Subnormal TF32 operands"
    On both A100 and H100, a subnormal TF32 operand multiplied by a large partner can exceed the envelope.
    The TF32 premises therefore exclude subnormal operands.
    Guarded kernels check the operand class in the kernel and fall back to the exact source chain.
    Guard-free kernels take "no operand word is subnormal" as a caller precondition.

Each premise has a status, its evidence and, where it applies, a switch that removes it from emission.
The [trust boundary](../concepts/trust-boundary.md) explains how premises fit into the end-to-end claim.
[Numerical correctness](../concepts/numerics.md) explains the envelopes.

## Toolchain pins

A pins file fixes the native toolchain: versions, paths, compiler flags and, optionally, tool hashes.
The default file is
[docs/toolchain_pins.json](https://github.com/ut-infraai/kcert/blob/main/docs/toolchain_pins.json).
Set `KCERT_TOOLCHAIN_PINS` to use another file.

A pins file can serve one profile, or several through a `profiles` section:

```json
{
  "tools": {"llvm_mlir": "22.1.8", "cuda_driver": "580.178.04"},
  "flags": {"fp_contract": "off", "flush_to_zero": false, "fast_math": false},
  "paths": {"mlir_opt": "/opt/kcert/llvm/bin/mlir-opt"},
  "sha256": {"mlir_opt": "<sha256>"},
  "profiles": {
    "a100@v0": {"sm_target": "sm_80", "tools": {"ptxas": "12.3.107"},
                "paths": {"ptxas": "/opt/cuda-12.3/bin/ptxas"},
                "sha256": {"ptxas": "<sha256>", "cuobjdump": "<sha256>"}}
  }
}
```

The backend hashes `mlir-opt`, `ptxas`, `cuobjdump` and the CUDA libdevice.
A tool passes when its hash equals the pins entry.
If the pins have no entry, the hash must be one that `target_profiles.json` records.
Otherwise the build is refused.
`scripts/install_toolchain.sh` writes a `sha256` section for the tools it installs.

Launchers also compare the device driver with the `cuda_driver` value of the receipt's pins.
Each host therefore pins its own driver.

Check a host's native toolchain with:

```sh
python3 scripts/check_toolchain.py --native
```

## Running on a Hopper host

The proof toolchain is not necessary on the GPU host.
A typical setup builds the compiler on a build machine and runs it on the GPU host:

1. On the build machine, build the proofs and both compiler backends:
   `make proof`, `python3 src/extract/build_public.py --backend native` and `python3 src/extract/build_public.py`.
2. Copy a snapshot of the repository, the built compilers in `outputs/`, the pinned LLVM/MLIR and CUDA 12.3 tools, and a pins file for that host.
3. On the GPU host, set `KCERT_PROFILE=h100@v0` and `KCERT_TOOLCHAIN_PINS`, then check the tools with
   `python3 scripts/check_toolchain.py --native --runner`.

With `KCERT_PROFILE` set, the existing native suites open their sessions under `h100@v0` without changes.
Record the repository commit, compiler hashes, `ptxas --version`, driver and GPU UUID with every result.

### Compile-only builds

A host without a Hopper GPU can still build `h100@v0` kernels.
[`kcert/build.py`](https://github.com/ut-infraai/kcert/blob/main/kcert/build.py) (`Session.build()`) runs every backend step without a device: replay, lowering, the PTX check, `ptxas -arch=sm_90a`, the cubin check and the resource checks.
Its receipts have a separate schema, which no launcher accepts.

## Current limitations

- `h100@v0` reuses the CUDA 12.3 toolkit; a profile that needs a newer `ptxas` would add its own pins entry.
- The opt-in shared memory limits of `h100@v0` are not yet checked on the device.
- The register allocation check does not model the split of the register file into four sub-partitions.
- Some benchmark harness defaults and recorded evidence still name the A100.
  Set `KCERT_PROFILE` and `KCERT_BENCH_DEVICE` to select another device.

## Further reading

- [Installation](../get-started/installation.md)
- [Tensor cores and GEMM](tensor-cores.md): `mma.sync` and `wgmma` routes.
- Maintainer reference: [target profiles](https://github.com/ut-infraai/kcert/blob/main/docs/TARGET_PROFILES.md).
