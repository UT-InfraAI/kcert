# Install the toolchain

This guide starts from a fresh clone on Linux x86_64.
It installs the proof tools, builds MLIR, and runs a compiler example.
An optional final check compiles and runs that example on an A100.

The installer keeps tools outside the repository.
You can use one installation from several clones or worktrees.
Choose its final path before installation. An installed opam switch contains absolute paths.

## Quick install with pip

Use this path to compile and launch kernels with your own LLVM 22.x and a CUDA 12.3 or later `ptxas`.
It needs no LLVM source build and no `sudo` for KCert itself.
The full installation (steps 1 to 7) is still required to rebuild the checker or write proofs.

1. Install LLVM and MLIR 22.x with the NVPTX target.
   For example, install the `llvm-22` and `mlir-22-tools` packages from [apt.llvm.org](https://apt.llvm.org/).
   KCert refuses other major versions because the printed MLIR syntax changes between them.
   To use a different build, set `KCERT_MLIR_OPT` and `KCERT_LLC` to its executables.
2. Install the Python package from a clone:

   ```sh
   git clone https://github.com/ut-infraai/kcert.git
   cd kcert
   python3 -m pip install -e .
   ```

   This installs NumPy and NVIDIA's `nvidia-cuda-nvcc-cu12>=12.3` wheel, which provides `ptxas` and libdevice.
   It also installs the `nvidia-cuda-cuobjdump` wheel, which provides `cuobjdump`.
   It also installs the `kcert` command.
   To use a system CUDA toolkit instead, set `CUDA_HOME`, or set `KCERT_PTXAS` and `KCERT_CUOBJDUMP`.
3. Provide the checker, the extracted `source_core` executable.
   Releases will ship it prebuilt; until then, build it with steps 4 and 6 below, or set `KCERT_SOURCE_CORE` to a `source_core` that someone else built.
4. Check the host:

   ```sh
   kcert doctor
   ```

   `kcert doctor` reports the checker, the pins file, and each backend tool with its path, origin, version, and sha256.
   It labels each tool `tested` or `untested`.
   It also reports the NVIDIA driver and the target profile of each GPU.
   It exits with status 1 when a required component is missing or unsupported, and its message names the fix.
   A missing GPU is a warning, because the host can still compile; `--require-gpu` makes it an error.
   Use `--json` for a machine-readable report.

`untested` means that these tool contents have not been tested.
By default KCert builds with such tools and records them in each receipt's `toolchain` section.
Set `KCERT_STRICT_TOOLCHAIN=1` to accept only the tested toolchain (the versions below and their recorded hashes), as benchmarks do.
The [toolchain policy](TRUST_BOUNDARY.md#toolchain-policy) explains what each label means.

## 1. Select the tools you need

| Work | Tools |
| --- | --- |
| Compile proofs and extract the OCaml compiler | GNU Make, Rocq, its standard library, Flocq, OCaml, Dune |
| Read source MLIR and run modeled examples | The proof tools, Python, `mlir-opt` |
| Build and run native A100 code | The above, MLIR with NVPTX support, CUDA `ptxas`, `cuobjdump`, libdevice, an NVIDIA driver, and an A100 |
| Compare against PyTorch or vLLM | The native tools and the separate packages used by that benchmark |

Dune builds Rocq during tool installation. The public extraction builder calls `ocamlc` or `ocamlopt` directly.
The modeled examples do not open a CUDA context.
The Python native wrapper uses the CUDA driver through `ctypes`.
The installer adds NumPy for native test clients. It does not install PyTorch, Triton, or vLLM.

These versions match the recorded environment:

| Component | Version |
| --- | --- |
| opam bootstrap executable | 2.6.0 |
| OCaml | 4.14.2 |
| Rocq core and runtime | 9.1.1 |
| Rocq standard library | 9.1.0 |
| Flocq (`coq-flocq`) | 4.2.2 |
| Dune | 3.23.1 |
| LLVM and MLIR | 22.1.8 |
| Python used for the fresh host check | 3.10.12 |
| NumPy | 1.26.4 |
| CUDA toolkit | 12.3 Update 1 |
| `ptxas` | 12.3.107 |
| NVIDIA driver used for the host check | 580.178.04 |

[toolchain_pins.json](toolchain_pins.json) records the compiler version checks and numerical settings.
A host activation script can replace it through `KCERT_TOOLCHAIN_PINS`; on a100-host the actual pins are outside the repository.
The pins record the tested `mlir-opt` and `ptxas` versions.
The backend hashes `mlir-opt`, `ptxas`, `cuobjdump`, and the CUDA libdevice.
A tool is `tested` when its hash matches the hashes in the pins file, or else the hashes recorded for the profile.
Untested tools are recorded in the receipt and accepted unless `KCERT_STRICT_TOOLCHAIN=1` is set.
[Target profiles](TARGET_PROFILES.md#toolchain-pins) describes the per-profile pins.
Changing an installation path does not change an instruction contract or a numerical policy.

## 2. Install system prerequisites

The tested host uses Ubuntu 22.04, GCC 11.4, GNU Make, CMake, and Ninja.
On a fresh Ubuntu host, an administrator can install the prerequisites:

```sh
sudo apt-get update
sudo apt-get install \
  build-essential git curl ca-certificates xz-utils unzip rsync \
  python3 python3-venv python3-pip cmake ninja-build \
  pkg-config libgmp-dev clang libzstd-dev zlib1g-dev bubblewrap
```

The project installer does not run `sudo` or change shell startup files.
Allow space for the LLVM source, object files, opam switch, and repository proof outputs.
Place these on a volume with sufficient free space.
Use `KCERT_JOBS` to limit concurrent compilation. The default is eight jobs.
LLVM compiles thousands of C++ source files. Allow tens of minutes for this stage.

## 3. Clone the repository

```sh
mkdir -p "$HOME/dev"
git clone https://github.com/ut-infraai/kcert.git "$HOME/dev/kcert"
cd "$HOME/dev/kcert"
git rev-parse HEAD
```

GitHub access to the repository is required.
Use your configured Git credential manager or SSH account when needed.

## 4. Install proof, parser, and Python tools

Set a path outside the clone, then run the installer:

```sh
export KCERT_TOOLCHAIN_ROOT="$HOME/.local/share/kcert-toolchains"
export KCERT_JOBS=8
bash scripts/install_toolchain.sh all
. "$KCERT_TOOLCHAIN_ROOT/activate"
```

The installer downloads the official opam executable and LLVM source release.
It checks each download against a fixed SHA-256 hash before use.
It creates a fresh opam root and a switch named `kcert` with OCaml 4.14.2.
It then installs these exact packages from opam:

```sh
opam install --switch=kcert \
  rocq-core.9.1.1 rocq-stdlib.9.1.0 coq-flocq.4.2.2 dune.3.23.1
```

The installer uses the [Rocq package repository](https://rocq-prover.org/docs/using-opam).
`rocq-prover.9.1.1` is not a package version in the recorded repository.
Use the explicit core and standard-library packages above.

The Makefile calls `coq_makefile`.
The installer supplies a two-line wrapper that runs `rocq makefile "$@"`.
This wrapper goes in the toolchain's `bin/` directory.

If bubblewrap is unavailable on a managed host, use the tested host setting:

```sh
KCERT_OPAM_NO_SANDBOX=1 bash scripts/install_toolchain.sh proof
```

This option disables opam's package-build sandbox for this installation.
It does not request administrator access.

You can run or resume each stage separately:

```sh
bash scripts/install_toolchain.sh proof
bash scripts/install_toolchain.sh llvm
bash scripts/install_toolchain.sh python
bash scripts/install_toolchain.sh configure
. "$KCERT_TOOLCHAIN_ROOT/activate"
```

The LLVM stage uses this configuration:

```sh
cmake -S "$KCERT_TOOLCHAIN_ROOT/src/llvm-project-22.1.8.src/llvm" \
  -B "$KCERT_TOOLCHAIN_ROOT/build/llvm" -G Ninja \
  -DCMAKE_BUILD_TYPE=Release -DLLVM_ENABLE_PROJECTS=mlir \
  '-DLLVM_TARGETS_TO_BUILD=Native;NVPTX' \
  -DLLVM_ENABLE_ASSERTIONS=ON -DMLIR_ENABLE_CUDA_RUNNER=OFF \
  -DCMAKE_INSTALL_PREFIX="$KCERT_TOOLCHAIN_ROOT/llvm"
cmake --build "$KCERT_TOOLCHAIN_ROOT/build/llvm" \
  --target mlir-opt llc --parallel "$KCERT_JOBS"
```

This follows the [MLIR source build instructions](https://mlir.llvm.org/getting_started/).
The installer copies the two static-build executables into `llvm/bin/`.
The NVPTX target is needed for GPU code generation.
The CUDA runner is unnecessary because this repository has its own launch wrapper.

## 5. Activate the environment and select local paths

Run this command in each new shell:

```sh
. "$KCERT_TOOLCHAIN_ROOT/activate"
```

If `KCERT_TOOLCHAIN_ROOT` is unset in a new shell, use the full path to `activate`.
For example:

```sh
. "$HOME/.local/share/kcert-toolchains/activate"
```

The activation file selects the opam switch and Python environment.
It puts the compatibility wrapper, LLVM tools, and CUDA tools on `PATH`.
It sets `TMPDIR` within the toolchain directory.
It also sets `KCERT_TOOLCHAIN_PINS` to a generated JSON file with local executable paths.
Source intake and the native MLIR backend read this setting when Python imports them.
The legacy native adapters and parser regression helpers use the same selection in `runtime/toolchain.py`.
Activate the environment before you start Python.

The generated file copies the tracked tool versions and numerical settings.
It changes only `paths.mlir_opt`, `paths.llc`, and `paths.ptxas`.
Thus, the clone can stay clean while several machines use different installation directories.
The source API still accepts an explicit `Session(..., pins=Path(...))` argument.
That argument takes priority for the session and its native build.

Receipts bind the selected pins file by hash.
If you change that file, start a new compiler session and create new receipts.

## 6. Build and run a modeled example

```sh
python3 scripts/check_toolchain.py
make -j8 proof
python3 src/extract/build_public.py
PYTHONPATH=. python3 docs/examples/quickstart.py
PYTHONPATH=. python3 docs/examples/fp32.py
```

The checker compiles a small proof that Flocq reports version 4.2.2.
It also checks Rocq, OCaml, Dune, MLIR, LLVM, and NVPTX availability.
Use `--proof-only` to check the proof installation before LLVM has finished building.

The build creates `outputs/public/source_core` from the cloned sources.
The examples check source admission, shared transformations, complete small results, and receipt replay.
The first build compiles the shared proof library and can take several minutes.
Read [Getting started](GETTING_STARTED.md) for a walkthrough of the integer example.

Run the broader proof and public API regression suite when needed:

```sh
make -j8 source-public-regression
```

This target includes many modeled execution cases and takes longer than the tutorial examples.

## 7. Add native A100 execution

The installer expects CUDA under `/usr/local/cuda-12.3`.
It does not install a driver or change an existing CUDA installation.
For a fresh GPU host, follow NVIDIA's [CUDA 12.3 Update 1 installation guide](https://docs.nvidia.com/cuda/archive/12.3.1/cuda-installation-guide-linux/index.html).
The required toolkit files include `bin/ptxas`, `bin/cuobjdump`, and `nvvm/libdevice/libdevice.10.bc`.
The driver must provide `libcuda.so.1` and access to the A100.

If CUDA is installed elsewhere, regenerate the local configuration:

```sh
KCERT_CUDA_ROOT=/path/to/cuda-12.3 bash scripts/install_toolchain.sh configure
. "$KCERT_TOOLCHAIN_ROOT/activate"
```

Check the tools and run two small native examples:

```sh
python3 scripts/check_toolchain.py --native
CUDA_VISIBLE_DEVICES=0 PYTHONPATH=. python3 docs/examples/quickstart.py \
  --native --output outputs/docs/increment-native
CUDA_VISIBLE_DEVICES=0 PYTHONPATH=. python3 docs/examples/fp32.py \
  --native --output outputs/docs/fp32-native
```

The checker reports the installed driver and GPU names.
The native examples test device access, MLIR lowering, PTX assembly, artifact inspection, launch, and output comparison.
These small tests establish that the setup works. They do not provide benchmark timing evidence.
The native compiler and hardware correspondence remain the explicit premises described in the [compiler contract](COMPILER_CONTRACT.md).

## Troubleshooting

| Symptom | Check |
| --- | --- |
| `rocq` or `coq_makefile` is missing | Source the generated `activate` file. Check its toolchain path. |
| An opam build cannot start its sandbox | Install bubblewrap, or use the explicit managed-host setting in step 4. |
| MLIR parser version differs from the pins | Check `KCERT_TOOLCHAIN_PINS` and the selected `mlir-opt --version`. |
| A tutorial tries an old `<home>/torque-v4-build` path | Activate the new environment before starting Python. |
| NVPTX code generation is unavailable | Rebuild LLVM with `Native;NVPTX`. A parser-only binary is insufficient. |
| A receipt rejects after configuration changes | Create a new source session and replay record with the new pins. |
| CUDA libdevice hash differs | Check that the selected CUDA installation matches the recorded Update 1 library. |
| `libcuda.so.1` cannot be loaded | Check the NVIDIA driver installation and device access. |

See [hosts/example/](hosts/example/) for a template host activation script and toolchain pins file.
Use [Validation and reproduction](REPRODUCTION_GUIDE.md) for wider checks after setup.
