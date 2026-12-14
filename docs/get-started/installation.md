# Installation

Choose the path that matches what you want to do:

- **Use KCert or prototype Python rewrites / agent search (no Rocq/OCaml required):** install LLVM/MLIR 22 and a prebuilt KCert platform wheel (`x86_64` or `aarch64`) that bundles the compiled `source_core` checker.
- **Add new verified passes or independently re-verify proofs from source:** clone the repository and install the pinned Rocq, OCaml, and LLVM toolchain below.

## Quick install (prebuilt wheel)

1. Install LLVM/MLIR 22 (`mlir-opt` and `llc`, e.g. `mlir-22-tools` and `llvm-22` from `apt.llvm.org`).
2. Install the platform wheel from [GitHub Releases](https://github.com/ut-infraai/kcert/releases) (which bundles `kcert/_bin/source_core` and pulls CUDA `ptxas`/`libdevice` wheels on Linux):

   ```sh
   # Linux x86_64 (A100 / H100 hosts, glibc >= 2.35):
   pip install https://github.com/ut-infraai/kcert/releases/download/v0.1.0/kcert-0.1.0-py3-none-manylinux_2_35_x86_64.whl

   # Linux aarch64 (GH200 / Grace Hopper hosts, glibc >= 2.34):
   pip install https://github.com/ut-infraai/kcert/releases/download/v0.1.0/kcert-0.1.0-py3-none-manylinux_2_34_aarch64.whl

   # Optional: install LLM provider extras for examples/agents/
   # pip install "kcert[agents]"
   kcert doctor
   ```

`kcert doctor` checks `source_core` (preferring `KCERT_SOURCE_CORE`, then the wheel's `kcert/_bin/source_core`, then a source checkout's `outputs/public-native/source_core`), LLVM/MLIR 22, `ptxas`, and your GPU.

## Source & contributor installation (Linux)

The steps below install the full proof toolchain, build MLIR, build `source_core` from Rocq, and run the tutorial examples.
An optional last step adds native execution on an NVIDIA GPU.

## Choose an installation tier

You do not need a GPU for most work.
Select the tier that matches your work:

| Tier | You can | Tools |
| --- | --- | --- |
| **Proof-only** | Compile the Rocq proofs and extract the OCaml compiler | GNU Make, Rocq, its standard library, Flocq, OCaml, Dune |
| **Modeled** | Read source MLIR, apply passes, run modeled executions and replay records | The proof tools, Python, `mlir-opt` |
| **Native** | Build and launch candidates on a GPU and compare the outputs | The above, MLIR with NVPTX support, CUDA `ptxas`, `cuobjdump`, libdevice, an NVIDIA driver and a supported GPU |

The modeled tier does not open a CUDA context.
Comparisons against PyTorch or other libraries need the separate packages that each benchmark names.
The installer adds NumPy only. It does not install PyTorch, Triton or vLLM.

## Tested versions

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
| Python | 3.10.12 |
| NumPy | 1.26.4 |
| CUDA toolkit | 12.3 Update 1 (`ptxas` 12.3.107) |
| NVIDIA driver | 580.178.04 |

The file [`docs/toolchain_pins.json`](https://github.com/ut-infraai/kcert/blob/main/docs/toolchain_pins.json) (also bundled inside prebuilt wheels as `runtime/toolchain_pins.json`) records the tested tool versions and numerical settings.
By default (`policy: recorded`), the backend hashes and records whichever `mlir-opt` (22.x), `ptxas` (≥ 12.3), `cuobjdump`, and libdevice are installed, labeling them `tested` (exact pinned SHA-256) or `untested` (with a warning — for example, when `pip` installs a newer `nvidia-cuda-nvcc-cu12` wheel).
Set `KCERT_STRICT_TOOLCHAIN=1` (or pass `kcert doctor --strict`) to refuse any untested tool version.

## 1. Install system prerequisites

The tested host uses Ubuntu 22.04, GCC 11.4, GNU Make, CMake and Ninja.
On a fresh Ubuntu host, an administrator can install the prerequisites:

```sh
sudo apt-get update
sudo apt-get install \
  build-essential git curl ca-certificates xz-utils unzip rsync \
  python3 python3-venv python3-pip cmake ninja-build \
  pkg-config libgmp-dev clang libzstd-dev zlib1g-dev bubblewrap
```

The project installer does not run `sudo` and does not change shell startup files.

!!! warning "Disk space and time"
    The LLVM source, its object files, the opam switch and the proof outputs need a large amount of disk space.
    Put them on a volume with sufficient free space.
    LLVM compiles thousands of C++ files. Allow tens of minutes for this stage.

## 2. Clone the repository

```sh
git clone https://github.com/ut-infraai/kcert.git
cd kcert
```

## 3. Install the toolchain

The installer keeps all tools outside the repository.
You can use one installation from several clones or worktrees.
Choose the final path before you install, because an opam switch contains absolute paths.

```sh
export KCERT_TOOLCHAIN_ROOT="$HOME/.local/share/kcert-toolchains"
export KCERT_JOBS=8
bash scripts/install_toolchain.sh all
. "$KCERT_TOOLCHAIN_ROOT/activate"
```

`KCERT_JOBS` limits concurrent compilation. The default is eight jobs.

The installer does these steps:

1. It downloads the official opam executable and the LLVM source release, and checks each download against a fixed SHA-256 hash.
2. It creates a fresh opam root and a switch named `kcert` with OCaml 4.14.2.
3. It installs `rocq-core.9.1.1`, `rocq-stdlib.9.1.0`, `coq-flocq.4.2.2` and `dune.3.23.1` from opam.
4. It builds `mlir-opt` and `llc` from LLVM 22.1.8 with the `Native;NVPTX` targets.
5. It creates a Python environment with NumPy.
6. The `configure` stage writes a local pins file and an `activate` script.

You can run or resume each stage separately:

```sh
bash scripts/install_toolchain.sh proof
bash scripts/install_toolchain.sh llvm
bash scripts/install_toolchain.sh python
bash scripts/install_toolchain.sh configure
```

!!! note "CUDA and the `configure` stage"
    The `configure` stage records the SHA-256 hashes of `ptxas` and `cuobjdump`.
    Thus it needs the CUDA 12.3 toolkit files, also for the modeled tier.
    It does not need a GPU or a driver.
    Step 6 tells how to select a CUDA installation in a different location.

For the **proof-only** tier, run only the `proof` stage.
Then select the opam switch in each shell:

```sh
export OPAMROOT="$KCERT_TOOLCHAIN_ROOT/opam"
eval "$("$KCERT_TOOLCHAIN_ROOT/bin/opam" env --switch=kcert --set-switch --shell=sh)"
export PATH="$KCERT_TOOLCHAIN_ROOT/bin:$PATH"
```

??? note "Hosts without bubblewrap"
    If bubblewrap is not available, disable the opam package-build sandbox for this installation:

    ```sh
    KCERT_OPAM_NO_SANDBOX=1 bash scripts/install_toolchain.sh proof
    ```

    This option does not request administrator access.

## 4. Activate the environment

Run this command in each new shell, before you start Python:

```sh
. "$HOME/.local/share/kcert-toolchains/activate"
```

The activation script selects the opam switch and the Python environment.
It puts the LLVM and CUDA tools on `PATH`.
It also sets `KCERT_TOOLCHAIN_PINS` to a generated pins file that contains your local executable paths.
Thus your clone stays clean when several machines use different installation directories.

Replay records bind the selected pins file by hash.
If you change the pins file, start a new compiler session and make new records.

## 5. Build and run the modeled examples

```sh
python3 scripts/check_toolchain.py
make -j8 proof
python3 src/extract/build_public.py
PYTHONPATH=. python3 docs/examples/quickstart.py
PYTHONPATH=. python3 docs/examples/fp32.py
```

- `check_toolchain.py` checks Rocq, OCaml, Dune, Flocq, MLIR, LLVM and NVPTX.
  Use `--proof-only` to check the proof tools before LLVM is built.
- `make proof` compiles the proof library. The first build can take several minutes.
- `src/extract/build_public.py` builds the public compiler at `outputs/public/source_core`.
- The two examples check admission, shared passes, modeled results and replay.

For the broader proof and API regression suite, run:

```sh
make -j8 source-public-regression
```

## 6. Add native execution (optional)

The installer expects CUDA 12.3 Update 1 under `/usr/local/cuda-12.3`.
It does not install a driver and does not change an existing CUDA installation.
To install CUDA, use NVIDIA's [CUDA 12.3 Update 1 installation guide](https://docs.nvidia.com/cuda/archive/12.3.1/cuda-installation-guide-linux/index.html).
The toolkit must supply `bin/ptxas`, `bin/cuobjdump` and `nvvm/libdevice/libdevice.10.bc`.
The driver must supply `libcuda.so.1` and access to the GPU.

If CUDA is in a different location, regenerate the local configuration:

```sh
KCERT_CUDA_ROOT=/path/to/cuda-12.3 bash scripts/install_toolchain.sh configure
. "$KCERT_TOOLCHAIN_ROOT/activate"
```

Check the tools and run two native examples:

```sh
python3 scripts/check_toolchain.py --native
CUDA_VISIBLE_DEVICES=0 PYTHONPATH=. python3 docs/examples/quickstart.py \
  --native --output outputs/docs/increment-native
CUDA_VISIBLE_DEVICES=0 PYTHONPATH=. python3 docs/examples/fp32.py \
  --native --output outputs/docs/fp32-native
```

These examples test device access, MLIR lowering, PTX assembly, binary inspection, launch and output comparison.
They show that the setup works. They are not benchmark measurements.

The default target profile is `a100@v0` (`sm_80`).
For Hopper GPUs, read [Targets](../guides/targets.md).

## Troubleshooting

| Symptom | Check |
| --- | --- |
| `rocq` or `coq_makefile` is missing | Source the `activate` script. Check its toolchain path. |
| An opam build cannot start its sandbox | Install bubblewrap, or use `KCERT_OPAM_NO_SANDBOX=1`. |
| The MLIR parser version differs from the pins | Check `KCERT_TOOLCHAIN_PINS` and `mlir-opt --version`. |
| NVPTX code generation is not available | Rebuild LLVM with `Native;NVPTX`. A parser-only binary is not sufficient. |
| A replay record is rejected after a configuration change | Start a new compiler session and make a new record. |
| The CUDA libdevice hash differs | Make sure that the CUDA installation is 12.3 Update 1. |
| `libcuda.so.1` cannot be loaded | Check the NVIDIA driver installation and device access. |

## Next steps

- [Quickstart](quickstart.md): transform your first kernel.
- [Targets: A100, H100, GH200](../guides/targets.md): select a target profile.
- [Validation and reproduction](https://github.com/ut-infraai/kcert/blob/main/docs/REPRODUCTION_GUIDE.md): the full set of project checks.
