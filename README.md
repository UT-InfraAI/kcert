# KCert

[![Paper](https://img.shields.io/badge/arXiv-2612.18795-b31b1b.svg)](https://arxiv.org/abs/2612.18795)
[![License: AGPL-3.0](https://img.shields.io/badge/License-AGPL--3.0-blue.svg)](LICENSE)
[![Rocq 9.1](https://img.shields.io/badge/Rocq-9.1-orange.svg)](src/)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-3776AB.svg)](pyproject.toml)
[![Targets](https://img.shields.io/badge/Targets-A100%20%C2%B7%20H100%20%C2%B7%20GH200-76B900.svg)](docs/guides/targets.md)

**KCert is a formally verified compiler for GPU kernels.**
Supply a kernel as source MLIR together with the preconditions its callers satisfy; KCert admits the source, applies Rocq-proved transformation passes, and emits a GPU kernel you can deterministically replay, compile to CUBIN, and launch.

For the formal design, refinement proofs, and evaluation, see our paper: [*KCert: A Verified Optimizing Compiler for GPU Kernels*](https://arxiv.org/abs/2612.18795).

- **End-to-end proved passes:** 97 formally proved MLIR-to-MLIR passes (plus direct proved `sm_80`/`sm_90a` emitters via `kcert.emitters` and `kcert.hopper`) covering loop parallelization, vectorization, fusion, L2 cache hints, sub-byte quantized decode, warp/CTA reductions, Ampere TF32/FP16/INT8/INT4/sparse/FP64 `mma.sync` + `cp.async`, and Hopper TMA + `wgmma` (`a100@v0` / `sm_80`, `h100@v0` / `sm_90a`).
- **Millisecond, solver-free verification:** Each pass is proved once in Rocq against a formal GPU execution model (memory safety, race-freedom, deadlock-freedom, termination, and refinement) and extracted to OCaml (`source_core`), validating candidate schedules symbolically in milliseconds without SMT solvers, compilation, or GPU runs.
- **Explicit numerical policies & small TCB:** Guarantees bitwise-exact refinement or proved end-to-end floating-point error bounds (Flocq + Lipschitz error composition across 11 operator families), with zero `Admitted` and zero custom axioms across `20,984` closed theorems.
- **Built for both humans and coding agents:** Immutable `kcert.Session` Python API with structured diagnostics so untrusted agents can search over verified passes — or extend the pass library with Rocq-checked proofs — without risking silent miscompilation ([examples/agents/](examples/agents/README.md), [examples/skills/](examples/skills/README.md)).

## Quickstart

### 1. Install

Install a prebuilt Linux wheel from [GitHub Releases](https://github.com/ut-infraai/kcert/releases) (includes the extracted `source_core` checker for all Python 3.10+ versions) or install from a local checkout:

```sh
# Linux x86_64 (A100 / H100):
pip install https://github.com/ut-infraai/kcert/releases/download/v0.1.0/kcert-0.1.0-py3-none-manylinux_2_35_x86_64.whl

# Linux aarch64 (GH200):
pip install https://github.com/ut-infraai/kcert/releases/download/v0.1.0/kcert-0.1.0-py3-none-manylinux_2_34_aarch64.whl

kcert doctor    # verify checker binary, toolchain pins, mlir-opt, and ptxas
```

See [Installation](docs/get-started/installation.md) for full prerequisites (LLVM/MLIR 22 and CUDA ≥ 12.3 for native GPU builds).

### 2. Optimize and replay a kernel

This snippet is self-contained and runs directly after `pip install` (no git clone required):

```python
from kcert import Session

MLIR = """
module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%a: memref<256xf32>, %b: memref<256xf32>, %out: memref<256xf32>, %n: index) {
    func.call @add(%a, %b, %out, %n) {kcert.stage = "add"}
      : (memref<256xf32>, memref<256xf32>, memref<256xf32>, index) -> ()
    return
  }
  func.func @add(%a: memref<256xf32>, %b: memref<256xf32>, %out: memref<256xf32>, %n: index) {
    %c0 = arith.constant 0 : index
    %c1 = arith.constant 1 : index
    scf.for %i = %c0 to %n step %c1 {
      %x = memref.load %a[%i] : memref<256xf32>
      %y = memref.load %b[%i] : memref<256xf32>
      %z = arith.addf %x, %y : f32
      memref.store %z, %out[%i] : memref<256xf32>
    }
    return
  }
}
"""

CONTRACT = {
    "schema": "kcert.program-contract/v1",
    "buffers": [
        {"argument": 0, "role": "input", "alignment": 4, "readable": True, "writable": False,
         "initialized": [{"start": ["view_offset", 0], "length": ["constant", 1024]}]},
        {"argument": 1, "role": "input", "alignment": 4, "readable": True, "writable": False,
         "initialized": [{"start": ["view_offset", 1], "length": ["constant", 1024]}]},
        {"argument": 2, "role": "output", "alignment": 4, "readable": False, "writable": True, "initialized": []},
    ],
    "scalars": [{"argument": 3, "lower": 0, "upper": 256}],
    "separations": [[0, 2], [1, 2]],
}

s = Session(MLIR, CONTRACT, target="a100@v0")
s = s.lower("add", "loop.parallelize", at=[2], integers=[65535, 256])
s = s.lower("add", "loop.vectorize", at=[9], integers=[4])

emitted = s.mlir()
recipe = s.recipe()
assert Session.replay(MLIR, CONTRACT, recipe).mlir() == emitted
```

From a cloned repository, you can also run the end-to-end tutorials (including optional `--native` GPU execution):

```sh
PYTHONPATH=. python3 docs/examples/quickstart.py
PYTHONPATH=. python3 docs/examples/fp32.py
```

## How it works

```text
source.mlir + contract.json
        │  pinned parsing and conversion
        ▼
decoded source  ──►  total admission  ──►  registered, proved passes
        │
        ▼
candidate + verified emission + replay recipe
        │  pinned MLIR / LLVM / NVVM / ptxas
        ▼
CUBIN + build receipt + native launch checks
```

- **Rocq (`src/`)** defines the semantics (IR, memory, GPU execution, numerics) and proves soundness for every admission rule, pass, and kernel emitter.
- **OCaml (`src/extract/`)**, extracted directly from Rocq into `source_core`, is the checker the compiler executes.
- **Python (`kcert/`, `runtime/`)** provides the immutable `kcert.Session` API, recipe replay, incremental build, and CUDA driver launch wrapper.
- **Target profiles** `a100@v0` (`sm_80`) and `h100@v0` (`sm_90a`, covering H100 and GH200) are defined in [runtime/target_profiles.json](runtime/target_profiles.json).

See [Architecture](docs/ARCHITECTURE.md) for the compiler layers and dependency direction.

## Trust boundary

The Rocq development declares **zero axioms** (`0` `Admitted`, `0` axiom declarations across the verified library). Numerical proofs use at most four standard axioms from the Rocq real numbers and Flocq. The remaining trusted computing base is explicit:

1. Named hardware premises about device instructions, instantiated per target profile ([Targets guide](docs/guides/targets.md)).
2. Correspondence between printed MLIR text and the formalized IR model.
3. External backend tools and hardware: `mlir-opt`, LLVM, `ptxas`, the CUDA driver, and the GPU.
4. Python glue: source intake, CUDA launch wrapper, native comparators, and certificate arithmetic.

See [Trust boundary](docs/concepts/trust-boundary.md) and [TRUST_BOUNDARY.md](docs/TRUST_BOUNDARY.md) for the full audit inventory and known gaps. Changes to protected TCB paths (`src/spec/`, `src/emit/`, `src/extract/public/`, `ci/`, `runtime/launch/`, `runtime/backend/`) are tracked by a SHA-256 manifest.

## Repository layout

| Path | Contents |
| --- | --- |
| [src/](src/) | Verified Rocq compiler & extracted OCaml checker: [spec/](src/spec/) (semantics & guarantees), [analyses/](src/analyses/), [emit/](src/emit/), [framework/](src/framework/), [domains/](src/domains/), [forms/](src/forms/) (proved passes), [core/](src/core/), [numerics/](src/numerics/), [extract/](src/extract/) (OCaml extraction), and [policies/](src/policies/) |
| [kcert/](kcert/) | Public `kcert.Session` API, CLI (`kcert doctor`), recipe replay, subgraph discovery, and build/launch wrappers |
| [runtime/](runtime/) | Backend toolchain resolution (`mlir-opt`, `ptxas`), CUDA driver launch glue, and target profiles |
| [bench/](bench/) | KernelBench (L1, L2, L3), quantization, and microbenchmark suites (`source.mlir`, `contract.json`, `pipeline.py`) |
| [examples/](examples/) | Runnable examples, LLM kernel-optimization harness ([examples/agents/](examples/agents/README.md)), and agent skills ([examples/skills/](examples/skills/README.md)) |
| [test/](test/) | Proof assumption checks, session/local/differential tests, negative gate tests, and GPU litmus probes |
| [ci/](ci/), [scripts/](scripts/) | Policy checks, assumption audit, hygiene checks, merge gate, wheel builder, and toolchain installer |
| [docs/](docs/) | Documentation site (`mkdocs serve`), pass catalogue, reference manuals, validation records, and benchmark results |

## Building from source & verification

To rebuild all Rocq proofs and the extracted `source_core` binary from source:

1. [Install the pinned toolchain](docs/get-started/installation.md) (Rocq 9.1, Flocq, OCaml, LLVM/MLIR 22, CUDA 12.3) and activate its environment.
2. Build the proofs and extract `source_core`:

   ```sh
   make proof
   python3 src/extract/build_public.py
   ```

3. Run the full verification gate (protected paths, proof build, assumption audit, extraction & hygiene checks):

   ```sh
   python3 -B scripts/merge_gate.py
   ```

See [Contributing](CONTRIBUTING.md) and [Reproduction guide](docs/REPRODUCTION_GUIDE.md) for contributor checks and hardware validation instructions.

## Documentation

Browse the documentation starting from [docs/index.md](docs/index.md) (or preview locally with `mkdocs serve` using [docs/requirements.txt](docs/requirements.txt)):

| Task | Documentation |
| --- | --- |
| Install KCert and run your first kernel | [Installation](docs/get-started/installation.md), [Quickstart](docs/get-started/quickstart.md) |
| Understand KCert's design, contracts, and proofs | [Design overview](docs/concepts/design.md), [Background](docs/concepts/background.md), [Caller contracts](docs/concepts/contracts.md) |
| Use the `kcert.Session` Python API | [Pipeline Session API](docs/reference/pipeline-session.md), [API stability](docs/API_STABILITY.md) |
| Browse all 96 verified passes | [Pass catalogue](docs/reference/passes.md), [Compiler reference](docs/COMPILER_REFERENCE.md) |
| Target A100, H100, and GH200 | [Targets guide](docs/guides/targets.md), [Target profiles](docs/TARGET_PROFILES.md) |
| Inspect live GPU benchmark results | [KernelBench results](docs/project/results.md), [Benchmarks index](bench/README.md) |
| Author a verified pass or admission rule | [Contributing](docs/project/contributing.md), [Form authoring guide](docs/FORM_AUTHORING_GUIDE.md) |

## Citation

If you use KCert in your research, please cite our paper ([arXiv:2612.18795](https://arxiv.org/abs/2612.18795)):

```bibtex
@misc{kcert2026,
  title         = {KCert: A Verified Optimizing Compiler for GPU Kernels},
  year          = {2026},
  eprint        = {2612.18795},
  archivePrefix = {arXiv},
  primaryClass  = {cs.PL},
  url           = {https://arxiv.org/abs/2612.18795}
}
```

## Contributing, Security & License

- Contributions: see [CONTRIBUTING.md](CONTRIBUTING.md).
- Security & soundness issues: see [SECURITY.md](SECURITY.md).
- License: GNU Affero General Public License v3.0 or later (`AGPL-3.0-or-later`). See [LICENSE](LICENSE).
