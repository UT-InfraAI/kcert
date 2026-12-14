# KCert Documentation

This directory is the single source of truth for KCert's user documentation site (built with MkDocs from [mkdocs.yml](../mkdocs.yml)) and its technical specifications, pass catalogues, validation records, and live benchmark results.

Run `mkdocs serve` (requirements in [requirements.txt](requirements.txt)) from the repository root to preview the documentation site locally.

## Documentation Site

| Section | Entry Points |
| --- | --- |
| **Overview** | [Home](index.md), [Why verified kernels](why.md) |
| **Get Started** | [Installation](get-started/installation.md), [Quickstart](get-started/quickstart.md), [Your first FP32 kernel](get-started/fp32.md), [Bring your own kernel](get-started/your-kernel.md) |
| **Concepts** | [Background](concepts/background.md), [Caller contracts](concepts/contracts.md), [Admission and refinement](concepts/admission.md), [Numerical correctness](concepts/numerics.md), [GPU execution model](concepts/execution-model.md), [Trust boundary](concepts/trust-boundary.md) |
| **Guides** | [Loops, folds and reductions](guides/loops-and-folds.md), [Low precision (FP16, INT4)](guides/low-precision.md), [Math functions](guides/math-functions.md), [Tensor cores and GEMM](guides/tensor-cores.md), [Pass pipelines](guides/pipelines.md), [Targets: A100, H100, GH200](guides/targets.md), [Benchmarking methodology](guides/benchmarking.md) |
| **Reference** | [Python API and CLI](reference/api.md), [Pipeline Session API](reference/pipeline-session.md), [Pass catalogue](reference/passes.md), [Supported features and limits](reference/support.md), [Glossary](reference/glossary.md) |
| **Project** | [KernelBench results](project/results.md), [Contributing and citing](project/contributing.md) |

## Benchmark Results & Artifacts

- [Live benchmark results index](results/README.md): hardware specs, verification invariants, Quantization (`13/13`) & Micro (`3/3`) summary, and raw JSON links.
  - [A100 L1 & L2](results/a100_l1_l2.md)
  - [A100 L3](results/a100_l3.md)
  - [GH200 L1 & L2](results/gh200_l1_l2.md)
  - [GH200 L3](results/gh200_l3.md)
- [KernelBench results summary](KERNELBENCH_RESULTS.md)

## Subdirectories

| Directory | Contents |
| --- | --- |
| [results/](results/README.md) | Live A100 & GH200 benchmark summaries and scrubbed JSON records |
| [examples/](examples/README.md) | Runnable Python tutorial scripts (`quickstart.py`, `fp32.py`) |
| [passes/](passes/README.md) | Per-pass specifications, rewrite contracts, and proof references |
| [validation/](validation/) | Hardware premise probes, PTX validation records, and edge-operand audits |
| [hosts/example/](hosts/example/) | Example host activation and toolchain pin templates |

## Core Technical Reference Manuals

### Architecture, Contracts & Verification
- [Architecture](ARCHITECTURE.md): layers, dependency direction, and proof ownership.
- [API stability](API_STABILITY.md): `kcert.session/v1` public surface, schema versions, and deprecation rules.
- [Trust boundary](TRUST_BOUNDARY.md): what is proved, checked, and assumed, with known gaps.
- [Compiler contract](COMPILER_CONTRACT.md): public guarantees, obligations, and evidence boundaries.
- [Target profiles](TARGET_PROFILES.md): `a100@v0` and `h100@v0` device premises, limits, and toolchain pins ([toolchain_pins.json](toolchain_pins.json)).
- [Compiler reference](COMPILER_REFERENCE.md): accepted MLIR syntax, Python methods, CLI, and limits.
- [Verified pass catalogue](VERIFIED_PASSES.md): before/after programs and proof responsibilities.
- [Model references](MODEL_REFERENCE.md): index of formal machine, memory, execution, and IR theorem guides.
- [Source admission](SOURCE_ADMISSION_MODEL.md), [source refinement](SOURCE_REFINEMENT_MODEL.md), [caller contracts](INPUT_CONTRACT_MODEL.md), and [source workflow](SOURCE_COMPILER_WORKFLOW.md).

### Numerics & Device Envelopes
- [Floating-point architecture](FLOATING_POINT_ARCHITECTURE.md), [numerical foundations](FLOATING_FOUNDATIONS.md), [NaN contract](FLOATING_NAN_CONTRACT.md), and [numerical budget recipes](NUMERICAL_BUDGET_RECIPES.md).
- Device envelopes: [A100 MMA](A100_MMA_NUMERICAL_ENVELOPE.md), [A100 TF32 MMA](A100_TF32_MMA_NUMERICAL_ENVELOPE.md), [A100 FP32-accumulator MMA](A100_FP32_MMA_NUMERICAL_ENVELOPE_PROPOSAL.md), and [Hopper TF32 `wgmma`](H100_WGMMA_TF32_ENVELOPE.md).
- Arithmetic guides: [FP16 guide](FP16_PUBLIC_GUIDE.md), [FP16 FMA](FP16_FMA_GUIDE.md), [FP32 guides](FP32_POINTWISE_GUIDE.md), [hardware FP32 approximations](FP32_HW_APPROX_GUIDE.md), [exact INT4 FMA](EXACT_INT4_FMA.md), and [paired INT4 decode](PAIRED_INT4_DECODE.md).

### Workflows & Conventions
- [Installation](INSTALLATION.md) and [validation and reproduction](REPRODUCTION_GUIDE.md).
- [Form authoring guide](FORM_AUTHORING_GUIDE.md): how a verified pass constructs its Rocq certificate.
- [Benchmark guide](BENCHMARK_GUIDE.md) and [experimental benchmarking](EXPERIMENTAL_BENCHMARKING.md).
- [GitHub workflow](GITHUB_WORKFLOW.md) and [merge gate cache](MERGE_GATE_CACHE.md).
- [Documentation style](DOCUMENTATION_STYLE.md) and [protected manifest](protected_manifest.json).
- [Formal verification report (LaTeX)](FORMAL_VERIFICATION_REPORT.tex): academic report checkpoint.
