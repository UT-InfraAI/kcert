# KCert

KCert is a verified compiler for GPU kernels.
You give it a kernel as source MLIR and a contract that describes its permitted callers.
KCert admits the source, applies transformation passes that have machine-checked proofs, and produces a fast candidate kernel.
Rocq proofs show that each accepted candidate preserves the modeled behavior of the source for every permitted caller, not only for the inputs that you tested.

## How it works

```text
source.mlir + contract.json + witness.json
        │  pinned parsing and conversion
        ▼
decoded source  ──►  total admission  ──►  registered, proved passes
        │
        ▼
candidate + exact emission + replay record
        │  pinned MLIR / LLVM / NVVM / ptxas
        ▼
binary + resource receipt + native checks
```

- **Rocq** gives the semantics of the IR, memory, GPU execution and numerics, and the proofs for each admission rule and pass.
- **OCaml**, extracted from the Rocq development, is the checker that the compiler runs.
- **Python** clients do source intake, replay, build and launch.
- **Pinned native tools** (MLIR, LLVM, CUDA `ptxas`) build the binary.

## What you get

For each accepted candidate, KCert gives you:

| Output | What it tells you |
| --- | --- |
| A proved candidate | The transformed kernel refines the source for every caller that the contract permits |
| Exact emission | The MLIR text that the checker accepted, with a content identity |
| A replay record | Enough data to rebuild the same candidate from the unchanged source and check its identity |
| A binary and resource receipt | The lowering recipe, tool hashes, binary bytes, ABI, launch and resource inspection |
| Native checks | Finite comparisons of the binary against the source on real devices, with their coverage |

Numerical changes are explicit.
Each result states whether its outputs are bit-exact or inside a proved error bound.
[Numerical correctness](concepts/numerics.md) explains the labels.

## Results

KCert kernels are measured on KernelBench at the original problem shapes, against both eager PyTorch and warmed `torch.compile`.

- **A100 Level 1:** 94 wins and 6 parity results out of 100 problems.
- **A100 Level 2:** 80 wins and 20 parity results out of 100 problems.
- **GH200 and Level 3:** recorded in an evaluation matrix of devices, PyTorch modes and TF32 settings.

A win is above 1.0× in every seed and timing scope; parity is at least 0.95×.
[KernelBench results](project/results.md) explains the rules and links to the full records.

## Where to start

| Your goal | Start here |
| --- | --- |
| Learn what a verified kernel guarantees, and how this differs from testing against a tolerance | [Why verified kernels](why.md) |
| Install the toolchain and transform your first kernel in about ten minutes | [Installation](get-started/installation.md), [Quickstart](get-started/quickstart.md) |
| Understand KCert's formal GPU model, refinement, numerics and trust boundary | [Design overview](concepts/design.md), [Background](concepts/background.md), [Trust boundary](concepts/trust-boundary.md) |
| Optimize loops, reductions, low-precision arithmetic, math functions and tensor-core kernels | [Guides](guides/loops-and-folds.md), [Bring your own kernel](get-started/your-kernel.md) |
| Look up the Python API, the CLI, every verified pass and the supported features | [API](reference/api.md), [Passes](reference/passes.md), [Support](reference/support.md) |
| Add an admission rule or a proved pass, or cite the project | [Contributing and citing](project/contributing.md) |

## License

KCert is licensed under the GNU Affero General Public License, version 3 or (at your option) any later version (`AGPL-3.0-or-later`).
See [LICENSE](https://github.com/ut-infraai/kcert/blob/main/LICENSE).
