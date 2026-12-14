# Validation and reproduction

This guide builds the public compiler and validates documented workflows.
Run commands from the repository root.
Use focused checks appropriate to changed semantics, interfaces, or examples.

## Environment

Follow [Install the toolchain](INSTALLATION.md) for a fresh Linux installation.
It gives prerequisites, exact package versions, LLVM build flags, Python setup, and smoke tests.
[toolchain_pins.json](toolchain_pins.json) records the compiler version checks and numerical settings.
See [hosts/example/](hosts/example/) for a template host activation script and local pins override.

Activate the environment from the repository root:

```sh
. <toolchain>/activate
python3 scripts/check_toolchain.py
```

The activation file selects the proof tools, Python environment, and local backend paths.
`KCERT_TOOLCHAIN_PINS` selects a generated pins file outside the repository.
The tracked historical paths stay available for older experiment records.
Native checks use the A100, CUDA 12.3 Update 1, and the recorded driver.
Library comparisons require their benchmark-specific Python environment.

For an authorized isolated validation copy, clone into another directory and use the same activation file.
Do not copy generated proof objects or extracted executables from a different source tree.
Build them from that clone before recording source and executable identities.

## Generic compiler checks

Build formal source passes, extraction, sealed APIs, and public regressions:

```sh
make source-pass-regression source-public-regression
```

The build creates `outputs/public/source_core`.
It checks source admission and current shared transformations through formal and public clients.
Specific new semantics can require additional Makefile regression targets.

Run the proof-policy checks after production proof changes:

```sh
python3 ci/check_assumptions.py
python3 ci/check_admitted.py
python3 ci/check_extraction.py
```

The strict audit requires closure without global axioms for its listed entries.
The assumption check reuses cached results for unchanged inputs; `--full` compiles every audit file, as described in the [GitHub workflow](GITHUB_WORKFLOW.md#audit-proof-assumptions).
The numerical audit separately requires exact reviewed mathematical dependency sets.
[Foundation policy](FLOATING_FOUNDATIONS.md) explains the scoped numerical dependencies.
Missing tools or failed checks mean the corresponding validation remains incomplete.

## Local and integrity checks

These checks require no GPU:

```sh
python3 -m unittest discover -s test/local -q
python3 docs/check_manual.py
python3 ci/check_protected_paths.py
python3 ci/freeze_core.py
```

Local tests cover host adapters, binding, policies, and receipt behavior.
The documentation checker validates local Markdown links and heading anchors, including inbound references from older guides.
The protected manifest detects changes to approved semantic paths.
The frozen snapshot checks exact development input membership and hashes.

## Documentation examples

With the built compiler and pinned parser available, run:

```sh
PYTHONPATH=. python3 docs/examples/quickstart.py
PYTHONPATH=. python3 docs/examples/fp32.py
```

The integer script checks three passes, counts zero through four, independent result bytes, rejection immutability, recipe replay, and launch planning.
The FP32 script checks six counts, shared mapping/vectorization, summary relation, recipe replay, and launch planning.
Generated files appear under `outputs/docs/`.

Run the documented native examples on the recorded A100:

```sh
PYTHONPATH=. python3 docs/examples/quickstart.py --native --output outputs/docs/increment-native
PYTHONPATH=. python3 docs/examples/fp32.py --native --output outputs/docs/fp32-native
```

They obtain the actual UUID before constructing the session.
The builder checks inspected and loaded resources.
The wrapper compares complete small observations under the applicable source-derived native policy.
For an exact source stage, `execute(compiler, receipt, caller, exact_bytes=True,
guard_bytes=16)` instead requires equality of every initialized byte, including
NaN payloads and zero signs. This stronger comparison also supports admitted
sources whose arithmetic output descriptor is unavailable. It retains caller
validation, replay and binary checks, complete modeled source/candidate equality,
and input and guard comparisons. Approximate numerical stages refuse this mode.
The [example index](examples/README.md) records documentation-check evidence.

## Rectangular mapping and row-scaling regressions

Build the shared nested mapping regressions:

```sh
make nested-mapping-baseline-regression
```

The regression suite checks integer row addition and FP32 row multiplication through the same registered pass.
The [pass guide](../src/forms/loop_rectangular/README.md) defines its exact fragment.

For the full 4096-by-4096 FP32 workload, see the benchmark packages under [bench/](../bench/README.md).
Each candidate uses a checked proposal, fresh receipt replay, and a verified native build.
Complete native comparisons include inputs, outputs, inactive rows, and allocation tails.

<a id="native-correctness"></a>

## Native correctness suites

Run applicable generic differential clients:

```sh
PYTHONPATH=. python3 test/differential/test_source_compiler.py
PYTHONPATH=. python3 test/differential/test_serial_floating.py
PYTHONPATH=. python3 test/differential/test_shared_buffers.py
```

For the current vector package:

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_relu/optimizations/vectorize/native_checks.py \
  --output outputs/vector-native
```

Its recorded suite checks integer increment and ReLU across 138 caller cases.
For FP32 binary arithmetic:

```sh
PYTHONPATH=. python3 bench/problems/pointwise_fp32_add/optimizations/baseline/native_checks.py \
  --output outputs/pointwise-fp32/native
```

Its recorded suite checks addition and multiplication through serial, parallel, and vector binaries across 64 caller cases.
Read each experiment report for exact checkpoint coverage and identities.
Finite cases supplement modeled proofs and retain external correspondence premises.

## Offline artifacts

The high-level `source_artifact.build` loads a function for actual limit inspection and requires CUDA.
Some experiment runners offer a separate artifacts-only path:

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_relu/optimizations/vectorize/native_checks.py \
  --artifacts-only --device DEVICE_UUID --output outputs/vector-offline
```

Replace `DEVICE_UUID` with a recorded `cuda-uuid:<hexadecimal-bytes>` identity.
This path checks accepted emission, replay, pinned lowering, and PTX/SASS inspection.
Actual caller correctness and loaded function limits require the hardware path.

## Performance reproduction

Use the [ReLU report](../bench/problems/kernelbench_relu/optimizations/vectorize/REPORT.md#reproduction) for exact study commands and revisions.
Use the [benchmark guide](BENCHMARK_GUIDE.md) to separate validation, setup, and measured scopes.
Keep raw samples, exact build receipts, caller identities, and comparator coverage.
A fresh source clone excludes large generated inputs and native artifacts.

## Full developer validation

With the complete toolchain and hardware available, run:

```sh
python3 ci/run_all_ci.py
```

The orchestration runs legacy and shared gates and writes `outputs/ci/ci_report.json`.
Check its actual stage list when reporting a milestone.
Run newly added focused regressions in addition to required milestone gates.
The status ledger records which checks each historical checkpoint completed.

## Baselines and study claims

A documentation change can leave protected semantic files and proof dependency policies unchanged.
Its frozen input snapshot still changes because documentation belongs to the recorded inputs.
After reviewing and validating authorized input changes, refresh that snapshot:

```sh
python3 ci/freeze_core.py --update
python3 ci/freeze_core.py
```

Update the protected manifest only when an authorized change actually affects its protected paths.
Inspect hash changes and rerun the applicable validations.
An updated hash records input identity; it supplies no semantic proof by itself.

## Interpret results

Report proof closure, public behavior, native comparison coverage, and performance separately.
Explicit theorem premises remain after proof checking succeeds.
Finite device comparisons establish evidence for recorded callers and binaries.
The [correctness chapter](SOURCE_REFINEMENT_MODEL.md) defines the guarantee and external boundary.

## Transpose baseline

Run `python3 test/compiler/test_transpose_source_api.py` and `python3 bench/problems/transpose_f32/run.py` after building the public compiler.
On the pinned A100 host, run `python3 bench/problems/transpose_f32/run.py --native`.
The [package guide](../bench/problems/transpose_f32/README.md) defines its exact-bit contract and current single-thread launch.

## Native OCaml compiler executable

The public compiler can use the pinned OCaml native code generator. Load the
pinned OPAM environment, then run these commands:

```sh
make proof
python3 src/extract/build_public.py --backend native
```

This command writes the sealed package and executables to
`outputs/public-native`. Private intermediate files use
`outputs/private-native`. The default build uses bytecode and retains
`outputs/public` and `outputs/private`. Both builds use the same extracted
Rocq definitions and the same public module interfaces.

Select the native executable when you create a Python session:

```python
from pathlib import Path
from kcert import Session

session = Session(
    source,
    contract,
    witness=witness,
    target="a100@v0",
    device=device,
    allowed_policies=("exact", "fp16-rounded-dot/v1"),
    executable=Path("outputs/public-native/source_core"),
)
```

Replay receipts bind the executable hash. Generate and replay a receipt with
the selected executable. A receipt from one backend rejects replay with the
other executable. The backend parity tests compare accepted descriptions,
emitted MLIR, source observations, source-bound output budgets, refusals, and
the sealed module boundary:

```sh
PYTHONPATH=test/compiler:. python3 -m unittest test_native_source_api -v
```
