# Registered serial K-tiling increment for #252

The new `loop.tile_serial/v1` is an exact source-stage pass. Together with an
existing inner unroll hint and output-fold mapper it improves the original
irregular FP32 GEMM by **1.76–1.78x** over the previous registered plan. It does
not complete #252: the registered candidate remains **10.9–11.2x slower than
PyTorch**, and it has no cooperative shared copies or register output tile.

| Original-shape input seed | Previous registered plan | Registered tile32/unroll32 | Speedup | Actual PyTorch eager | Actual torch.compile |
| --- | ---: | ---: | ---: | ---: | ---: |
| 731 | 318.496765 ms | 181.031937 ms | 1.759x | 16.172031 ms | 16.467968 ms |
| 19 | 315.632629 ms | 177.435654 ms | 1.779x | 16.305153 ms | 16.369663 ms |

These are medians of seven complete resident device-event samples. Source and
candidate use A `[8205,2949]`, B `[2949,5921]`, and C `[8205,5921]` without
narrowing or changing the arithmetic tree. The actual pinned upstream Model
runs for both Torch baselines with TF32 disabled and `highest` FP32 precision.
Torch version is 2.13.0+cu130. Host timings, raw event samples and environment
are retained separately. Every one of **48,581,805 output bits**, every input
byte and every guard is checked before/after measurement; both actual Torch
variants also match the independent ordered-FMA oracle bitwise on each seed.
The pinned upstream allclose criterion is atol=rtol=1e-4, equal_nan=False.

## Source and compiler binding

The original source is unchanged from the #253 study:
`f5f18a859e9b1c42480c4fde5432f1d971aa604ec9f50688af631d2a654a1ae9`.
The source/contract/witness, pinned upstream/license and immutable generated
input/oracle data are reused as data. All proof objects, extraction, compiler
executables, replay checks, native artifacts and receipts were built in
a dedicated build workspace from main `5eb6e02684cdd72305125a3da680163d55df86b1`
plus this change. No old build receipt or proof object was reused.

Own compiler build identity:
`d85b9cd509dfb128b0bb7c2406288f22f502f3076906dc68f84db0d25315dac5`.
Own executable SHA256:
`a3387c75e1cef163417feeba581699f94f6216a8528e264468f38aad2bc6df5b`.

The new registered schedule is:

```python
compiler.apply(compiler.propose('loop.tile_serial', [5, 2, 0], integers=[32, 1]))
compiler.apply(compiler.propose('loop.unroll_hint', [5, 2, 0, 7, 0], integers=[32]))
compiler.apply(compiler.propose('loop.map_output_folds_tiled', [5],
    integers=[216, 128, 4], strings=['static_launch']))
```

The comparison plan uses the same mapper with an original K-loop unroll8 hint.
The new binary uses 30 registers, no shared/local memory or stack/spills; the
baseline uses 31 registers and likewise no shared/local memory or stack/spills.
The next staging work must reconstruct the separately measured 128x128 output,
32-element K, 256-thread shared/register prototype; that prototype remains
**experimental-unverified**.

## Exact reusable fragment

The selected typed loop is split into full ordered groups and a cleanup with
no extra arithmetic iterations. The actual callback is retained, including
its FMA or separate multiply/add operations, initialization and operand order.
A source-derived finite checker binds the normalized rewrite to the decoded
construction, bounds, freshness and candidate admission.

New generic `AdmittedReplacement`, `AdmittedLoopContext` and
`AdmittedReplacementPath` proofs lift this checked local replacement through
admitted prefixes and nested void output loops. They compare complete
executions with independent interpreter fuel, carry source-derived facts and
initialized-memory invariants through previous stores/iterations, and retain
exact complete caller memory. `certify_serial_tile_step` uses the original
contract/parameter list and `certify_forward_serial_step` to construct a genuine
`source_step`. No numerical foundation, new axiom or source-specific dispatch
is added. Selected carries may be floating; carried/conditional ancestors
currently refuse explicitly.

Validation includes both FMA and strict multiply/add consumers. Their sensitive
results differ (`000080a8` versus `00000000`), preventing silent arithmetic
contraction from passing the checks. Rocq positive/refusal tests cover nested
contexts, unsupported ancestors, wrong sites, widths/stride mismatch, changed
arithmetic and fresh-identity capture. The public executable passes **216
complete modeled callers**, independent fresh replay and subsequent mapping.
Cases include empty/partial rows, empty/short/tail K, negative zero and readonly
A/B aliases. Both consumers pass **16 native complete-memory cases** at
35x35x37, including exact physical allocations. Compute Sanitizer memcheck
reports **0 errors**. The full own-tree proof build, 12,389 strict and 10
integer-subgroup assumption checks (all closed), 454 exact reviewed numerical
dependency sets, extraction/admitted checks, layer check and protected manifest
check pass. Every GPU phase, including native inspection/verification,
uses a dedicated GPU under a timing lock file.

## Reproduction

Activate `<toolchain>/hosts/a100-host/activate`, use a writable
TMPDIR, and build this checkout's proof/extraction and sealed executable:

```bash
make -j4 proof
python3 extract/build_public.py --backend native --destination outputs/gemm-tiling/compiler
make serial-tile-regression
python3 test/serial_tile_source.py --executable outputs/gemm-tiling/compiler/public-native/source_core --output outputs/gemm-tiling/source-tests
CUDA_VISIBLE_DEVICES=1 <workspace>/multi-agent-8b/venv/bin/python test/serial_tile_native.py --executable outputs/gemm-tiling/compiler/public-native/source_core --output outputs/gemm-tiling/native-tests
KCERT_AUDIT_JOBS=4 python3 ci/check_assumptions.py
python3 ci/check_admitted.py
python3 ci/check_extraction.py
python3 ci/check_layers.py
python3 ci/check_protected_paths.py
```

`test/serial_tile_full.py` takes explicit `--package` and `--data` paths to the
#253 workload source/upstream package and its independently generated
`inputs.json`, input files, `oracle.json` and `ordered-fma-output.bin`. It checks
all supplied input/oracle hashes, preserves the exact source hash above, uses
this checkout's executable, reruns the actual pinned Torch Model and creates
fresh checked artifacts for both plans. The recorded runs use #253 seed731
and seed19 data from the peer worktree, read-only. A new machine can regenerate
these data with the #253 workload package before invoking this runner.

Compressed evidence and uncompressed/compressed SHA256 hashes are indexed in
[evidence/manifest.json](evidence/manifest.json). Full inputs and compiler/native
binaries are rebuilt rather than stored in Git. The main tiling issue remains
open for source-derived cooperative copy correspondence, precise scratch
initialization/read sets, publication and reuse barriers, private output-carry
fusion, arbitrary complete-interleaving refinement and a registered PyTorch win.
