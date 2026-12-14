# KernelBench FP32 row cumulative sum

This study tracks [issue #270](https://github.com/ut-infraai/kcert/issues/270) in wave 3 of [campaign #264](https://github.com/ut-infraai/kcert/issues/264).

The pinned upstream model computes `torch.cumsum(x, dim=1)` on FP32 input `[32768, 32768]`. Its input and output are 4 GiB each.

[problem.json](problem.json) records:
- the source, evaluator and MIT-license identities;
- the pinned criterion: `torch.allclose(atol=rtol=1e-4)`, with `equal_nan=False`.

## Source and numerical contract

[source.mlir](source.mlir) is ordinary rank-one MLIR. It has a row loop over `[0, %rows)` and a carried column loop over the constant row pitch, with this body:

- load `input[row*C + column]`;
- add it to the FP32 carry;
- store the partial to `output[row*C + column]`.

The carry starts at `-0.0`, the FP32 additive identity, so finite first-column values preserve their bits, including both zero signs. Signaling NaNs may be quieted by the addition.

The trace is a strict FP32 inclusive scan in increasing column order: one rounded `arith.addf` per element, with no fast-math and no reassociation. The upstream operator does not specify a CUDA scan tree. Finite comparison with the actual PyTorch model is separate from the KDSL source-refinement proof.

On the original shape and uniform `[0,1)` inputs, the strict scan differs from eager PyTorch by at most about 0.19, while the criterion admits about `1e-4 * 16384`. A parallel scan would change the order and would need a source-bound numerical policy (#243). Nothing here uses one.

[workload.py](workload.py) generates any capacity with the same structure and contract. The small checked capacity is `3 x 5`. The [contract](contract.json) states:
- `%rows` is between 0 and capacity;
- the input is fully initialized and readonly;
- the output is writable, uninitialized and separated from the input.

The [witness](witness.json) uses zero active rows, only to establish satisfiability.

## Files

| File | Purpose |
| --- | --- |
| `workload.py` | Source/contract/witness generator, small callers, independent NumPy ordered-scan oracle |
| `schedule.py` | Registered serial and exact staged row-scan plans |
| `run.py` | Modeled checks of every initialized byte on 126 small callers, fresh replay, optional native checks |
| `replay.py` | Fresh-process reconstruction from source and replay record |
| `manual.py` | Explicitly unverified staged-scan MLIR prototypes (`experimental-unverified`) |
| `experiment.py` | Original-shape on-device generation, independent oracle, complete validation, matched timing |
| `sanitize.py` | Small native prototype callers for Compute Sanitizer |
| `evidence/` | Retained small records: raw timings, receipts, manual candidate, sanitizer summaries |

## Reproduce

Activate the toolchain and build the proof dependencies and both public compilers from this checkout. See the [reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md).

```sh
python3 bench/problems/kernelbench_cumsum/run.py --output outputs/cumsum-270/model
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_cumsum/run.py --native --output outputs/cumsum-270/native
CUDA_VISIBLE_DEVICES=1 <torch-python> bench/problems/kernelbench_cumsum/experiment.py \
  --output outputs/cumsum-270/full --label seed20261024 --prototypes p8k2,p4k4,p8k4 --repetitions 20 --rounds 3
```

Every native phase takes `/tmp/kcert-gpu.lock`. The full-shape experiment:
- generates the input on the device from per-chunk seeds, and never writes it to disk;
- computes the strict oracle on the host with NumPy, streamed in row chunks;
- needs about 24 GB of device memory.

For the prototype sanitizer runs, prefix `sanitize.py --shape 37x256 --prototypes p8k2,p8k4,r8k4` with `compute-sanitizer --tool memcheck|racecheck|synccheck --target-processes all --launch-timeout 0 --error-exitcode 99`.

The results section below states which gates have completed, the measured results and the capability gap.

## Historical results before #298

**Historical status: blocked on a shared capability.**
- The strict source is admitted.
- The registered serial schedule is validated bitwise at the original shape.
- No registered pass can map the row scan.
- An explicitly unverified staged MLIR prototype, with the same strict addition order, beats the faster PyTorch baseline by about 5% in matched scopes.

A verified version needs the passes described in capability [#280](https://github.com/ut-infraai/kcert/issues/280) and row-scan-staging. The key piece was collective admission for barriers repeated inside a uniform loop. At this historical checkpoint the optimization target was not met by a registered schedule; the later registered checkpoint is recorded below.

### Immutable workload and criterion

- KDV starting revision: `33cab978`. KernelBench revision: `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`, level 1 problem 89.
- Source SHA-256: `24eea19436dc41aa36ae3364b422d784c4f20175903f894e06beeb9cff15c02d`. Evaluator SHA-256: `b42ce1268ec64ee7274db307ab98945c1e868792b54689554014b28c41787ee6`.
- Input: FP32 `[32768, 32768]` `torch.rand`. Output: the same shape. The scan runs along dimension 1.
- Criterion: `torch.allclose(atol=rtol=1e-4, equal_nan=False)` against the actual model.
- Source trace: strict left-to-right FP32 addition from a `-0.0` carry.

### Compiler checkpoint

- Built this worktree's proof closure, extraction and both public compilers from source: build `c7864214498d5bff40fb3758bf2fa18d7c562bdc85df219b91e0945d7ca55b05`, native executable `966c9164e4842c9aa908acbfa1d1db678bf6b1f03969950e68c2fe343df77908`.
- `region.typed-serial` admits the source.
- `loop.parallelize`, `loop.map_rectangular`, `loop.map_output_folds`, `loop.map_output_folds_tiled` and `loop.output-group` each refuse the row loop `[4]` with `unproved-premise` (reproducer, result).
- The derived native observation is `unsupported-arithmetic-observation/v1`.

### Modeled and small native checks

`run.py` checks 126 complete small callers:
- shapes `3x5`, `2x1` and `1x7`;
- active rows 0, 1, all but one, and all;
- 14 value families: uniform, mixed signs, both zero signs, alternating zero signs, subnormals, subnormal cancellation, overflow, infinities, opposite infinities, NaN, cancellation, mixed magnitudes and absorption.

Original and candidate modeled execution match the independent NumPy oracle on every initialized input, output and guard byte. Fresh replay passes.

Native execution of the registered serial schedule is exact byte-for-byte for every caller that produces no NaN: 116 of the 126 (record). NaN-producing callers stay model-only. Native FADD returns the canonical NaN, and without a source-derived arithmetic descriptor the native wrapper permits only exact bytes. The descriptor is part of the request.

### Original-shape results

The serial anchor:
- runs the registered schedule (one thread, 18 registers) on the original shape in 66.6 s;
- produces output bitwise equal to the independent host NumPy strict-order oracle;
- passes the same check at 0 and 77 active rows;
- leaves all input bytes, the input guard, inactive outputs and the output guard unchanged.

This is a correctness anchor only.

Measurement setup:
- Each prototype is a literal MLIR edit of this anchor. It is built through `ManualExperiment` and the pinned NVVM backend, with status `experimental-unverified`.
- The selected one, `p8k2`, uses 8 rows per 32-thread workgroup, 64-column tiles, three barriers per tile, and loads for the next tile before the scan. See manual.py and the literal candidate.
- It is timed against the actual pinned model, eager and warmed `torch.compile(fullgraph=True)`, on the same resident input.
- There are 3 rounds × 20 randomized interleaved samples per operation, with 5 warmups per round. Device events wrap one call.

| Operation | seed 20261024 median (ms) | stdev | seed 731 median (ms) | stdev |
| --- | ---: | ---: | ---: | ---: |
| Manual staged + prefetch `p8k2` (unverified) | **5.4830** | 0.046 | **5.4774** | 0.057 |
| Manual staged + prefetch `p4k4` (unverified) | 5.5014 | 0.018 | 5.4963 | 0.019 |
| Manual staged + prefetch `p8k4` (unverified) | 5.5439 | 0.025 | 5.5470 | 0.025 |
| Actual eager PyTorch | 9.5365 | 0.065 | 9.5519 | 0.060 |
| Actual warmed `torch.compile` | 5.7795 | 0.104 | 5.7600 | 0.061 |

`p8k2` is 1.054× and 1.052× faster than compiled PyTorch, and 1.74× faster than eager. Standalone `torch.compile` with no interleaving measured 5.67–5.74 ms, which still leaves `p8k2` 3–4% ahead. Every prototype output:
- is bitwise the strict oracle (and the registered serial output) at full shape, at 0 rows and at 77 rows;
- meets the pinned criterion against eager PyTorch (max abs difference 0.173 and 0.178);
- leaves every input byte, the guard and the inactive bytes unchanged.

PyTorch's own outputs differ from the strict order in about 99.9% of words, and eager and compile differ by up to 0.076. Raw records: seed 20261024 and seed 731. Earlier screens, including non-prefetched and wider variants, are in screen and screen 2.

Screening findings:
- Without prefetch, the best staged variant measures 5.69 ms, slower than or tied with compile.
- Wider tiles or more rows per workgroup raise register pressure and lose.
- Thread-per-row mappings, the shape that step 1 of the request would produce alone, measure 16.0–37.7 ms as hand CUDA.

Compute Sanitizer (memcheck, racecheck, synccheck) reports 0 errors and 0 hazards on 36 small prototype callers. These cover partial row groups, 0, 1, half and all rows, and NaN, infinity, subnormal and overflow values.

Device and software:
- A100 80GB PCIe GPU 1 (`GPU-REDACTED`), driver 580.178.04, torch 2.11.0+cu128.
- KDSL backend: CUDA 12.3, `--fmad=false`, no FTZ and no fast math.

### Registered staged schedule (#280)

The `staged_p8k2` plan applies the registered pass `loop.stage_row_scans` at site 4 with 8 rows per workgroup and 2 chunks per tile. The pass:
- accepts only the canonical serial row scan over flat FP32 views with a checked contract and whole tiles;
- builds the staged candidate: prefetched loads, a copy, scan and copy-out phase per tile, three barriers repeated inside the tile loop, and a scan loop bounded by the tile width for owner lanes and by zero otherwise;
- returns an exact execution step. Its phase certificate and caller-memory refinement (`staged_refines` in `forms/row_scan_stage/StagedStage.v`) are closed with 0 axioms.

Gates:
- the local test covers the refusals: malformed parameters, partial tiles, reapplication and other sources;
- every case family passes modeled checks for both plans (`run.py --plan staged|staged_p8k2`); native checks use exact bytes, and active NaN-producing cases remain model-only while the arithmetic observation descriptor is unsupported;
- the full-shape run does fresh-process replay, then a receipt-bound build: 72 registers, 2080 static shared bytes, no local memory.

Original shape, one run of 3 rounds × 12 interleaved samples (device-event medians):

| Operation | median (ms) | stdev |
| --- | ---: | ---: |
| Registered `staged_p8k2` | **5.5035** | 0.056 |
| Manual `p8k2` (unverified) | 5.5045 | 0.060 |
| Actual eager PyTorch | 9.3814 | 0.072 |
| Actual warmed `torch.compile` | 5.7979 | 0.158 |

The registered schedule:
- is 1.053× faster than compiled PyTorch and 1.70× faster than eager;
- matches the manual prototype;
- is bitwise the strict ordered FP32 scan at full shape, at 0 rows and at 77 rows;
- meets the pinned criterion against eager (max abs difference 0.173);
- leaves the input, the guards and the inactive output unchanged.

Records: run, construction, replay and the emitted candidate. Reproduce with `experiment.py --shape 32768x32768 --plans staged_p8k2 --untimed-plans serial --skip-untimed-validation --prototypes p8k2`.

### Remaining acceptance scope

The exact staging and repeated-barrier proofs do not establish a universal relation to the PyTorch implementation. The retained full-shape run uses per-chunk seeded CUDA `torch.rand`, with its input hash recorded, and historical `allclose(candidate, eager)` orientation. Those records retain their original compiler identities; new experiment runs use the corrected reference-first comparator and record its order. Fresh integration replay and independent phase/native checks are documented in the #298 review. The source still reports `unsupported-arithmetic-observation/v1`: the carried-store native arithmetic descriptor requested by #280 remains pending. #270 and the broader #243 numerical boundary remain open.

### Earlier exact-staging blocker

Getting the measured win from registered passes needs three things:
1. a row-scan mapping that allows stores inside the carried column loop;
2. a staging pass whose proof needs **barriers repeated inside a uniform tile loop** — every current collective constructor accepts only one root barrier;
3. prefetch across the scan barrier.

Steps 1 and 2 are new shared ownership, publication and progress proofs. The request lists the obligations, the proposed fragment, and reuse by cumprod, exclusive, reverse and masked cumsum. No compiler or proof file changed in this study.
