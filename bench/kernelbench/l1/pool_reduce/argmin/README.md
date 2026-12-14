# KernelBench Level 1 #52: FP32 argmin

[Issue #554](https://github.com/ut-infraai/kcert/issues/554) owns this port. It is the last Level 1 problem
to be ported. Issue [#121](https://github.com/ut-infraai/kcert/issues/121) claimed it first and was withdrawn
before any work, to avoid overlap with Argmax ([#122](https://github.com/ut-infraai/kcert/issues/122)).

The pinned upstream source is from KernelBench revision
`423217d9fda91e0c2d67e4a43bf62f96f6d104f1`. [problem.json](problem.json) records the source and license
SHA-256 hashes and the original dimensions. The model calls `torch.argmin(x, dim=1)` on a contiguous FP32
`[128, 4096, 4095]` input and returns exact `int64` indices `[128, 4095]`.

**Result: win, exact.** The selected kernel runs in **5.741 ms** (device events) and **5.736 ms** (CUDA graphs)
on the original shape. The faster baseline is eager PyTorch at 6.212 ms in device events and warmed
`torch.compile(fullgraph=True)` at 6.126–6.129 ms in CUDA graphs. Every seed and scope is above 1.0×:

| Seed | Scope | KDSL, ms | Eager, ms | `torch.compile`, ms | Faster baseline | Speedup |
| ---: | --- | ---: | ---: | ---: | --- | ---: |
| 20261026 | device events | 5.7411 | 6.2116 | 6.2720 | eager | **1.082×** |
| 20261026 | CUDA graphs | 5.7364 | 6.1604 | 6.1292 | `torch.compile` | **1.068×** |
| 20261154 | device events | 5.7416 | 6.2116 | 6.2843 | eager | **1.082×** |
| 20261154 | CUDA graphs | 5.7364 | 6.1706 | 6.1261 | `torch.compile` | **1.068×** |

The times are medians of 60 interleaved samples per implementation (3 rounds of 20, 5 warmups per round),
one fresh process per seed, on physical GPU 1 of a100-host (A100 80GB PCIe) under the timing lock, with no
other process on the GPU (host one-minute load average 5.8–9.8). The correctness label is **exact**: every output
index equals eager PyTorch and the independent oracle, with 0 mismatched indices, at full (128), partial
(77) and zero active batches, on uniform, exceptional (NaN, ±inf, ±0, subnormals) and tie-heavy inputs.

## Semantics

PyTorch v2.11.0 reduces argmin with the [`LessOrNan` comparator](https://github.com/pytorch/pytorch/blob/v2.11.0/aten/src/ATen/native/SharedReduceOps.h#L434) (`ArgMinOps`, line 511)
and the index as a tie-break. A NaN beats every number, the earlier of two NaNs wins, and equal values
(both zero signs included) keep the lower index. The result does not depend on the reduction order:
each column's output is its first NaN row, or else its first minimum row.

The serial [source](source.mlir) is the [Argmax source](../argmax/source.mlir) with one
comparison mirrored. It loads row zero and carries the FP32 value and the `i64` row index through the
remaining rows. It keeps the accumulator when `acc <= x` (Argmax keeps it when `x <= acc`). An ordered
comparison is false for a NaN `x`, so the first NaN replaces a number. A NaN accumulator is kept by the
separate `acc <= acc` test. There is no floating arithmetic and no tolerance; the compiler keeps the
exact initialized-byte observation policy. The backend admits only the OGT, OLE and UNO predicates, so
the mirrored test is written `ole %acc, %x` rather than `oge %x, %acc`.

The [contract](contract.json) and the [witness](witness.json) have the Argmax package's structure:
zero through two active batches, initialized read-only input with four-byte alignment, writable output
with eight-byte alignment separated from the input, allocation tails and an unrelated allocation.
[workload.py](workload.py) is an independent integer-only oracle: it takes the first NaN encoding, or
else the first minimum of an integer order key in which both zero signs share one key. `fixture(FULL,
compact=True)` gives the original static capacities and the whole active-batch range with a compact
zero-active witness.

## Schedule

No new pass is involved. [plan.json](plan.json) applies the selected Argmax plan unchanged:

```python
compiler.apply(compiler.propose('loop.unroll_hint', [7, 2, 2], integers=[64]))
compiler.apply(compiler.propose('loop.map_output_folds_tiled', [7], integers=[128, 256, 16]))
```

The launch has 2048 blocks of 256 threads, 16 blocks per batch over the 4095 columns. Each thread runs
the original ordered row fold of one column with its paired value/index carry. The binary uses 32
registers, no local memory, no stack and no shared memory. Builds use `argument_metadata='contract-facts'`.

## Correctness evidence

The evidence index lists every record, and evidence/manifest.json
gives their SHA-256 hashes.

- **Upstream model.** CPU and CUDA: 239
  complete outputs each of the actual pinned model on small edge callers equal the integer oracle
  (PyTorch 2.11.0; the CUDA run is on the A100).
- **Intake.** Small model: `[2,4,5]` and `[2,1,5]`, 111 complete
  callers for each of the serial source and the `loop.map_output_folds` stage, with fresh-process replay.
  Original capacity: the whole caller domain admitted for both
  stages, fresh replay and zero-active windows. Native small: the
  same 222 comparisons on the A100.
- **Selected plan, small.** small-u64: the unroll and tiled passes at
  geometry `[2,4,2]` on `[2,4,5]`, `[3,7,9]`, `[2,2,5]` and `[2,1,5]`. Each of the 290 callers (every
  edge family, zero through full activity) passes the modeled source and candidate and the native
  binary at pointer residues 0 and 8 between 4096-byte guards, with every allocation byte compared.
  Eager CUDA `torch.argmin` equals the oracle on each.
- **Sanitizers.** sanitizer-u64: 177 launch-only cases, including a
  `[3,33,4095]` source at the full launch geometry `[128,256,16]`, under `compute-sanitizer`
  memcheck, racecheck and synccheck (`--launch-timeout 0`): 0 errors, 0 hazards. Each case also
  checks the guards, the input and every output byte.
- **Caller refusals.** caller-refusals.json: 48 refusals. Eight invalid
  callers (alias with sufficient permissions, negative and over-capacity counts, misaligned input and
  output, read-only output, unreadable input, short input) are refused by the source and by the scheduled
  candidate, for `[2,4,5]`, `[2,1,5]` and the original capacity.
- **Original shape.** confirmation runs one fresh process per seed. Each
  generates the 8 GiB input on the device from per-batch seeds in three distributions: `uniform`
  (`torch.rand`, the upstream distribution), `exceptional` (one seeded special word per 4096 words:
  quiet and signaling NaNs of both signs, ±inf, ±0, subnormals and negative values; about 65,000 NaN
  columns and 22,000 columns with tied minima) and `ties` (eight levels with both zero signs, so all
  524,160 columns have tied minima; some batches add `-inf` rows). The oracle is an ordered device fold
  (`take = !isnan(acc) & (isnan(x) | x < acc)`), cross-checked on five complete batches against the
  integer order-key oracle and `numpy.argmin`. In every distribution and seed, eager and compiled
  PyTorch equal the oracle, and the KDSL output equals both at 128, 77 and 0 active batches. Each check
  also compares every input word with a regenerated copy, the inactive output and the 4096-byte guards.
  The uniform run repeats the full check on each CUDA-graph replay before and after timing. The
  emission, compiler executable and build identity are the same in both seeds. After merging main at `ad4c1c21`,
  the rebuilt compiler emits byte-identical full-shape and small emissions
  (post-merge-emission-check.json).
- **Development screen.** screen3-shared compared five plans
  while another user's job was on the GPU (`--allow-shared`, so the times are about twice the quiet
  times and are not results). The Argmax plan (`u64`), `u32` and the narrowed `narrow-u16-static` tied;
  the static-launch `u64-static` was 30% slower, as in Argmax. The Argmax plan was kept.

## Run the checks

```sh
PYTHONPATH=. python3 test/local/test_kernelbench_argmin.py
PYTHONPATH=. python3 bench/problems/kernelbench_argmin/upstream_checks.py --device cpu
PYTHONPATH=. python3 bench/problems/kernelbench_argmin/run.py --output outputs/issue-554/intake-small
PYTHONPATH=. python3 bench/problems/kernelbench_argmin/run.py --full --output outputs/issue-554/intake-full
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_argmin/run.py --native \
  --output outputs/issue-554/native-small
```

The study holds the timing lock of `bench/common/target.py` itself for every GPU phase
(do not wrap it in `flock`), except `sanitize-launch`, which runs under the sanitizer and does:

```sh
PY=<workspace>/alpha-evolve-sparsity/venv/bin/python
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. $PY bench/problems/kernelbench_argmin/study.py small --plan u64 --output O/small
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. $PY bench/problems/kernelbench_argmin/study.py refusals --plan u64 --output O/refusals
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. $PY bench/problems/kernelbench_argmin/study.py sanitize-prepare --plan u64 --output O/san
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. flock "$(python3 bench/common/target.py lock)" compute-sanitizer --tool memcheck \
  --launch-timeout 0 $PY bench/problems/kernelbench_argmin/study.py sanitize-launch --input O/san
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. $PY bench/problems/kernelbench_argmin/study.py full --plans u64 \
  --seed 20261026 --repetitions 20 --rounds 3 --label confirm-seed20261026 --output O/full
```

Run each `full` seed in its own process. It waits, without the lock, for a GPU free of other processes.
`--allow-shared` is for development screens only and is recorded in the result.
