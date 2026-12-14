# Checked TF32 phase staging

`contraction.tf32_phase_staged [grid]` is an explicit alternative to the existing
`contraction.tf32_mma [grid]` mapping for strided transposed convolutions.
It retains the original caller ABI, views, TF32-RNA word graph, phase terms,
MMA grouping, guarded fallback and output relation.

The selected native kernel uses four neighboring input slots per copy owner.
An aligned, fully valid group uses one 16-byte asynchronous copy. A group that
crosses an input/output border or has an unaligned pointer uses four independent
4-byte copies with their own predicates. The fast path checks both the actual
input pointer and shared allocation alignment. No absent word is read.
The arithmetic indices use 32 bits; the ABI, device pointers and memref indices
remain 64 bits. This reduces address work and register pressure.

The request requires one positive grid at most 65,535, no sites or strings, and
an unmapped phase-template source. Its outer loop must have no prior annotation.
The source and caller checks are the existing phase checks, supplemented by
four-word row containment and conservative 32-bit headroom. Unsupported sources,
shapes, bounds and requests are refused. The old mapping remains available.

## Proof boundary

The pass adds a typed advisory loop annotation, `kcert.phase_staging = 1 : i32`.
The annotation has no execution semantics. The existing source-step checker
re-admits the complete serial source, checks its decoded region equivalence,
and supplies complete-memory refinement. That step composes with the existing
proved independent-output mapping. The marker cannot enable a native kernel
without the checked recipe, immutable source identity, caller bounds, separated
output and supported geometry.

`Tf32PhaseStaging.v` proves unique four-word ownership, row containment,
endpoint-to-interior validity, low-pointer alignment and the relevant bounded
integer facts. Native eligibility checks a conservative sum of active input
capacity, output capacity and index headroom below 2^30, leaving signed 32-bit
arithmetic room. Native selection also checks every printed index constant,
complete tile counts, and padded input/output address intermediates. Small
views alone cannot bound those values for an exotic phase geometry. Launch
grids are checked independently in native selection.

The numerical machine and its theorem are unchanged:
`source_api_tf32_phase_conv_refinement` and the existing declared A100 numerical
conformance hypothesis remain the boundary. Correspondence between emitted
MLIR/PTX and the machine remains the repository's external printer/backend
boundary. The new integer lemmas do not constitute a proof of the complete
printed low-level program. No axioms or device hypotheses are added.

Unmarked requests retain default native selection by theorem. A comparison
against an independently built compiler at the PR base checks their historical
emission bytes. Both compilers are built in this lane; compiled artifacts are
never copied from another worktree.

## Evidence and reproduction

**#20 becomes a two-seed win. #49 improves but remains below baseline.** Both
use the public registered request with grid 323 at the original Model capacity.
The faster of pinned eager and warmed `torch.compile(fullgraph=True)` is chosen
separately in each timing scope. Timings are on physical GPU 1, A100 80GB PCIe,
under the shared lock, with two rounds of twenty interleaved samples after five
warmups. Graph timing includes the complete pipeline and each complete baseline.

| L2 | Seed | KDSL ms | Eager ms | Compile ms | Speedup: events / graph | Bound / tolerance | Error / tolerance |
|---|---:|---:|---:|---:|---:|---:|---:|
| 20 | 20261026 | 2.2651 | 6.6519 | 2.4335 | 1.074 / 1.027 | 71.287 | 3.796 |
| 20 | 20261154 | 2.2692 | 6.6611 | 2.4504 | 1.080 / 1.025 | 72.724 | 3.777 |
| 49 | 20261026 | 3.3014 | 5.4016 | 2.5580 | 0.775 / 0.736 | 0.2072 | 0.006020 |
| 49 | 20261154 | 3.2937 | 5.4006 | 2.5989 | 0.789 / 0.735 | 0.2035 | 0.006118 |

#20 remains **certified to its existing proved bound, wider than the evaluator's
tolerance**. Its error against the exact real Model can exceed that tolerance;
every output passes the comparison against the pinned TF32 eager Model. #49
remains **certified to the evaluator's tolerance**. The pass changes neither
numerical budget. Complete original checks cover all 134,217,728 convolution
and output words, exact later-stage traces, partial and zero activity, every
inactive word, all inputs and parameters, guards, poisoned graph replay and
the output after timing. Original summaries and
the archive manifest retain the individual records and
raw samples. No unchecked development measurement determines these labels.

Validation also covers 16 modeled callers, five fresh replays, and 160 native
callers in each of plain, memcheck, racecheck and synccheck modes, with zero
errors or hazards. The native cases include five geometries and pointer
residues 0, 4, 8 and 12. Seven source API tests and five existing phase pipeline
tests pass. All 18 historical emissions match byte for byte. Proof compilation,
full assumption audits, layer and extraction checks, and all 50 local L2 tests
pass. The full audit reports 16,838 strict and ten division declarations closed,
3,012 exact numerical dependency sets, and the existing hardware policy.

The study retains
measurement-only prototypes separately from registered-path validation.
The halo variants are bitwise equal to the original contraction but slower
(1.802 to 2.021 ms, and 1.800 to 1.996 ms with phase tags), so they are not
promoted. The four-slot/32-bit prototype reduces contraction time from 1.808
to 1.647 ms. A registered grid sweep then measures 1.829 ms for old grid 215
and 1.646 ms for staged grid 323 in graph scope. Every contraction word,
poisoned graph replay and post-timing output agrees bitwise with the old mapping.
Registers fall from 208 to 163 with no spills. These are development contraction
measurements; the table reports the complete Model confirmations.

#49's confirmed convolution takes 1.665–1.667 ms, with another 0.736–0.738 ms
in channel statistics and 0.938–0.941 ms in its finish stage. That remaining
tail prevents a win. The [original-size follow-up](followup/README.md) records
#2 and #38 improvements, nearly flat #91 timing, and a regression on #100.

```sh
make -j8 proof
python3 extract/build_public.py --backend native --destination OUT/compiler
KCERT_SOURCE_CORE=/path/to/isolated/source_core \
  python3 test/compiler/test_tf32_phase_staged_source_api.py
python3 study/compiler_requests/tf32-phase-staging/emissions.py \
  --compiler base=/path/to/base/source_core --compiler staged=/path/to/staged/source_core \
  --output OUT/emissions.json
CUDA_VISIBLE_DEVICES=1 python3 study/compiler_requests/tf32-phase-staging/validate.py \
  --native --executable /path/to/staged/source_core --output OUT/native
CUDA_VISIBLE_DEVICES=1 KCERT_SOURCE_CORE=/path/to/staged/source_core \
  python3 bench/problems/kernelbench_l2_tconv/experiment.py \
  --problem 20 --phase-staged --conv-grid 323 --seed 20261026 --graph-timing \
  --upstream bench/problems/kernelbench_l2_tconv/upstream --output OUT/20
```

Use the pinned toolchain, a torch-enabled Python and the shared GPU timing lock.
Repeat original confirmations with seed 20261154. The #49/#91 softmax runner also
accepts `--phase-staged`; the transformation changes their convolution only.
For #49 use `--problem 49 --phase-staged --grid 323` with
`bench/problems/kernelbench_l2_softmax_tf32/experiment.py` and its pinned upstream
directory. Build the base compiler independently when reproducing historical
emission comparisons. No compiled artifact from another clone is reused.
