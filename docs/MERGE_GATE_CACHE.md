# Compiler merge gate cache

The baseline was measured before any cache changes on a clean proof build.

## Baseline profile

Machine: 64 logical CPUs, 256 GiB RAM, NFS checkout. Rocq 9.1.1,
OCaml 4.14.2, Flocq 4.2.2, the `<toolchain>/activate`
toolchain, and `.venv/bin/python`.

| Operation | Wall time | Observations |
| --- | ---: | --- |
| Clean `make -j48 proof` | 1,242.6 s (20m43s) | 2,368 modules; 7,687.8 compiler CPU seconds; mean 6.19 cores |
| Uncached `check_assumptions.py --full` | 3,796.2 s (63m16s) | Mean 1.93 compiler cores; every check passed |
| Strict statement phase | 400.3 s | 18,287 entries, 64 shards |
| Division phase | 1.4 s | Passed |
| Floating phase | 3,335.6 s (55m36s) | 4,011 exact dependency sets; serial compiler dominated |
| Hardware phase | 58.9 s | Source scan 19.0 s; candidate scan 21.0 s; assumptions 12.3 s; printed statements 5.8 s |
| Existing cached audit, empty local cache | 687.4 s (11m27s) | 1,846 module audit files compiled; parallel floating parts |
| Existing cached audit, warm local cache | 67.5 s (1m08s) | No module or harness recompilation |

The clean-build-plus-full-audit gate took **83m59s**. Strict shard wall times
ranged from 40.1 to 400.1 seconds, median 76.1 seconds. Shard 044 was the
straggler: several row-scan-stage assumption traversals each cost 24–31 seconds.
Across strict shards, explicit `Require` commands consumed 187.5 of 5,093.7
aggregate process wall seconds (3.7%); `Print Assumptions` consumed 4,181.4
seconds (82.1%). Residual time includes compiler startup, serialization and
commands outside those categories; it is not all startup.

The floating compiler consumed 3,333.8 wall seconds and 3,288.5 CPU seconds.
Its `Print Assumptions` commands consumed 3,299.8 seconds, versus 2.95 seconds
in explicit imports. The slowest individual catalog traversals cost 64–67
seconds. Import loading is not the main full-audit bottleneck.

The proof DAG also limits available parallelism. Individual proof jobs took
346 seconds (`WgmmaGemmPlan`), 339 seconds (online softmax `NumericalPolicy`),
251 seconds (`ConvSourceIteration`), and 231 seconds
(`FloatingErfApproximation`). Extraction took 212 seconds and produced about
141 MiB of ML/interface output. Make reported future timestamps about 28
seconds ahead. Some early jobs spent substantial wall time off CPU; the
profile does not establish the cause of those waits.

## Measurement method

A PATH wrapper around the real Rocq executable recorded wall time, child CPU,
peak RSS and arguments. Full-audit compilation additionally used `-time-file`
so command timing did not contaminate stdout consumed by the validators.
The original CLI ran via `runpy`, with phase-boundary timing wrappers. The
clean build began with no library `.vo` files. Per-process and per-command
records, full compiler outputs, reports and byte snapshots are retained at:

`<cache>/profiles/main-b932884c3/`

The existing cold and warm cached runs reproduced the full check's strict and
division stdout, floating/hardware harness stdout, reports, and passing
verdicts exactly. All recorded source/object/policy inputs and the toolchain
were unchanged. Evidence: `cached-cold-comparison.json`,
`cached-warm-comparison.json`, and `full-evidence/` in that directory.

## Design

`scripts/proof_cache.py build` retains the normal Make proof recipes and DAG.
It forces every planned module through a cache wrapper, regardless of file
mtime. Keys include source bytes, recursive `coqdep` dependency keys, actual
dependency object hashes, compiler arguments, and toolchain contents. Restored
bundles include `.vo`, `.glob`, and only the empty `.vos`/`.vok` stamps produced
by full proof compilation. Unsupported source inputs and extraction execute
normally. Persistent Micromega caches are blocked during compilation, and
per-module `.aux` hints are removed before a miss is compiled; existing solver
cache files are restored afterward. Corrupt entries are misses. A changed source invalidates its
transitive dependents even when its mtime is preserved.

The audit continues to resolve the reviewed entries under their original
imports and verify exact statement coverage. Only compiler observations are
reused; no final pass/fail boolean is cached. Every run performs the existing
zero-axiom, floating dependency-set, hardware dependency-set and pin checks.
Policies are read and validated each run, and their bytes are included in the
run's consistency snapshot. An arbitrary compiler startup script or an unmodeled external input disables
audit reuse. The checker runs the original `--full` check in that case. The
input model also covers Rocq's implicit search paths: extra XDG libraries and
orphaned local proof objects disable reuse.

Shared observations live in per-key directories under
`<cache>/`. Atomic publication and checksums protect readers
from incomplete writes and corruption. New audit observations are staged until
the full run passes and its source/object/policy/toolchain snapshot is unchanged.
Proof bundles are staged until every planned module succeeds and the source,
toolchain, and object snapshot is revalidated. On the same filesystem, the
helper publishes the already verified bundle with one atomic rename. The cache
trusts its writers just as the build trusts the local compiler and workspace.

`--compare-full` runs both audit modes, compares exact observations and reports,
and requires **both all checks passing and equality**. Two identical failures
are a failure. The original `--full` remains the uncached oracle.

## Hidden proof-generation state

A byte comparison of rebuilt objects exposed an input that source/dependency
keys alone miss: Micromega's persistent `.lia.cache`, `.nia.cache`, `.nra.cache`
and `.csdp.cache`. Twenty-nine objects differed between the original clean
build and a warm rebuild. A controlled `ThreadRank` probe reproduced both
hashes solely by copying the worktree's tactic caches. Fresh caches, no auxiliary
hint file, and blocked cache files all reproduced the original object.

The final helper temporarily replaces those four paths with empty directories.
The pinned Rocq implementation catches the failed cache-file open and computes
the certificate normally; all kernel checking still runs. The helper preserves
and restores prior files, checks that the directories remain blocked, and removes
the compiled module's `.aux` hints before each cache miss. This gives every
compilation the same effective solver-state input. Native/external solver
commands conservatively disable proof reuse. Audit keys also account for solver
state; cached and comparison runs use the same controlled state. The standalone
`--full` oracle retains its original behavior.

The input checks create a new key space. Its first build fills the proof and
audit stores, and subsequent worktrees reuse those results.

## Alternatives measured

A small probe of 16 real floating results took 40.8 aggregate seconds with one
result per process, 18.7 with four, 13.8 with eight, and 11.9 with sixteen.
Larger parts amortize imports, but reduce parallelism and increase the amount
invalidated by an edit. The existing four-result floating parts already reduced
a cold audit to about eleven minutes. The initial change keeps that granularity
and prioritizes reuse across worktrees. This microbenchmark is not a full-audit
wall-time prediction.

An empty compiler process took about 0.31–0.57 seconds in warmed probes. Using
`-vos` for an audit suppressed `Print Assumptions` output entirely, including an
injected axiom. It is therefore not a sound shortcut for these checks. Proof
cache compilation explicitly rejects quick/async proof modes. No proof bodies
are skipped when creating a reusable object.

## Validation and final timings

The timed sequence seeded the caches on a baseline commit, ran the gate's proof
and audit phases on a small incremental change (adding three `analyses/tf32conv/`
modules and 27 lines to the reviewed strict file, including 21 additional audited
statements), then repeated them on a larger follow-up change. A separate fresh
worktree measured identical-tree restoration.

| Scenario | Proof | Complete assumptions audit | Proof + audit |
| --- | ---: | ---: | ---: |
| Original clean build and direct audit | 20m43s | 63m16s | 83m59s |
| Populate both empty caches on baseline | 29m34s | 12m56s | 42m30s |
| Incremental change with warm cache | 6m13s | 8m07s | **14m21s** |
| Larger follow-up change with warm cache | 6m53s | 8m33s | **15m26s** |
| Fresh worktree with identical cached inputs | **6m05s** | — | — |

The proof cache restored 2,343 modules and compiled 25 on the incremental change,
and restored 2,040 and compiled 337 on the larger follow-up. The fresh
identical-tree build restored all 2,367 cacheable modules and ran extraction.
Every one of its 2,368 `.vo` SHA-256 hashes matched the previous build.

The incremental audit recompiled 13 of 1,846 strict/division module files; the
follow-up audit recompiled 247 of 1,855. Both rechecked 1,045 of 1,090 floating
parts because an edited module was in their import closure. Each audit validated
every strict, division, floating, and hardware result. The audit column
includes key validation, input snapshots, and publication. The proof plus
audit column excludes separate protected-path scans. The empty-cache run
overlapped cold comparison jobs on the same machine.

A subsequent end-to-end gate run with warm caches took **15m05s**, restoring
2,342 proof modules and compiling 52. The proof, audit, and two protected-path
checks took 390.6, 489.5, and 22.1 seconds respectively. The gate checked
4,060 numerical constants and 136 hardware results against their exact reviewed
dependency sets.

All 21 cache tests passed with the final input model. The transitive-dependency
fixture changes a proof dependency while preserving its timestamp and checks
that the dependent misses the cache. A stale audit worker key is rejected. An
injected axiom rechecks the affected audit modules and fails the strict audit.
A broken proof fails compilation and leaves no new shared proof entries.

A subsequent merge gate run took **14m17s**, with 2,378 proof modules restored
and 16 compiled, and the same protected-path check ran at each end.

Cached and direct runs matched each individual strict and division output, all
floating and hardware harness output, both reports, and every pass/fail result.
Both modes passed on both trees. The comparison reports also record that the
inputs stayed byte-identical during each run.

Run logs and reports are under `<cache>/profiles/` with the
`v4-` prefix.

## Commands

Activate the pinned toolchain, then use:

```sh
. "$KCERT_TOOLCHAIN_ROOT/activate"
export KCERT_CACHE_ROOT=/path/to/shared/kcert-cache   # optional
python3 -B scripts/merge_gate.py
```

The proof, audit, and native-compiler caches live under `proof-v1/`, `audit-v2/`, and `native-v1/` of the cache root.
The root is `--cache-root`, else `KCERT_CACHE_ROOT`, else `outputs/gate-cache` in the worktree.
The gate prints the root it uses.
Point every worktree and host that should reuse results at one shared root.
A fresh clone without a shared root fills its local cache on the first run, which is a cold build and audit.

This checks protected paths (`spec/`, `ci/`, `emit/`, `extract/public/`,
`runtime/launch/`, `runtime/backend/`), runs the source policy
checks (`ci/check_admitted.py`, `ci/check_layers.py`, `ci/check_extraction.py`,
`ci/hardware_axioms.py --declarations-only`), runs the complete proof target
through the artifact cache, runs all assumption checks through the shared
observation cache, builds the native public compiler from the extraction of that
build (`src/extract/build_public.py --backend native`), and verifies that the proof
source/object bytes and the extracted core stayed unchanged through the audit
and the native build. Pass `--with-freeze` to also verify `ci/core_snapshot.sha256`.
Each phase is timed in the record. `--skip PHASE` omits an optional phase
(`admitted`, `layers`, `extraction`, `declarations`, `public_native`); the record
then lists it and has `"complete": false`. It writes `outputs/ci/merge_gate.json` only on success.
Use `--compare-full` for an uncached audit comparison, or `--uncached` to bypass
both caches. The existing Make audit targets remain available. The command exits nonzero
when any check fails. Run it in a dedicated worktree for the tree being gated.
Use the generated `outputs/proof-cache/report.json` for per-module hit and miss
counts, and `outputs/ci/audit_equivalence.json` for exact comparison results.
