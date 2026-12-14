# Split-TF32 (3xTF32) tensor-core GEMM (#433)

This package holds the sources, native checks and emission-identity evidence of the pass
`contraction.split_tf32_mma` (v1). The pass belongs to the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264).
It is the registered form of the split-operand tensor-core GEMM that the
[#97 SDPA prototype](../sdpa/README.md) needs.

## Source

[workload.py](workload.py) `SplitShape` is the ordered GEMM `LayoutShape` of
[#411](../gemm_layouts/README.md):
- A is row-major or transposed;
- B is row-major or transposed, and optionally batched;
- the active row count and the active K count are caller scalars.

Only the body of each K step differs. It reads `a`, `b` and then computes:

```
ah = rna(a)   al = rna(a - ah)   bh = rna(b)   bl = rna(b - bh)
acc = fma(al, bh, acc); acc = fma(ah, bl, acc); acc = fma(ah, bh, acc)      (from +0, k ascending)
```

- `rna` is the declared `tf32-rna/v1` rounding, written with integer operations.
- The subtractions are strict `arith.subf`.

The source is exact FP32, and every session can execute it as written.

## The pass

`contraction.split_tf32_mma [grid]` is registered in the strict catalog after `contraction.ordered_fp32_tiles`.

**Exact mapping.** In every session the pass maps the source to a persistent `grid`-block launch of 256 threads.
- The mapping is exact by `loop.map_output_folds`.
- `grid` must be in 1..65535.

**Tensor-core emission.** In an `a100-tf32-mma/v1` session, native emission selects the split-TF32 kernel. It is chosen before the #366/#427 convolution recipes and the TF32 GEMM recipe.
- **Tiles.** The printed tile is the first of BM in (128, 64) × BN in (128, 96, 64, 32) (`sg_print_tiles`, in that order) that fits the shape: BM ≤ the row capacity, BN ≤ N, and for a batched source BM divides the batch rows and the row capacity. Every shape the 128×128 tile accepts keeps it, with unchanged text. A tile is computed by 8 warps (2 along M, 4 along N) of (BM/2)×(BN/4), with two-stage `cp.async` K windows of 16; a copy slot the chunks of a narrow operand do not fill is predicated.
- **Split and MMAs.** The operands are split in registers. Each m16n8 tile takes three `mma.sync.m16n8k8.tf32` per K step, in the source order lo·hi, hi·lo, hi·hi.
- **Guard.** After each window lands, every thread tests the words it staged, and a block vote combines the results. The machine guard requires every staged word `w`, and `w - rna(w)`, to be below 2^56 in magnitude. The kernel tests only `w`, because the second test follows from the first. If any word fails, the tile runs the exact scalar source chain instead.
- **Occupancy.** The kernel requests two blocks per multiprocessor (`nvvm.minctasm = 2`).

Shapes are refused when:
- N is below 32 or the row capacity is below 64;
- K is above 10240 (3840 instructions per chain; 1360 before #444);
- every printed tile would cross a batch (neither 128 nor 64 divides the batch rows and the row capacity).

`contraction.ordered_fp32_tiles` refuses split bodies.

## What is proved

**Tensor-core path.** `source_api_split_tf32_refinement` and `source_api_split_tf32_refinement_views` are in `numerics/output/SplitTf32NativeRefinement.v`. For every accepted caller, the emitted kernel's machine `spec/machine/SplitTf32Gemm.v`:
- has a finished run;
- every maximal run publishes, for each active output, a word that is either the source word (fallback tiles) or within `sg_output_budget` of it.

`sg_output_budget` is the source chain's own sequential budget plus the chained A100 MMA envelope, over `3*ceil(K/8)` instructions. It is measured against the exact sum of the split products. `sg_guarded_policy` relates the source chain to the exact real product (`analyses/numerics/SplitTf32Policy.v`).

The premises are the existing hypotheses `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds`. The pass adds no axiom.

**Exact sessions.** The source executes as written. The mapped stage is exact.

**Mixed pipelines.** A stage of this kind is accepted as an `a100-tf32-mma/v1` budget stage, with relation `split-tf32-output-budget/v1`. The theorems are `sg_mixed_stage_sound` and `sg_mixed_stage_progress` in `numerics/output/Tf32PipelineStage.v`. Its A and B producers must be declared.

**Deterministic gap.** The proved budget is a priori. The MMA envelope term is about 7× the strict FP32 chain bound at the same K, so the declared bound is looser than an FP32 GEMM's.

## Evidence

- split_small.py is the native check on an A100 (GPU 1, under the timing lock).
  - **Coverage.** Six layouts, five value families (uniform, wide, ties, subnormal, unguarded), and five active (rows, K) pairs each: 150 launches in all.
  - **Oracle.** An independent nvcc kernel computes the source chain.
  - **Result.** All 150 pass:
    - every guarded output is within the declared budget, with at most 0.083 of the envelope used;
    - every fallback tile is bit-exact (402,432 outputs);
    - inactive words, 4096-byte guards and inputs are unchanged.
  - **Resources.** 128 registers and 34,848–40,992 B of static shared memory, depending on the layout.
- emission_corpus.py checks that adding the split recipe changes no existing TF32 emission. The corpus is #359, #87, #86 pointwise and every #427 convolution, at original and small shapes. All 39 cases are identical between main `48005928` and this branch, and 14 of them are accepted (evidence/tf32-corpus.json).
- The ordered-tile GEMM corpus covers #415, #411, #425 and #429. It was produced by `bench/problems/kernelbench_gemm_masked/emission_corpus.py`. All 21 unmasked cases and all 7 masked cases are identical (evidence/gemm-corpus-unmasked.json, evidence/gemm-corpus.json).
- The native records are in evidence/small-native.json.
- `test/compiler/test_split_tf32_source_api.py` covers the API:
  - selection and replay;
  - the layouts;
  - strict sessions;
  - refusals of other bodies (hi-only, reordered, truncating, strict FMA);
  - refusals of unsupported shapes and malformed requests;
  - refusal by the ordered-tile pass;
  - modeled execution of the original source.

## K up to 10240, and the parity GEMMs (#444)

### Where the K limit came from

The old limit, K ≤ 1360, did not come from the printer or from index widths. It came from two fixed overflow-headroom constants used by the chain theorems:
- the source chain: 4096 FMAs at a norm of 2^423 units (`tf32_source_step_limit`, `tf32_source_norm_limit`);
- the native chain: 512 MMA instructions at the same norm (`tc_chain_limit`, `tc_norm_limit`).

The machine guard is unchanged: every staged word is below 2^56. So every kept split product is at most 2^410 units of 2^-298, and the FP32 range has room for many more of them.

### What changed in the proofs

- **Source chain.** `tf32_chain_error_within` (`analyses/numerics/Tf32SourceChain.v`) proves the chain theorem for any limit pair (steps, norm) with `norm + tf32_source_budget steps norm ≤ 2^425`.
- **Native chain.** `tc_headroom_within` and the `_within` forms of `native_pairs_chain_error` / `native_pairs_chain_exists` (`analyses/tf32mma/Tf32MmaChain.v`) prove the instruction-chain theorems for any limit pair whose instruction inputs stay inside the device guard.
- **Existing theorems.** They are now instances of the general forms, and their statements are unchanged.
- **Split machine.** `sg_kact_limit = 10240`. The split proofs use:
  - `sg_fma_limit = 30720` FMAs;
  - `sg_chain_limit = 3840` instructions;
  - `sg_norm_limit = 30720·2^410`;
  - the headroom lemmas `sg_source_headroom` and `sg_mma_headroom`, which are computed once.
- **Refinement statement.** The shape of `source_api_split_tf32_refinement` is unchanged. There is no new hypothesis and no library axiom.

### Native checks and emission identity

**Long-K native checks.** split_long.py runs the split_small.py cases at K from 1400 to 10240: five layouts, four value families and two active counts, 40 records. It uses the same nvcc oracle and checks the relation on the device with FP64 upper bounds. All 40 pass (evidence/long-native.json):
- guarded outputs use at most 0.0069 of the envelope;
- fallback tiles are bit-exact;
- inactive words, 4096-byte guards and inputs are unchanged.

**Emission identity.** Comparing main `a57ee6d5` with this branch:
- split_corpus.py: every split emission that main accepts is byte-identical. That covers the six split_small layouts, the API shape, the #97 qk and pv stages, and the #3, #7, #9 and #11 GEMMs. #1, #2, #10, #13, #16 and #18 are refused on main and emitted here (evidence/split-corpus-444.json).
- The 39 TF32 corpus cases are identical (evidence/tf32-corpus-444.json).

### Accuracy at K = 8192: one chain misses the criterion

At K = 8192, one split chain has 3072 MMA instructions. Its rounding drift reaches 1.47× the evaluator's `allclose` bound on #2, #16 and #18 (0.31 absolute, against 0.0033 for eager). The proved envelope still holds, at 0.040 of the envelope. Those single-chain schedules are therefore not accepted.

[splitk.py](splitk.py) uses the #425 split-K source pipeline instead:
- **`partials`.** The split-TF32 body with a batched A and a batched B, scheduled as `contraction.split_tf32_mma [216]`. It is a declared budget stage of a mixed pipeline, and its A and B are caller inputs.
- **`reduce`.** The exact ordered fold of #425.

Each chain is now K/S long, which serves #2 (S = 8) and #6 (S = 512). #16 and #18 need a batched transposed A, which #457 adds (below).

### Results

**Setup.** A100 GPU 1 under the timing lock, on the pinned inputs, with seeds 731 and 42. Timing uses interleaved resident device events, queued events and CUDA graphs. Medians are in ms. The "faster PyTorch" column is the faster of eager and warmed `torch.compile`, with `allow_tf32 = False`.

**Checks on every run.** Every output word is within the proved envelope, using at most 0.077 of it (0.10 for #9). Inputs and guards are unchanged, and `allclose` passes against both eager and compile. A post-timing complete check passes. For split-K, every output bit also equals the FP32 left-to-right sum of the native workspace.

| L1 | Schedule | KDSL | Faster PyTorch | Speedup (all scopes) | Margin to allclose | Label |
|---|---|---:|---:|---:|---:|---|
| #1 | split, K = 4096 | 5.31 / 5.36 | 7.63 / 7.69 | 1.433–1.438 | 0.80 | win, certified to a proved bound (18.4× the tolerance) |
| #13 | split, K = 4096 | 5.30 / 5.36 | 7.62 / 7.70 | 1.432–1.437 | 0.79 | win, certified to a proved bound (18.4× the tolerance) |
| #2 | split-K, S = 8 | 5.38 / 5.38 | 7.80 / 7.81 | 1.438–1.452 | 0.19 | win, certified to a proved bound (4.60× the tolerance) |
| #3 | split, K = 1024 | 10.20 / 10.32 | 15.21 / 15.45 | 1.487–1.498 | 0.23 | win, certified to a proved bound (4.58× the tolerance) |
| #6 | split-K, S = 512 | 2.76 / 2.78 | 4.02 / 4.05 | 1.443–1.459 | 0.19 | win, certified to a proved bound (4.90× the tolerance) |
| #7 | split, K = 64 | 6.98 / 7.02 | 8.68 / 8.75 | 1.234–1.246 | 0.025 | win, certified to the evaluator's tolerance (0.283×; #451) |
| #10 | split, K = 2048 | 2.17 / 2.20 | 3.05 / 3.07 | 1.379–1.403 | 0.42 | win, certified to a proved bound (9.17× the tolerance) |
| #11 | split, K = 256 | 16.39 / 16.53 | 23.58 / 23.75 | 1.427–1.440 | 0.07 | win, certified to a proved bound (1.14× the tolerance) |
| #9 | split, K = 32 | 5.17 | 4.85 | 0.874–0.938 | 0.015 | below; the strict FP32 parity result stays |
| #16, #18 | split, K = 8192 | — | — | — | 1.47 | not accepted (misses allclose); split-K wins since #457 (below) |

**Certification.** The proved split bound to the exact product is about `3.75·K·2^-23` relative to the kept-product norm. On these non-negative inputs that is about K·4.5e-3 times the `rtol` term. It certifies the criterion against the exact product only for K up to about 220 (#7: 0.29). Each result is therefore certified to its proved bound, stated in the table as a multiple of the evaluator's tolerance `1e-4 + 1e-4·|exact|`; the "Margin to allclose" column is the measured error as a fraction of that tolerance. #7 is certified to the tolerance itself (#451). The bounds are from #446 (single chains) and #451 (split-K).

gemm.py is the single-chain driver. The summarized records are in evidence/gemm-results-444.json.

### Numerical policy against the exact product (#441)

[NumericalPolicy.v](../../../../../src/policies/kernelbench_split_tf32/NumericalPolicy.v) proves the bound for every published word of a finished run, against the exact real product. It adds no hypothesis: the device premise is `a100_mma_tf32_numerical_conformance`.

- **Per output** (`stp_finished_outputs`). For an output whose words pass the guard, `|v − exact| ≤ stp_alpha(K)·Σ|xy| + stp_beta(K)`.
  - `stp_alpha(K) = ((1+2^-23)^(30·ceil(K/8)) − 1)·(1+2^-11)²(1+2^-10) + 2^-22(3+2^-10)`.
  - A guarded tile is bounded through `sg_guarded_policy`, with the integer budget put in closed form.
  - A fallback tile publishes the source word. Its sequential budget is below the same closed form.
- **#7** (`stp_k64_nonnegative`). Assume every one of the output's 64 A words and 64 B words is a finite FP32 word in [0, 2^55]. The pinned `torch.rand` inputs lie in [0, 1). Then `|v − exact| ≤ 2.94e-5·|exact| + 1e-21`, which meets `1e-4 + 1e-4·|exact|`.
- **Split-K** (`stp_splitk_bound`). The bound is each slice's envelope plus the ordered FP32 fold of the S workspace words (`policy_add_fold_error`). It also assumes `Σ|xy| ≤ 2^120`, as #6's strict policy does.
  - **#2** (S = 8, `stp_p2_nonnegative`): `|C − exact| ≤ 4.601e-4·|exact| + 1e-16`.
  - **#6** (S = 512, `stp_p6_nonnegative`): `|C − exact| ≤ 4.902e-4·|exact| + 1e-16`.

The sign of the inputs is a property of the pinned inputs, not of the v1 contract, as for #6. The comparison is with the exact product; agreement with the cuBLAS Model stays measured.

**Ratio to the criterion** on the pinned inputs, worst output over seeds 731 and 42. The ratios come from the #441 calculator (`envelope/u`):

| L1 | Schedule | Calculator ratio | Ratio with the proved constant | Certified |
|---|---|---:|---:|---|
| #7 | one chain, K = 64 | 0.283 | 0.284 | yes |
| #2 | split-K, S = 8 | 4.60 | 4.60 | no |
| #6 | split-K, S = 512 | 4.90 | 4.90 | no |

**Sanitizers** (split kernel at K = 10240, `split_long.py --quick`):
- memcheck: 0 errors;
- racecheck: 0 hazards;
- synccheck: 0 errors;
- initcheck: no kernel-attributed reports.

The details are in evidence/long-sanitizers.txt.

## #16 and #18: split-K over a transposed A (#457)

### The batched transposed A

#16 computes `A.T @ B` with A stored `[K, M]`, and #18 computes `A.T @ B.T` with B stored `[N, K]`. Slice `q` of a split K reads K rows `q*KS ..` of A. Workspace row `r = q*M + i` therefore reads `A[(q*KS + k)*M + i] = A[k*M + ((r/M)*(KS*M) + r mod M)]`. That is a **batched transposed A** with `RB = P = M` and `SA = KS*M`, which the ordered GEMM template now accepts (#457, [docs/ORDERED_TILE_GEMM.md](../../../../../docs/ORDERED_TILE_GEMM.md)):

```mlir
%bq = arith.divui %row, %rb      %bbat = arith.muli %bq, %sb
%ar = arith.remui %row, %rb      %abat = arith.muli %bq, %sa
%a_base = arith.addi %abat, %ar  %c_base = arith.muli %row, %n
...
%a_kp = arith.muli %inner, %pa   %a_index = arith.addi %a_kp, %a_base
```

B is the existing batched B: row-major for #16 (`SB = KS*N`), and transposed for #18 (`SB = KS`, `Q = K`). In #18 the K slices of B interleave, so the extents check accepts a transposed batched B whose last batch ends inside the view.

**What changed, and what did not.**
- Machine: `gt_a_index` has one new case, transposed and batched. The other layouts keep their formulas.
- Template: `contraction.ordered_fp32_tiles` and `contraction.split_tf32_mma` share it. The row prefix of six instructions is new, and every other form is unchanged.
- Refinement: `source_api_ordered_tile_gemm_refinement` and `source_api_split_tf32_refinement` keep their statements and premises.
- Extents-to-sizes lemma: `gm_plan_sizes` is now proved from `gm_plan_a_sizes` and `gm_plan_b_sizes`.
- Printers: the transposed-A staging of both printers, and the split printer's exact fallback, add the row's batch base `(arow/RB)*SA + arow mod RB`. A tile lies inside one batch.
- Emission identity, against main `5a6ad6cd`:
  - every existing emission is byte-identical: 21 + 7 ordered-tile cases, 19 split cases, the 39 TF32 cases, and the #2 and #6 split-K partials of both passes (evidence/corpus-457.json);
  - the #16 and #18 partials are refused on main and emitted here.

### Native checks

splitk_small.py checks the batched transposed A natively in both printers, against an independent nvcc oracle of the source chain. It covers three split-TF32 cases and three FP32-tile cases: transposed A, or A and B transposed; 2 to 4 slices; 3 to 5 value families; five active (rows, K) pairs. That is 120 launches, and all pass (evidence/splitk-small-457.json):
- **split-TF32 tiles:**
  - guarded outputs stay within the declared budget, using at most 0.080 of the envelope;
  - the 254,976 fallback outputs (unguarded words) are bit-exact;
- **FP32 tiles:** all 641,232 outputs are bit-exact;
- **all launches:** inactive words, 4096-byte guards and inputs are unchanged.

**compute-sanitizer**, on the quick subset (evidence/splitk-sanitizers-457.txt):
- memcheck: 0 errors;
- racecheck: 0 hazards;
- synccheck: 0 errors;
- initcheck: 0 kernel-attributed reports. Its 8,017 reports are all host-API reads of PyTorch device-to-device copies.

### Slices

[splitk.py](splitk.py) runs the #445 pipeline. The `partials` stage is the split-TF32 body over the batched transposed A, scheduled as `contraction.split_tf32_mma [216]`, a declared budget stage. The `reduce` stage is the exact ordered fold of #425.

The single chain (`S = 1`, #445) misses `allclose` at 1.47× its bound. A sweep on seed 731 (evidence/splitk-results-457.json, `slice_sweep`):

| L1 | S | Ratio to the allclose bound (vs eager) | KDSL ms | Speedup |
|---|---:|---:|---:|---:|
| #16 | 2 | 0.761 | 5.08 | 1.79 |
| #16 | **4** | **0.383** | **4.90** | **1.87** |
| #16 | 8 | 0.195 | 5.00 | 1.84 |
| #18 | 2 | 0.789 | 5.35 | 1.49 |
| #18 | **4** | **0.420** | **5.11** | **1.58** |
| #18 | 8 | 0.235 | 5.27 | 1.53 |

`S = 2` passes, with less than 25% margin. **`S = 4`** is the smallest S that leaves at least 2× margin on both seeds, and it is also the fastest. Its partials have 2,048 output tiles for 216 persistent blocks, and its workspace is 128 MiB.

### Results

**Setup.** A100 GPU 1 under the timing lock, original shapes and the pinned `get_inputs`: A, then B, from one CPU generator per seed. Inputs are never written to disk. Medians in ms are over 33 interleaved resident samples per operation and scope. The baseline is the faster of eager and warmed `torch.compile`, with `allow_tf32 = False`; eager is faster in every row.

| L1 | Seed | KDSL | eager | compile | Speedup: device / queued / graph / graph-queued | Ratio to allclose | Label |
|---|---|---:|---:|---:|---|---:|---|
| #16 | 731 | 4.903 | 9.185 | 9.287 | 1.873 / 1.880 / 1.868 / 1.877 | 0.383 | **win, certified to a proved bound (9.19× the tolerance)** |
| #16 | 42 | 4.954 | 9.220 | 9.342 | 1.861 / 1.870 / 1.877 / 1.876 | 0.382 | **win, certified to a proved bound (9.19× the tolerance)** |
| #18 | 731 | 5.110 | 8.091 | 8.160 | 1.583 / 1.574 / 1.581 / 1.575 | 0.420 | **win, certified to a proved bound (9.19× the tolerance)** |
| #18 | 42 | 5.108 | 8.090 | 8.185 | 1.584 / 1.570 / 1.577 / 1.575 | 0.420 | **win, certified to a proved bound (9.19× the tolerance)** |

**Checks on every run:**
- public intake, the registered schedules of both stages, a fresh replay in a separate process and receipt-bound cubins;
- every workspace word is within the proved envelope of its slice (`sg_guarded_output_error`), using at most 0.045 of it;
- every output bit equals the FP32 left-to-right sum of the native workspace (the exact reduce stage);
- `allclose` passes against eager and against `torch.compile`;
- inputs and 4096-byte guards are unchanged;
- a post-timing complete check from a poisoned output passes.

Against FP64, KDSL's largest error is 0.081 on both problems; eager's is 0.0032 (#16) and 0.014 (#18).

### Numerical policy (`stp_splitk_bound`, #451)

[NumericalPolicy.v](../../../../../src/policies/kernelbench_split_tf32/NumericalPolicy.v) adds the following, with 0 library axioms and the device premise `a100_mma_tf32_numerical_conformance`:
- **`stp_splitk_bound_indexed`.** The #451 composition, for any partials shape whose workspace row `q*M + i` reads the A word `ia i (q*KS+k)` and the B word `ib (q*KS+k) c`: each slice's envelope plus the ordered fold of the S workspace words (`policy_add_fold_error`).
- **`stp_t_stage_shape` and `stp_t_stage_indices`.** The #16 and #18 partials stage, with `ia i k = k*M + i`, and `ib k c = k*N + c` (#16) or `c*K + k` (#18).
- **`stp_p16_p18_nonnegative`** (S = 4, KS = 2048, from `stp_t_splitk_nonnegative` and `stp_k2048_constants`).
  - **What is assumed.** Every A and B word of the output is a finite FP32 word in [0, 2^55], and `Σ xy ≤ 2^120`.
  - **Result.** `|C − exact| ≤ 9.192e-4·|exact| + 1e-18`.

**Ratio to `1e-4 + 1e-4·|exact|`.** The worst output on the pinned inputs, with FP64 exact products (`policy` in the results), is **9.19** on both seeds of both problems. The result is certified to this proved bound, 9.19× the evaluator's tolerance; the measured error is 0.38 (#16) and 0.42 (#18) of the tolerance.
