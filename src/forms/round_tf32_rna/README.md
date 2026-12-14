# Round FP32 FMA operands to TF32 (`round_tf32_rna`, policy `tf32-rna/v1`)

Every workload starts from one strict-FP32
`pipeline.mlir`; a schedule opts a single contraction stage into TF32 operand rounding, and the certificate carries
a proved per-output budget against the FP32 source.

## The rewrite (`Rewrite.v`)

`round_tf32_rna_source` takes the path of one strict FP32 `math.fma` (empty fast-math flags) and

- inserts, before it, the seven-instruction `tf32-rna/v1` integer graph for each multiplicand
  (`bitcast`, `andi 0x7fffffff`, `cmpi ugt 0x7f800000`, `addi 0x1000`, `andi 0xffffe000`, `select 0x7fc00000`, `bitcast`);
- makes the FMA read the two rounded words;
- prepends the five `i32` word constants to the function body.

All generated identities are above the function's identity scan. On the GEMM template this turns the `GtFma`
body into the `GtTf32` body that `contraction.tf32_mma_gemm` accepts.

## Why a program rewrite and not an in-session pass

The native TF32 refinement (`source_api_tf32_mma_gemm_refinement`) and its printer (`gm_origin_matchesb`) speak
about the session's admitted original, and `a100-tf32-mma/v1` binds as the exact policy (limit `RecipeZero`). An
approximate step inside that session would have to change the protected printer and the policy binding. Instead the
rounding is a 1 -> 1 `expand` family (`via="round_tf32_rna"`), synthesized by Coq like Winograd's direct mode: the
rounded module is re-admitted (`reintake_serial_source`) as the stage's new original, so `contraction.tf32_mma_gemm`
and its native proof apply unchanged.

## What is proved

1. `analyses/numerics/Tf32RnaChainRounding.v` (word level). `rna_chain_rounding`: for finite raw words with
   `tc_smallb` and room (`rna_chain_roomb`), both chains are finite and
   `|units(chain fma(a,b)) - units(chain fma(rna a, rna b))| <= rna_chain_budget`, by the triangle
   raw chain -> exact sum (`tf32_chain_error_within`), exact sum -> rounded exact sum (`sw_rna_error` per operand),
   rounded exact sum -> rounded chain (`tf32_chain_error_within`). The budget is computed from the raw words only.
   `rna_chain_room_premised`: `kact <= 2^16` and `|units| <= 2^203` (implied by the `|x| < 2^54` premise) give room.
2. `forms/round_tf32_rna/Output.v`. `rna_gemm_output`: per output, under `tm_words_in_range` on A and B and
   `kact <= 2^16`, the `GtTf32` word is within `rna_gemm_budget` of the `GtFma` word (`floating_budget_equiv`).
3. `forms/round_tf32_rna/Refinement.v` (stage level). `rna_stage_refinement`: for a checked pair
   (`rna_pair_facts`: same GEMM template except the arithmetic, same parameters, output apart from inputs, contract
   bounds on rows and `kact <= 2^16`, sizes, power-54 premises on A and B), every caller of the FP32 stage that
   satisfies the value premises gets, from both stages, the caller memory with the active outputs replaced by the
   FP32 and the rounded words respectively, and the two words of every active output are within `rna_gemm_budget`.
4. `forms/round_tf32_rna/Candidate.v`. `rna_check` re-admits a given module with the original's contract and
   decides every field of `rna_pair_facts` on it. `rna_prepare` (and `rna_prepare_auto`, which tries each FMA path)
   synthesizes the rounded module and runs `rna_check` on it.
5. `core/ProgramExpandRoundTf32Rna.v`. `program_expand_round_tf32_rna_check` runs `rna_check` on the admitted
   candidate module that enters the program (after printing, re-parsing and renaming the kernel), so it does not
   trust the synthesis; `program_expand_round_tf32_rna_check_sound` returns its `rna_pair_facts`.
6. `numerics/output/RoundTf32RnaComposition.v`. `rna_a100_tf32_mma_outputs`: after `contraction.tf32_mma_gemm`
   on the rounded stage, every native output word is within
   `rna_gemm_budget + max 0 tm_output_budget` of the strict FP32 source word (`floating_budget_trans`, the
   word-level form of `numerical_stage_refines_trans`).

All of these use only the four admitted foundations (`classic`, `sig_not_dec`, `sig_forall_dec`,
`functional_extensionality_dep`).

## Not in `NumericalCatalog.v`

`NumericalCatalog.v` registers exact serial-to-serial steps only, and `numerical_stage_refines` quantifies over every
caller with no value premises; operand rounding has no finite budget for NaN/Inf or huge inputs. The rounding
refinement is therefore stated conditionally on the stage's `finite-magnitude` premises (which the native TF32 route
already requires and checks at confirmation time) and composed at the output-word level.

## Use

```python
s = Session(mlir, contract, target="a100@v0", allowed_policies=("exact", "tf32-rna/v1", "a100-tf32-mma/v1"))
s = s.expand(stage, via="round_tf32_rna")                       # policy tf32-rna/v1
s = s.lower(f"{stage}_tf32_rna", "contraction.tf32_mma_gemm", at=[], integers=[4], policy="a100-tf32-mma/v1")
s.summary()["stages"][0]["relation"]                             # "tf32-rna/v1+a100-tf32-mma/v1"
```

The contract must carry `finite-magnitude` premises of power at most 54 on A and B and bound `kact` by `2^16`.
A stage that should stay exact FP32 is simply not expanded.
