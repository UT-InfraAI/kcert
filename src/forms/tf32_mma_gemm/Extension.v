(** [contraction.tf32_mma_gemm/v1]: an ordered GEMM source with a row-major
    A or an unbatched transposed A (#1333: A[k*P + r], the NT and TT layouts), a row-major or transposed B, possibly batched rows (#425; a batched A is
    the K slices of a split-K partials source) and no mask or a triangular mask (#1334: the source stores
    [select (c >= r), dot, +0] or [select (c <= r), dot, +0], KernelBench L1 #14 and #15), whose K step spells
    the single-TF32 product explicitly, [ar = rna(a)], [br = rna(b)]
    ([tf32-rna/v1] integer graph), then one FP32 FMA [fma(ar, br, acc)] from
    [+0] (the source of [contraction.tf32_wgmma], #581), keeps its exact
    scalar reference through the proved [loop.map_output_folds] mapping, with
    [grid] persistent blocks of [128] threads by default. The checked A100
    [tail-128x128] schedule uses eight warps for long-pitch TN split partials;
    [steady-peel] retains the four warps; the opt-in [wide-128x256] schedule (#1362) prints a 128 x 256 tile
    of eight 64 x 64 warps (blocks of 256 threads) for long-pitch TN split partials of at least 256 columns. [staged-cs] (#1339) keeps the default tile and stores a fully
    owned 128 x 128 tile through shared memory with [st.global.cs.v4]. The opt-in [small-64x64w2] schedule (#1472 S2)
    prints a 64 x 64 tile of two 64 x 32 warps (blocks of 64 threads) for unmasked sources of at least 64 rows and
    columns whose batches (if batched) have rows that 64 divides. The default tile is 128 x 128, or 128 x 64 for a
    source of fewer than 128 columns (at least 64).

    The integer is the persistent grid (1 to 65535). The pass changes no
    meaning: the stage is exact. Native emission selects the pipelined A100
    tensor-core kernel of emit/Tf32MmaGemmPrinter.v only in a session bound to
    the policy [a100-tf32-mma/v1]; its numerical refinement
    ([source_api_tf32_mma_gemm_refinement]) carries the device premise
    [a100_mma_tf32_numerical_conformance] as a hypothesis. Every other source,
    and every strict session, is unchanged. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import OrderedTileGemm SplitTf32Gemm Tf32MmaGemm Tf32MmaGemmUnguarded.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceFamily.
From Kcert.Analyses Require Import memory.NativeIndexBounds.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmRecipe.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition tm_requestb parameters := match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [],[grid],names=>match tm_parse_schedule names with Some _=>(0<?grid)&&(grid<=?65535) | None=>false end
  | _,_,_=>false end.
Definition tm_request_grid parameters := match parameter_integers parameters with [grid]=>grid | _=>1 end.
(** The source plan: the checked GEMM template with the single-TF32 body, a
    row-major A (possibly batched) or an unbatched transposed A whose rows fit its pitch, no mask or a triangular mask, caller bounds on [rows] and [kact] with
    [kact <= tm_free_kact_limit] (the guard-free chain limit, 2^16; native emission without value premises still requires [kact <= tm_kact_limit]), and a valid printed tile ([tm_tile_of], or the small tile of [small-64x64w2], #1472) for the row capacity and columns. The request then requires the tile of its own schedule: a source only the small tile accepts (fewer than 128 rows, or 64 rows per batch) is refused for every other schedule, as before. *)
Definition tm_source_plan (parameters:list (nat*runtime_type)) schema body : option gt_shape :=
  match wf_describe body with
  | Some syntax=>let ids:=gm_propose syntax in let arith:=gm_arith_of syntax in let f:=gm_form_of syntax in
    match gm_source_dims f syntax ids with
    | Some d=>if gm_source_checkb f arith syntax ids d && negb (gf_at f && (gf_batched f || gf_ab f)) then
      match wf_parameter_position parameters (wf_rows syntax),wf_parameter_position parameters (wf_count syntax) with
      | Some rows_position,Some count_position=>
        match native_index_upper Index64 (map snd parameters) schema rows_position,
          native_index_upper Index64 (map snd parameters) schema count_position with
        | Some rows_upper,Some count_upper=>
          let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;
            gt_operands:=tm_layout (gm_layout f d);gt_mask:=gm_mask_of syntax|} in
          if tm_shape_validb s && (sg_tile_validb s (tm_tile_of s) || sg_tile_validb s tm_small_tile) &&
            (count_upper-1<=?Z.of_nat tm_free_kact_limit) &&
            (if gf_at f then rows_upper-1<=?tc_fast_z (gmd_pitch d) else count_upper-1<=?tc_fast_z (gmd_pitch d)) &&
            (if gf_bt f then count_upper-1<=?tc_fast_z (gmd_bpitch d) else true) then Some s else None
        | _,_=>None end
      | _,_=>None end
      else None
    | None=>None end
  | None=>None end.
(** The mapped stage: [loop.map_output_folds] over the outer site with
    [grid] blocks of [threads]. *)
Definition tm_map_stage target source selector schema (serial:checked_serial_source target source selector schema)
  (parameters:pass_parameters) (threads:Z) : option (source_step target source selector schema (SerialSourceStage serial)) :=
  match warp_fold_outer_site source with
  | Some site=>checked_output_fold_extension target source selector schema (SerialSourceStage serial)
    {|parameter_sites:=[site];parameter_integers:=[tm_request_grid parameters;threads];parameter_strings:=[]|}
  | None=>None end.
Definition checked_tf32_mma_gemm_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (tm_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
  destruct (tm_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|];[|exact None].
  destruct (tm_parse_schedule (parameter_strings parameters)) as [schedule|];[|exact None].
  destruct (match schedule with TmDefault=>true | _=>String.eqb (selection_architecture (selected_identity target)) "sm_80" end);[|exact None].
  destruct (tm_schedule_eligibleb schedule false s && sg_tile_validb s (tm_schedule_tile schedule s));[|exact None].
  exact (tm_map_stage target source selector schema serial parameters
    (Z.of_nat (gt_threads (tm_schedule_tile schedule s)))).
Defined.
Definition tf32_mma_gemm_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.tf32_mma_gemm";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_tf32_mma_gemm_extension _ _ _ _ checked parameters|}.
Theorem tf32_mma_gemm_refuses_malformed : forall target source selector schema checked parameters,
  tm_requestb parameters=false -> checked_tf32_mma_gemm_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed;unfold checked_tf32_mma_gemm_extension.
  destruct checked;[|reflexivity];rewrite Malformed;reflexivity.
Qed.
(** Every source outside the single-TF32 GEMM template is refused. *)
Theorem tf32_mma_gemm_refuses_other_sources : forall target source selector schema serial parameters,
  tm_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  checked_tf32_mma_gemm_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters Other;unfold checked_tf32_mma_gemm_extension.
  destruct (_ && _);[|reflexivity];rewrite Other;reflexivity.
Qed.
