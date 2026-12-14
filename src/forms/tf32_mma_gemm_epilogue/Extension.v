(** [contraction.tf32_mma_gemm_epilogue/v1]: an ordered GEMM source with the
    single-TF32 body of [contraction.tf32_mma_gemm] (a row-major A, possibly
    batched, a row-major or transposed B) whose fold result passes through a
    general straight-line strict-FP32 epilogue before its single store
    (analyses/split_tf32/Tf32MmaGemmEpilogueRecipe.v; the epilogue language of
    the ordered FP32 GEMM epilogue, GemmEpilogueTemplate.v), keeps its exact
    scalar reference through the proved [loop.map_output_folds] mapping, with
    [grid] persistent blocks of [128] threads. The optional A100 [steady-peel]
    schedule keeps the same geometry and publishes the same epilogue.

    The integer is the persistent grid (1 to 65535). The pass changes no
    meaning: the stage is exact. Native emission for a handle this pass
    produced, in a session bound to [a100-tf32-mma/v1], prints the kernel of
    emit/Tf32MmaGemmPrinter.v with the source's epilogue at both output
    stores (emit/Tf32MmaGemmEpiloguePrinter.v); its numerical refinement
    ([source_api_tf32_mma_gemm_epilogue_refinement]) carries the device premise
    [a100_mma_tf32_numerical_conformance] as a hypothesis.

    The request [[grid; W]] ([tmp_requestb], #1343, W in 16, 32, 64) admits the two-nest source of
    analyses/split_tf32/Tf32MmaGemmPartialsRecipe.v instead: the GEMM epilogue nest followed by the GroupNorm moment
    partials of its stored words into a partials view P. No output-fold mapping admits the second nest, so the step
    keeps the serial source (complete-memory refinement by reflexivity) and native emission prints the guard-free
    partials kernel at the requested grid (emit/Tf32MmaGemmPartialsPlan.v). The pass requires the contract to
    separate P from every other pointer argument. Every request the earlier pass admitted ([[grid]] and its
    schedules) is decided exactly as before. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import OrderedTileGemm SplitTf32Gemm Tf32MmaGemm Tf32MmaGemmUnguarded.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceFamily.
From Kcert.Analyses Require Import memory.NativeIndexBounds base.NativeArgumentSeparation.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmEpilogueTemplate.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmRecipe Tf32MmaGemmEpilogueRecipe Tf32MmaGemmPartialsRecipe.
From Kcert.Spec.machine Require Import Tf32MmaGemmPartials.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
From Kcert.Forms.tf32_mma_gemm Require Import Extension.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

(** The source plan: the checked epilogue template with the single-TF32 body, caller bounds on [rows] and
    [kact] with [kact <= tm_free_kact_limit] (the guard-free chain limit, 2^16; native emission without value premises still requires [kact <= tm_kact_limit]), and a valid printed tile for the row capacity. *)
Definition te_source_plan (parameters:list (nat*runtime_type)) schema body : option gt_shape :=
  match te_check_source parameters schema body with
  | Some (syntax,ids,arith,d,positions,epilogue,views)=>
    let f:=gm_form_of syntax in
    match native_index_upper Index64 (map snd parameters) schema (gpos_rows positions),
      native_index_upper Index64 (map snd parameters) schema (gpos_count positions) with
    | Some rows_upper,Some count_upper=>
      let s:={|gt_rows_cap:=Z.to_nat (rows_upper-1);gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;
        gt_operands:=gm_layout f d;gt_mask:=GtMaskNone|} in
      if tm_shape_validb s && sg_tile_validb s tm_print_tile &&
        (count_upper-1<=?Z.of_nat tm_free_kact_limit) &&
        (count_upper-1<=?tc_fast_z (gmd_pitch d)) &&
        (if gf_bt f then count_upper-1<=?tc_fast_z (gmd_bpitch d) else true) then Some s else None
    | _,_=>None end
  | None=>None end.

(** The partials request: a grid and an admitted width, no sites or strings. *)
Definition tmp_requestb parameters := match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [],[grid;width],[]=>(0<?grid)&&(grid<=?65535)&&(Z.eqb width 16||Z.eqb width 32||Z.eqb width 64)
  | _,_,_=>false end.
Definition tmp_request_width parameters := match parameter_integers parameters with [_;width]=>Z.to_nat width | _=>0%nat end.
Lemma tmp_requestb_not_tm : forall parameters,tmp_requestb parameters=true -> tm_requestb parameters=false.
Proof.
  intros parameters Partials;unfold tmp_requestb,tm_requestb in *.
  destruct (parameter_sites parameters);[|discriminate].
  destruct (parameter_integers parameters) as [|grid [|width [|]]];try discriminate;reflexivity.
Qed.

(** The two-nest source plan: the recipe at the width, P separated by the contract from every other pointer argument,
    and the epilogue source plan of nest 1. *)
Definition tmp_source_plan (parameters:list (nat*runtime_type)) schema body (W:nat) : option gt_shape :=
  match tmp_source_recipe W parameters body,tmp_split body with
  | Some (_,_,_,ppos),Some (gemm,_)=>
    if native_argument_noaliasb (map snd parameters) schema ppos then te_source_plan parameters schema gemm else None
  | _,_=>None end.

Definition checked_tf32_mma_gemm_epilogue_extension target source selector schema
  (checked:checked_source_stage target source selector schema) (parameters:pass_parameters)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (tmp_requestb parameters).
  { (* #1343: the serial two-nest source, kept as written *)
    destruct (match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
    destruct (tmp_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
      (checked_body _ _ _ _ (SerialSourceStage serial)) (tmp_request_width parameters)) as [s|];[|exact None].
    exact (Some {|step_source:=source;step_checked:=SerialSourceStage serial;step_parameters:=eq_refl;
      step_refinement:=checked_source_refinement_refl _ _ _ _ (SerialSourceStage serial)|}). }
  destruct (tm_requestb parameters && match source_contract_index target with Index64=>true | Index32=>false end);[|exact None].
  destruct (te_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))) as [s|];[|exact None].
  destruct (tm_parse_schedule (parameter_strings parameters)) as [schedule|];[|exact None].
  destruct (match schedule with TmDefault=>true | _=>String.eqb (selection_architecture (selected_identity target)) "sm_80" end);[|exact None].
  destruct (tm_schedule_eligibleb schedule true s && sg_tile_validb s tm_print_tile);[|exact None].
  exact (tm_map_stage target source selector schema serial parameters
    (Z.of_nat (gt_threads (tm_schedule_tile schedule s)))).
Defined.
Definition tf32_mma_gemm_epilogue_extension target selector schema : source_extension target selector schema :=
  {|source_extension_name:="contraction.tf32_mma_gemm_epilogue";source_extension_version:=1;
    source_extension_stage:=NormalizedGpuStage;
    source_extension_apply:=fun source checked parameters=>checked_tf32_mma_gemm_epilogue_extension _ _ _ _ checked parameters|}.

(** The step is the proved output-fold mapping: complete-memory refinement. *)
Theorem tf32_mma_gemm_epilogue_complete_memory : forall target source selector schema checked parameters step,
  checked_tf32_mma_gemm_epilogue_extension target source selector schema checked parameters=Some step ->
  checked_source_refinement target source (step_source _ _ _ _ _ step) selector schema checked (step_checked _ _ _ _ _ step).
Proof. intros;exact (step_refinement _ _ _ _ _ step). Qed.
Theorem tf32_mma_gemm_epilogue_refuses_malformed : forall target source selector schema checked parameters,
  tm_requestb parameters=false -> tmp_requestb parameters=false ->
  checked_tf32_mma_gemm_epilogue_extension target source selector schema checked parameters=None.
Proof.
  intros target source selector schema checked parameters Malformed Partials;unfold checked_tf32_mma_gemm_epilogue_extension.
  destruct checked;[|reflexivity];rewrite Partials,Malformed;reflexivity.
Qed.
(** A partials request whose source is not the checked two-nest source (or whose P the contract does not separate)
    is refused. *)
Theorem tf32_mma_gemm_epilogue_partials_refuses_other_sources : forall target source selector schema serial parameters,
  tmp_requestb parameters=true ->
  tmp_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial)) (tmp_request_width parameters)=None ->
  checked_tf32_mma_gemm_epilogue_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters Partials Other;unfold checked_tf32_mma_gemm_epilogue_extension.
  rewrite Partials;destruct (source_contract_index target);try reflexivity;rewrite Other;reflexivity.
Qed.
(** Every source outside the single-TF32 GEMM epilogue template is refused. *)
Theorem tf32_mma_gemm_epilogue_refuses_other_sources : forall target source selector schema serial parameters,
  tmp_requestb parameters=false ->
  te_source_plan (checked_parameters _ _ _ _ (SerialSourceStage serial)) schema
    (checked_body _ _ _ _ (SerialSourceStage serial))=None ->
  checked_tf32_mma_gemm_epilogue_extension target source selector schema (SerialSourceStage serial) parameters=None.
Proof.
  intros target source selector schema serial parameters Partials Other;unfold checked_tf32_mma_gemm_epilogue_extension.
  rewrite Partials;destruct (_ && _);[|reflexivity];rewrite Other;reflexivity.
Qed.
