(** * The pre-rounded, flag-gated TF32 convolution refines the source under its flagged premises (design G2).
    For every caller accepted by the original contract of a stage that requested [kcert.window_prerounded]
    ([tp_native_plan_of]) and whose input and weight views carry the two flagged premises of its kernel
    ([tp_flags_checkb]: the flag at the last element of each view; spec/problem/ValuePremise.v):
    - the source run writes the declared word of every output and nothing else;
    - the flag-gated machine (spec/machine/Tf32ConvFlagged.v) has a finished run;
    - every maximal run of it is finished and publishes exactly one word per output, within [tg_output_budget]
      FP32 units of the source chain over the words the stage read.
    With both flags set the premises make every word a tf32-rna/v1 fixed point below the guard limit, and the
    machine's runs are the guarded machine's (analyses/tf32conv/Tf32ConvFlaggedRuns.v, [tf_run_iff]); with a
    flag clear they are the guarded machine's by definition. The flagged premises are hypotheses: a caller
    outside them has no guarantee from this theorem. In a pipeline they are established by the exact stages that
    write the views; that link is at the trust boundary (bench/problems/kernelbench_conv_standard/tf32_prerounded.py
    checks it natively). Composed with the pre-rounding stage, the source chain and the budget over the
    workspaces are those over the caller's words (analyses/numerics/Tf32ConvPrerounded.v).

    The device premises are hypotheses, never axioms. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvShape Tf32ConvWindow Tf32ConvEvent Tf32ConvKernel Tf32ConvValues Tf32ConvRecipe Tf32ConvOutput Tf32ConvRuns.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Spec.machine Require Import Tf32ConvFlagged.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32conv Require Import Tf32ConvFlaggedRuns.
From Kcert.Core Require Import MixedSourcePipeline.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement Tf32PipelineStage.
Import ListNotations.

(** The two flagged premises of the kernel, on the caller's views, as the machine reads them. *)
Lemma tp_views_flagged : forall cfg context memory values flags plan recipe xview wview,
  tp_flags_checkb flags plan recipe=true ->
  flag_premises_valid Index64 cfg (execution_access_context context) memory values flags ->
  argument_view values (tgr_input_position recipe)=Some xview -> argument_view values (tgr_weight_position recipe)=Some wview ->
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  tf_flaggedb w x (tp_flag_w plan) (tp_flag_x plan)=true -> tf_words_flagged w /\ tf_words_flagged x.
Proof.
  intros cfg context memory values flags plan recipe xview wview Flags Premises XAt WAt w x Set_.
  unfold tp_flags_checkb in Flags.
  destruct flags as [|fx [|fw [|]]];try discriminate.
  repeat rewrite Bool.andb_true_iff in Flags;destruct Flags as [[[Ax Ix] Aw] Iw].
  apply Nat.eqb_eq in Ax,Aw;apply Z.eqb_eq in Ix,Iw.
  unfold flag_premises_valid in Premises;rewrite Forall_forall in Premises.
  unfold tf_flaggedb in Set_;apply Bool.andb_true_iff in Set_ as [Sw Sx].
  split.
  - apply (tf_premise_words _ _ _ values fw wview (Premises fw ltac:(right;left;reflexivity)));
      [rewrite Aw;exact WAt|rewrite Iw;lia|rewrite Iw,Nat2Z.id;exact Sw].
  - apply (tf_premise_words _ _ _ values fx xview (Premises fx ltac:(left;reflexivity)));
      [rewrite Ax;exact XAt|rewrite Ix;lia|rewrite Ix,Nat2Z.id;exact Sx].
Qed.

Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Theorem source_api_tf32_conv_prerounded_refinement_at : forall params,tc_profile_admissible params ->
  forall target (session:source_session target) bits sites source function plan values entries native flags,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tp_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tp_flags_checkb flags plan recipe=true ->
  flag_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values flags ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tf_run native s g rows grid w x x (tp_flag_w plan) (tp_flag_x plan) actions tg_initial state /\
    tg_finished s g rows grid state) /\
  (forall actions state,tf_run native s g rows grid w x x (tp_flag_w plan) (tp_flag_x plan) actions tg_initial state ->
    (forall action next,~tf_step native s g rows grid w x x (tp_flag_w plan) (tp_flag_x plan) action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview xview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native flags Conforming Responds original
    Selected BoundPlan Input recipe Recipe Flags Premises s g grid cfg context memory.
  destruct (tp_native_plan_base _ _ _ _ _ _ Selected) as [_ [Base Class]].
  assert (NoBias:tg_bias (tgr_shape recipe)=false).
  { destruct (tg_base_plan_requires_recipe _ _ _ _ _ _ Base) as [_ [found [_ [_ [Found [_ [_ [ShapeIs _]]]]]]]].
    rewrite Recipe in Found;injection Found as <-;rewrite <-ShapeIs.
    unfold tp_classb in Class;repeat rewrite Bool.andb_true_iff in Class.
    destruct Class as [[[[[[_ _] B] _] _] _] _];apply Bool.negb_true_iff;exact B. }
  destruct (source_api_tf32_conv_refinement_views_base_at params Admissible target session bits sites source function plan values entries
    native Conforming Responds Base BoundPlan Input recipe Recipe NoBias)
    as [rows [output_view [xview [wview [allocation [final [RowsAt [XAt [WAt [OAt [Execute [Present [Bytes Machine]]]]]]]]]]]]].
  rewrite (tp_plan_index _ _ _ _ _ _ _ Selected) in Premises.
  pose proof (tp_views_flagged _ _ _ _ _ _ _ _ _ Flags Premises XAt WAt) as Words.
  exists rows,output_view,xview,wview,allocation,final.
  do 7 (split;[assumption|]);cbv zeta;idtac.
  destruct Machine as [Exists Maximal].
  split.
  - destruct Exists as [actions [state [Run Finished]]].
    exists actions,state;split;[apply (tf_run_iff native _ _ _ _ _ _ _ _ _ Words);exact Run|exact Finished].
  - intros actions state Run Stuck.
    apply (Maximal actions state);[apply (tf_run_iff native _ _ _ _ _ _ _ _ _ Words);exact Run|].
    intros action next Step;apply (Stuck action next),(tf_step_iff native _ _ _ _ _ _ _ _ _ Words);exact Step.
Qed.
Theorem source_api_tf32_conv_prerounded_refinement : forall target (session:source_session target) bits sites source function plan
  values entries native flags,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tp_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  forall recipe,tg_check_recipe function=Some recipe -> tp_flags_checkb flags plan recipe=true ->
  flag_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values flags ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (tgr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tgr_input_position recipe)=Some xview /\
  argument_view values (tgr_weight_position recipe)=Some wview /\
  argument_view values (tgr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview xview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (exists actions state,tf_run native s g rows grid w x x (tp_flag_w plan) (tp_flag_x plan) actions tg_initial state /\
    tg_finished s g rows grid state) /\
  (forall actions state,tf_run native s g rows grid w x x (tp_flag_w plan) (tp_flag_x plan) actions tg_initial state ->
    (forall action next,~tf_step native s g rows grid w x x (tp_flag_w plan) (tp_flag_x plan) action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview xview rows state).
Proof. exact (source_api_tf32_conv_prerounded_refinement_at _ a100_tc_profile_admissible). Qed.
