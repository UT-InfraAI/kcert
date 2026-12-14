(** * Guard-free TF32 convolution under contract value premises (#462).
    [source_api_tf32_conv_premised_refinement] has the hypotheses of
    [source_api_tf32_conv_refinement] and two more: the contract's value premises
    hold on the caller, and they discharge the guard ([tg_premises_dischargeb]:
    the recipe's input and weight arguments each carry "every word finite with
    |x| < 2^B", [B <= 56]). Then the guard holds on every tile, and the
    guard-free machine ([Tf32ConvUnguarded]) has the guarded machine's
    guarantees: a finished run exists, and every maximal run is finished and
    publishes exactly one word per output, the bias epilogue of a chain within
    [tg_output_budget] FP32 units of the source chain.

    The result is "correct for callers in R", where R is the stated premises. A
    caller outside R has no guarantee from this theorem; [source_api_value_premises_check]
    is the host-side check that refuses such a caller before launch. *)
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
Import ListNotations.
From Kcert.Spec.machine Require Import Tf32ConvUnguarded.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Emit Require Import Tf32ConvPlan.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement.
Import ListNotations.

(** The host-side premise check of a caller of a session, with the session's own load. *)
Definition source_api_value_premises_check target values entries premises :=
  check_value_premises (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
Theorem source_api_value_premises_check_sound : forall target values entries premises,
  source_api_value_premises_check target values entries premises=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
Proof. intros;apply check_value_premises_sound;assumption. Qed.
Definition source_api_half_value_premises_check target values entries premises :=
  check_half_value_premises (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
Theorem source_api_half_value_premises_check_sound : forall target values entries premises,
  source_api_half_value_premises_check target values entries premises=true ->
  half_value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
Proof. intros;apply check_half_value_premises_sound;assumption. Qed.
Definition source_api_normal_premises_check target values entries premises :=
  check_normal_premises (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
Theorem source_api_normal_premises_check_sound : forall target values entries premises,
  source_api_normal_premises_check target values entries premises=true ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
Proof. intros;apply check_normal_premises_sound;assumption. Qed.
Definition source_api_split_normal_premises_check target values entries premises :=
  check_split_normal_premises (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
Theorem source_api_split_normal_premises_check_sound : forall target values entries premises,
  source_api_split_normal_premises_check target values entries premises=true ->
  split_normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises.
Proof. intros;apply check_split_normal_premises_sound;assumption. Qed.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
Theorem source_api_tf32_conv_premised_refinement_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tg_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  tg_premises_dischargeb premises function=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (forall t,tg_guardb s g w x t=true) /\
  (exists actions state,tg_run_native native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run_native native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step_native native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview bview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native premises Conforming Responds original Selected
    BoundPlan Input Discharge Premises Normals s g grid cfg context memory.
  destruct (tg_conv_refinement_views_at params Admissible target session bits sites source function plan values entries native Conforming Responds
    Selected BoundPlan Input) as [recipe [rows [output_view [xview [wview [bview [allocation [final
      [Index [Recipe [InputArgument [WeightArgument [Execute [Present [Bytes Machine]]]]]]]]]]]]]]].
  rewrite Index in Premises,Normals.
  unfold tg_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
  apply Bool.andb_true_iff in Discharge as [InputCovered WeightCovered].
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovered WeightArgument) as W.
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovered InputArgument) as X.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals WeightCovered WeightArgument) as WN.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals InputCovered InputArgument) as XN.
  cbv zeta in Machine;destruct Machine as [Exists Maximal].
  exists rows,output_view,xview,wview,bview,allocation,final.
  split;[exact Execute|split;[exact Present|split;[exact Bytes|]]].
  cbv zeta;split;[|split].
  - intros t;apply tg_guard_discharged;assumption.
  - destruct Exists as [actions [state [Run Done]]].
    exists actions,state;split;[apply (tg_run_discharged native s g rows grid _ _ _ W X WN XN);exact Run|exact Done].
  - intros actions state Run Stuck.
    apply (Maximal actions state);[apply (tg_run_discharged native s g rows grid _ _ _ W X WN XN);exact Run|].
    intros action next Step;apply (Stuck action next);apply (tg_step_discharged native s g rows grid _ _ _ W X WN XN);exact Step.
Qed.
Theorem source_api_tf32_conv_premised_refinement : forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tg_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  tg_premises_dischargeb premises function=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (forall t,tg_guardb s g w x t=true) /\
  (exists actions state,tg_run_native native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run_native native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step_native native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview bview rows state).
Proof. exact (source_api_tf32_conv_premised_refinement_at _ a100_tc_profile_admissible). Qed.

(** The guard-free kernel the premised selection prints ([tgp_guard_free], emit/Tf32PremisedPrinter.v) has the
    guarantees above: its plan is the generalized plan of the same stage, selected only when the premises
    discharge the guard. *)
Theorem source_api_tf32_conv_guard_free_refinement_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function
  plan values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tg_premised_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  tgp_guard_free plan=true /\
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (forall t,tg_guardb s g w x t=true) /\
  (exists actions state,tg_run_native native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run_native native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step_native native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related_at params s cfg context memory xview wview bview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native premises Conforming Responds original Selected
    BoundPlan Input Premises Normals.
  destruct (tg_premised_plan_base _ _ _ _ _ _ _ Selected) as [Discharge [base [Base ->]]].
  split;[reflexivity|].
  exact (source_api_tf32_conv_premised_refinement_at params Admissible target session bits sites source function base values entries native premises
    Conforming Responds Base BoundPlan Input Discharge Premises Normals).
Qed.
Theorem source_api_tf32_conv_guard_free_refinement : forall target (session:source_session target) bits sites source function
  plan values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tg_premised_plan_of premises (Some original) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  tgp_guard_free plan=true /\
  let s:=tgp_shape plan in let g:=tgp_geometry plan in let grid:=tgp_grid plan in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  exists rows output_view xview wview bview allocation final,
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (tg_value_payload s cfg context memory xview wview bview) (seq 0 (rows*tg_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  let e:=tc_view_words cfg context memory bview in
  (forall t,tg_guardb s g w x t=true) /\
  (exists actions state,tg_run_native native s g rows grid w x e actions tg_initial state /\ tg_finished s g rows grid state) /\
  (forall actions state,tg_run_native native s g rows grid w x e actions tg_initial state ->
    (forall action next,~tg_step_native native s g rows grid w x e action state next) ->
    tg_finished s g rows grid state /\ tg_outputs_related s cfg context memory xview wview bview rows state).
Proof. exact (source_api_tf32_conv_guard_free_refinement_at _ a100_tc_profile_admissible). Qed.
