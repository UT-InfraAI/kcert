(** * Guard-free TF32 phase-convolution epilogue kernels under contract value premises
    (tf32-input-precondition).
    [source_api_tf32_phase_epilogue_premised_refinement_views] has the hypotheses of
    [source_api_tf32_phase_epilogue_refinement_views] and two more: the contract's value premises
    hold on the caller, and they discharge the guard ([tqe_premises_dischargeb]: the phase recipe's
    input and weight arguments each carry "every word finite with |x| < 2^B", [B <= 56]). Then the
    guard holds on every tile, and the guard-free machine ([Tf32PhaseConvUnguarded]) has the guarded
    machine's guarantees: a finished run exists, and every maximal run is finished and logs one word
    per output related to the source chain; the source run writes the epilogue's word of that chain.
    The guard-free epilogue kernel ([tqef_selected_function], emit/Tf32PhaseEpilogueFreePrinter.v)
    publishes the same epilogue applied to the logged word at its one output store. A caller outside
    the premises has no guarantee from these theorems. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations NormalizedStructured ExecutionOutcome StaticTypes RuntimeTypes FloatingBits.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence I32Subgroup LaunchContext SerialInvocation.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation execution.IterationControl
 memory.NativeIndexBounds execution.StructuredEquality integer.SubgroupNativeOrigin integer.SubgroupCallerViews
 integer.I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput Tf32SourceTemplate Tf32SourceIteration Tf32SourceValues Tf32MmaRecipe.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseShape Tf32PhaseBody Tf32PhaseKernel Tf32PhaseValues Tf32PhaseRecipe Tf32PhaseOutput Tf32PhaseRuns Tf32PhaseEpilogueTemplate Tf32PhaseEpilogueEvent Tf32PhaseEpilogueKernel.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32PhaseConvNumerics.
From Kcert.Numerics.output Require Import Tf32ConvNativeRefinement Tf32PhaseConvNativeRefinement.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan ContractBoundsPrinter SubgroupNativeAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourceWarpFoldAdmission.
From Kcert.Spec.machine Require Import Tf32PhaseConvUnguarded.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseDischarge.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Numerics.output Require Import Tf32PhaseEpilogueNativeRefinement.
Import ListNotations.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].

Theorem source_api_tf32_phase_epilogue_premised_refinement_views_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tqe_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  tqe_premises_dischargeb premises function=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  forall erecipe,tqe_check_recipe function=Some erecipe ->
  let recipe:=tqer_phase erecipe in
  let s:=tqp_shape (tqep_phase plan) in let g:=tqp_geometry (tqep_phase plan) in let grid:=tqp_grid (tqep_phase plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tqe_recipe_word cfg context memory values s erecipe in
  exists rows output_view xview wview allocation final,
  nth_error values (tqr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tqr_input_position recipe)=Some xview /\
  argument_view values (tqr_weight_position recipe)=Some wview /\
  argument_view values (tqr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (word idx (tq_value_word s cfg context memory xview wview idx))) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (forall t,tq_guardb s g w x t=true) /\
  (exists actions state,tq_run_native native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run_native native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step_native native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related_at params s cfg context memory xview wview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native premises Conforming Responds original Selected
    BoundPlan Input Discharge Premises Normals erecipe ERecipe recipe s g grid cfg context memory word.
  destruct (source_api_tf32_phase_epilogue_refinement_views_at params Admissible target session bits sites source function plan values entries
    native Conforming Responds Selected BoundPlan Input erecipe ERecipe) as [rows [output_view [xview [wview [allocation [final
      [RowsArgument [InputArgument [WeightArgument [OutputArgument [Execute [Present [Bytes Machine]]]]]]]]]]]]].
  destruct (tqe_premises_discharge_covers _ _ _ Discharge ERecipe) as [InputCovered WeightCovered].
  destruct (tqe_native_plan_requires_recipe _ _ _ _ _ _ Selected) as [original' [found [Origin [Bits _]]]].
  assert (Index:source_contract_index target=Index64).
  { injection Origin as <-.
    destruct (tqe_native_plan_requires_recipe _ _ _ _ _ _ Selected)
      as [o [f [O [_ [_ [Matches _]]]]]];injection O as <-.
    unfold tq_origin_matchesb in Matches;destruct (subgroup_origin_index _) eqn:I;[discriminate|exact I]. }
  rewrite Index in Premises,Normals.
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises WeightCovered WeightArgument) as W.
  pose proof (tg_premise_words_small _ _ _ _ _ _ _ Premises InputCovered InputArgument) as X.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals WeightCovered WeightArgument) as WN.
  pose proof (tg_premise_words_normal _ _ _ _ _ _ _ Normals InputCovered InputArgument) as XN.
  cbv zeta in Machine;destruct Machine as [Exists Maximal].
  exists rows,output_view,xview,wview,allocation,final.
  split;[exact RowsArgument|split;[exact InputArgument|split;[exact WeightArgument|split;[exact OutputArgument|]]]].
  split;[exact Execute|split;[exact Present|split;[exact Bytes|]]].
  cbv zeta;split;[|split].
  - intros t;apply tq_guard_discharged;assumption.
  - destruct Exists as [actions [state [Run Done]]].
    exists actions,state;split;[apply (tq_run_discharged native s g rows grid _ _ W X WN XN);exact Run|exact Done].
  - intros actions state Run Stuck.
    apply (Maximal actions state);[apply (tq_run_discharged native s g rows grid _ _ W X WN XN);exact Run|].
    intros action next Step;apply (Stuck action next);apply (tq_step_discharged native s g rows grid _ _ W X WN XN);exact Step.
Qed.
Theorem source_api_tf32_phase_epilogue_premised_refinement_views : forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tqe_native_plan_of (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  tqe_premises_dischargeb premises function=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  forall erecipe,tqe_check_recipe function=Some erecipe ->
  let recipe:=tqer_phase erecipe in
  let s:=tqp_shape (tqep_phase plan) in let g:=tqp_geometry (tqep_phase plan) in let grid:=tqp_grid (tqep_phase plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tqe_recipe_word cfg context memory values s erecipe in
  exists rows output_view xview wview allocation final,
  nth_error values (tqr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tqr_input_position recipe)=Some xview /\
  argument_view values (tqr_weight_position recipe)=Some wview /\
  argument_view values (tqr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (word idx (tq_value_word s cfg context memory xview wview idx))) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (forall t,tq_guardb s g w x t=true) /\
  (exists actions state,tq_run_native native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run_native native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step_native native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related s cfg context memory xview wview rows state).
Proof. exact (source_api_tf32_phase_epilogue_premised_refinement_views_at _ a100_tc_profile_admissible). Qed.

(** The guard-free epilogue kernel the premised selection prints ([tqef_selected_function]) has the
    guarantees above: its plan is the epilogue plan of the same stage, selected only when the premises
    discharge the guard. *)
Theorem source_api_tf32_phase_epilogue_guard_free_refinement_views_at : forall params,tc_profile_admissible params -> forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  let original:=source_api_native_origin target session in
  tqef_native_plan_of premises (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  forall erecipe,tqe_check_recipe function=Some erecipe ->
  let recipe:=tqer_phase erecipe in
  let s:=tqp_shape (tqep_phase plan) in let g:=tqp_geometry (tqep_phase plan) in let grid:=tqp_grid (tqep_phase plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tqe_recipe_word cfg context memory values s erecipe in
  exists rows output_view xview wview allocation final,
  nth_error values (tqr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tqr_input_position recipe)=Some xview /\
  argument_view values (tqr_weight_position recipe)=Some wview /\
  argument_view values (tqr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (word idx (tq_value_word s cfg context memory xview wview idx))) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (forall t,tq_guardb s g w x t=true) /\
  (exists actions state,tq_run_native native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run_native native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step_native native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related_at params s cfg context memory xview wview rows state).
Proof.
  intros params Admissible target session bits sites source function plan values entries native premises Conforming Responds original Selected
    BoundPlan Input Premises Normals.
  destruct (tqef_native_plan_base _ _ _ _ _ _ _ Selected) as [Discharge Base].
  exact (source_api_tf32_phase_epilogue_premised_refinement_views_at params Admissible target session bits sites source function plan values
    entries native premises Conforming Responds Base BoundPlan Input Discharge Premises Normals).
Qed.
Theorem source_api_tf32_phase_epilogue_guard_free_refinement_views : forall target (session:source_session target) bits sites source function plan
  values entries native premises,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  let original:=source_api_native_origin target session in
  tqef_native_plan_of premises (Some original) bits (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session))
    sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  value_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values premises ->
  normal_premises_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory entries) values (premises_normal premises) ->
  forall erecipe,tqe_check_recipe function=Some erecipe ->
  let recipe:=tqer_phase erecipe in
  let s:=tqp_shape (tqep_phase plan) in let g:=tqp_geometry (tqep_phase plan) in let grid:=tqp_grid (tqep_phase plan) in
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  let memory:=listed_memory entries in
  let word:=tqe_recipe_word cfg context memory values s erecipe in
  exists rows output_view xview wview allocation final,
  nth_error values (tqr_rows_position recipe)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (tqr_input_position recipe)=Some xview /\
  argument_view values (tqr_weight_position recipe)=Some wview /\
  argument_view values (tqr_output_position recipe)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory memory (view_allocation output_view) allocation
    (warp_fold_reference_cells (fun idx=>encode_integer (config_byte_order cfg) Store32
      (word idx (tq_value_word s cfg context memory xview wview idx))) (seq 0 (rows*tq_out_plane s))
      (allocation_cells allocation))) /\
  let w:=tc_view_words cfg context memory wview in let x:=tc_view_words cfg context memory xview in
  (forall t,tq_guardb s g w x t=true) /\
  (exists actions state,tq_run_native native s g rows grid w x actions tg_initial state /\ tq_finished s g rows grid state) /\
  (forall actions state,tq_run_native native s g rows grid w x actions tg_initial state ->
    (forall action next,~tq_step_native native s g rows grid w x action state next) ->
    tq_finished s g rows grid state /\ tq_outputs_related s cfg context memory xview wview rows state).
Proof. exact (source_api_tf32_phase_epilogue_guard_free_refinement_views_at _ a100_tc_profile_admissible). Qed.
