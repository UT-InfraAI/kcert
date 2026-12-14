(** Compiled contexts: actual raw prefix data, original slot keys and domain. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps FloatingCompute ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourceApi SourceNumericalPolicy NumericalBudgetRecipe SourceNumericalContext.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext NestedHalfDotSourceAdmission NestedHalfDotContextObserver NestedHalfDotContextStores NestedHalfDotCompiledContext.
From Kcert.Test.ir Require Import HalfDotSourceContextTraceRegression HalfDotSourceNumericalContextRegression.
Import ListNotations.
Open Scope Z_scope.
Definition observed_slot offset:={|output_format:=Binary16;output_allocation:=2;output_offset:=offset|}.
Definition observe_prefix_fixture count fuel(slot_memory:floating_output_slot*byte_memory):execution_outcome nested_source_observation:=
 bind_execution(collect_original_half_dot_operand_prefixes count context_form fuel Index64 context_cfg context_thread context_parent 12 0 0(snd slot_memory))
   (fun samples=>Returned{|nested_observation_slot:=fst slot_memory;nested_observation_samples:=samples|}).
Definition original_prefix_batch:=[(observed_slot 0,finite_input);(observed_slot 2,exceptional_input);(observed_slot 4,nan_input)].
Definition original_observed_batch:=match source_context_map(observe_prefix_fixture 3 8)original_prefix_batch with
 Returned observations=>observations|_=>[]end.
Example observer_batch_original_slot_order:
 map nested_observation_slot original_observed_batch=[observed_slot 0;observed_slot 2;observed_slot 4].
Proof. vm_compute;reflexivity. Qed.
Example observer_batch_actual_count_order:
 map(fun observation=>source_half_dot_count(nested_observation_samples observation))original_observed_batch=[3%nat;3%nat;3%nat].
Proof. vm_compute;reflexivity. Qed.
Example observer_batch_actual_finite_guards:
 map(fun observation=>source_half_dot_finiteb(nested_observation_samples observation))original_observed_batch=[true;false;false].
Proof. vm_compute;reflexivity. Qed.
Example observer_batch_actual_operand_norms:
 map(fun observation=>source_half_dot_norm(nested_observation_samples observation))original_observed_batch=[Some 844424946909184;None;None].
Proof. vm_compute;reflexivity. Qed.
Example observer_batch_actual_load_indices:
 map(fun observation=>map fst(nested_observation_samples observation))original_observed_batch=[[0;1;2];[0;1;2];[0;1;2]].
Proof. vm_compute;reflexivity. Qed.
Example observer_batch_preserves_fuel_exhaustion:
 source_context_map(observe_prefix_fixture 3 0)original_prefix_batch=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example observer_empty_active_slots:
 source_context_map(observe_prefix_fixture 3 0)[]=Returned [].
Proof. reflexivity. Qed.
Example observer_empty_reduction_skips_nan_operands:
 observe_prefix_fixture 0 0(observed_slot 0,nan_input)=
 Returned{|nested_observation_slot:=observed_slot 0;nested_observation_samples:=[]|}.
Proof. reflexivity. Qed.
Example context_slot_lookup_uses_allocation:
 find_nested_source_observation{|output_format:=Binary16;output_allocation:=3;output_offset:=0|}original_observed_batch=None.
Proof. vm_compute;reflexivity. Qed.
Example context_slot_lookup_uses_byte_offset:
 find_nested_source_observation(observed_slot 6)original_observed_batch=None.
Proof. vm_compute;reflexivity. Qed.
Example context_slot_lookup_uses_format:
 find_nested_source_observation{|output_format:=Binary32;output_allocation:=2;output_offset:=0|}original_observed_batch=None.
Proof. vm_compute;reflexivity. Qed.
Example context_slot_lookup_original_finite_operands:
 option_map nested_observation_samples(find_nested_source_observation(observed_slot 0)original_observed_batch)=Some context_samples.
Proof. vm_compute;reflexivity. Qed.
Example context_slot_lookup_original_nan_flag:
 option_map(fun observation=>source_half_dot_finiteb(nested_observation_samples observation))
   (find_nested_source_observation(observed_slot 4)original_observed_batch)=Some false.
Proof. vm_compute;reflexivity. Qed.
Example context_false_original_guard_selects_exact:forall original profile,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy profile)projection_descriptor)
   (project_original_half_dot_recipe_context original projection_descriptor
     (match find_nested_source_observation(observed_slot 4)original_observed_batch with
       Some observation=>nested_observation_samples observation|None=>[]end))=Some 0.
Proof. intros;vm_compute;reflexivity. Qed.
Example context_empty_original_dot_selects_zero:forall original profile,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy profile)projection_descriptor)
   (project_original_half_dot_recipe_context original projection_descriptor[])=Some 0.
Proof. destruct profile;reflexivity. Qed.
Example context_finite_original_dot_default_limit:forall original,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP16)projection_descriptor)
   (project_original_half_dot_recipe_context original projection_descriptor
     (match find_nested_source_observation(observed_slot 0)original_observed_batch with
       Some observation=>nested_observation_samples observation|None=>[]end))=
   Some(dot_output_budget DotFP16 3 844424946909184).
Proof. intros;vm_compute;reflexivity. Qed.
Example context_finite_original_dot_fp32_limit:forall original,
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP32)projection_descriptor)
   (project_original_half_dot_recipe_context original projection_descriptor context_samples)=
   Some(dot_output_budget DotFP32 3 844424946909184).
Proof. intros;vm_compute;reflexivity. Qed.
Example context_existing_exact_supported:source_context_policy_supportedb SourceExactPolicy=true.
Proof. reflexivity. Qed.
Example context_existing_dot_profiles_supported:forall profile,source_context_policy_supportedb(SourceDotPolicy profile)=true.
Proof. reflexivity. Qed.
Example context_mma_route_refused:source_context_policy_supportedb SourceMmaDotPolicy=false.
Proof. reflexivity. Qed.
Example context_mma_ready_refused:forall descriptor context,source_context_policy_readyb SourceMmaDotPolicy descriptor context=false.
Proof. reflexivity. Qed.
Example context_original_is_immutable:forall original descriptor samples,
 recipe_context_source(project_original_half_dot_recipe_context original descriptor samples)=original.
Proof. reflexivity. Qed.
Example context_byte_order_is_from_target:forall target session bound site controls stores policy Supported,
 source_context_order(compiled_admitted_nested_numerical_context target session bound site controls stores policy Supported)=
 config_byte_order(source_contract_memory target).
Proof. reflexivity. Qed.
Example context_complete_slots_have_existing_caller_contract_only:forall target session bound site controls stores policy Supported input,
 source_stage_callers _ _ _ _(SerialSourceStage(session_admission _ session))input->
 exists focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
   (session_admission _ session)site controls input,
 source_context_slots(compiled_admitted_nested_numerical_context target session bound site controls stores policy Supported)input=
 admitted_nested_active_slots focus /\
 NoDup(source_context_slots(compiled_admitted_nested_numerical_context target session bound site controls stores policy Supported)input).
Proof. apply compiled_admitted_context_slot_coverage. Qed.
Example context_observation_requires_reached_store:forall target source selector schema bound checked site controls original input slot,
 context_output_fact(nested_compiled_context_relations target source selector schema bound checked site controls)original input slot->
 original=source /\nested_context_reached_store target source selector schema bound checked site controls input slot.
Proof. apply nested_compiled_output_has_actual_store. Qed.
Example context_actual_dot_has_derived_count_limit:forall target source selector schema bound checked site controls original input slot path count norm,
 context_dot_fact(nested_compiled_context_relations target source selector schema bound checked site controls)original input slot path count norm->
 Z.of_nat count<scalar_half(source_contract_index target)Index /\0<=norm.
Proof. apply nested_compiled_dot_actual_count_and_norm. Qed.
