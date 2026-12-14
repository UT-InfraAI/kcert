(** Evaluate the original observer once per caller-bound budget query. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Framework Require Import SourceFamily SourceApi SourcePass SourceNumericalContext NumericalExecutionHandle.
From Kcert.Core Require Import ExecutionEvidenceApi.
From Kcert.Framework Require Import NumericalBudgetRecipe.
From Kcert.Core Require Import OutputBudgetApi.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextObserver NestedHalfDotCompiledContext NestedHalfDotContextInitialization.
Import ListNotations.
Unset Implicit Arguments.
Theorem output_budget_context_pointwise :forall recipe limit first second input slots,
 (forall slot,first input slot=second input slot)->
 collect_output_budgets recipe limit first input slots=collect_output_budgets recipe limit second input slots.
Proof.
 intros recipe limit first second input slots Equal;induction slots as[|slot rest IH];[reflexivity|].
 cbn[collect_output_budgets];rewrite Equal,IH;reflexivity.
Qed.
Definition cached_observation_context source descriptor observations slot:=
 match find_nested_source_observation slot observations with
 |Some observation=>project_original_half_dot_recipe_context source descriptor(nested_observation_samples observation)
 |None=>project_original_half_dot_recipe_context source descriptor[]end.
Definition cached_nested_output_budgets target source selector schema bound checked site recipe limit input :=
 match observe_admitted_nested_source target source selector schema bound checked site input with
 |Returned observations=>collect_output_budgets recipe limit
   (fun _ slot=>cached_observation_context source(nested_source_context_descriptor site)observations slot)
   input(map nested_observation_slot observations)
 |_=>Some[]end.
Theorem cached_nested_output_budgets_correspond :forall target source selector schema bound checked site recipe limit input,
 cached_nested_output_budgets target source selector schema bound checked site recipe limit input=
 collect_output_budgets recipe limit(compiled_nested_context_of target source selector schema bound checked site)
 input(compiled_nested_context_slots target source selector schema bound checked site input).
Proof.
 intros;unfold cached_nested_output_budgets,compiled_nested_context_slots.
 destruct(observe_admitted_nested_source target source selector schema bound checked site input)eqn:Observed;try reflexivity.
 symmetry;apply output_budget_context_pointwise;intro slot.
 unfold compiled_nested_context_of,cached_observation_context;rewrite Observed;reflexivity.
Qed.
Definition cached_nested_execution_api_output_budgets target(session:source_session target)bound
 (initialized:compiled_halfdot_initialization target session bound)
 (handle:numerical_execution_handle(initialized_halfdot_context target session bound initialized))values entries evidence:=
 let context:=initialized_halfdot_context target session bound initialized in
 if numerical_execution_api_input_check_evidence context handle values entries evidence
 then cached_nested_output_budgets target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)(initialized_nested_site _ _ _ initialized)
 (execution_handle_recipe context handle)(source_context_limit context)(serial_input values entries)
 else None.
Theorem cached_nested_execution_api_output_budgets_correspond :forall target session bound initialized handle values entries evidence,
 cached_nested_execution_api_output_budgets target session bound initialized handle values entries evidence=
 numerical_execution_api_output_budgets(initialized_halfdot_context target session bound initialized)handle values entries evidence.
Proof.
 intros;unfold cached_nested_execution_api_output_budgets,numerical_execution_api_output_budgets.
 destruct(numerical_execution_api_input_check_evidence _ _ _ _ _);[|reflexivity].
 rewrite cached_nested_output_budgets_correspond.
 cbn[initialized_halfdot_context compiled_admitted_nested_numerical_context source_context_of source_context_slots];reflexivity.
Qed.
