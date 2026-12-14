(** * Per-output budget queries of numerical sessions.
    Each domain runs its original observer once per query. The result equals
    the generic query over the session context. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Framework Require Import SourceFamily SourceApi SourcePass SourceNumericalContext NumericalExecutionHandle NumericalBudgetRecipe.
From Kcert.Core Require Import ExecutionEvidenceApi OutputBudgetApi CachedNestedOutputBudgetApi NestedNumericalInitialization.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Forms.reassociate_fma_carries Require Import Observer Context Initialization AwqContext.
Import ListNotations.
Unset Implicit Arguments.

Definition cached_fma_execution_api_output_budgets target (session:source_session target) bound policy
  (initialized:compiled_fma_initialization target session bound policy)
  (handle:numerical_execution_handle (initialized_fma_context initialized)) values entries evidence :=
  let context:=initialized_fma_context initialized in
  if numerical_execution_api_input_check_evidence context handle values entries evidence then
    let input:=serial_input values entries in
    match fma_observe_input target session (fma_initialized_shape initialized) input with
    | Returned observations=>collect_output_budgets (execution_handle_recipe context handle) (source_context_limit context)
        (fun _ slot=>fma_recipe_context (session_original _ session)
          (match fma_find_observation slot observations with Some found=>map fma_term_word (observed_terms found) | None=>[] end))
        input (map observed_slot observations)
    | _=>Some [] end
  else None.
Theorem cached_fma_execution_api_output_budgets_correspond : forall target session bound policy initialized handle values entries evidence,
  cached_fma_execution_api_output_budgets target session bound policy initialized handle values entries evidence=
  numerical_execution_api_output_budgets (initialized_fma_context initialized) handle values entries evidence.
Proof.
  intros;unfold cached_fma_execution_api_output_budgets,numerical_execution_api_output_budgets.
  destruct (numerical_execution_api_input_check_evidence _ _ _ _ _);[|reflexivity].
  cbn [initialized_fma_context fma_numerical_context source_context_slots source_context_of].
  unfold fma_context_slots,fma_context_of,fma_slot_terms.
  destruct (fma_observe_input target session (fma_initialized_shape initialized) (serial_input values entries)) eqn:Observed;
    try reflexivity.
  apply output_budget_context_pointwise;intros slot;cbn beta;rewrite Observed;reflexivity.
Qed.
Definition cached_awq_execution_api_output_budgets target (session:source_session target) bound policy
  (initialized:compiled_awq_initialization target session bound policy)
  (handle:numerical_execution_handle (initialized_awq_context initialized)) values entries evidence :=
  let context:=initialized_awq_context initialized in
  if numerical_execution_api_input_check_evidence context handle values entries evidence then
    let input:=serial_input values entries in
    match awq_observe_input target session (awq_initialized_shape initialized) input with
    | Returned observations=>collect_output_budgets (execution_handle_recipe context handle) (source_context_limit context)
        (fun _ slot=>fma_recipe_context (session_original _ session)
          (match fma_find_observation slot observations with Some found=>map fma_term_word (observed_terms found) | None=>[] end))
        input (map observed_slot observations)
    | _=>Some [] end
  else None.
Theorem cached_awq_execution_api_output_budgets_correspond : forall target session bound policy initialized handle values entries evidence,
  cached_awq_execution_api_output_budgets target session bound policy initialized handle values entries evidence=
  numerical_execution_api_output_budgets (initialized_awq_context initialized) handle values entries evidence.
Proof.
  intros;unfold cached_awq_execution_api_output_budgets,numerical_execution_api_output_budgets.
  destruct (numerical_execution_api_input_check_evidence _ _ _ _ _);[|reflexivity].
  cbn [initialized_awq_context awq_numerical_context source_context_slots source_context_of].
  unfold awq_context_slots,awq_context_of,awq_slot_terms.
  destruct (awq_observe_input target session (awq_initialized_shape initialized) (serial_input values entries)) eqn:Observed;
    try reflexivity.
  apply output_budget_context_pointwise;intros slot;cbn beta;rewrite Observed;reflexivity.
Qed.
Definition tracked_cached_nested_execution_output_budgets target (session:source_session target) bound
  (initialized:compiled_nested_initialization target session bound)
  (current:Kcert.Framework.TrackedExecutionHistory.tracked_execution_handle (initialized_nested_context target session bound initialized))
  values entries evidence : option (list checked_output_budget) :=
  match initialized as selected return
    Kcert.Framework.TrackedExecutionHistory.tracked_execution_handle (initialized_nested_context target session bound selected)->
    option (list checked_output_budget) with
  | Build_compiled_nested_initialization _ _ _ policy domain=>
    match domain as found return
      Kcert.Framework.TrackedExecutionHistory.tracked_execution_handle
        (initialized_nested_context target session bound (Build_compiled_nested_initialization _ _ _ policy found))->
      option (list checked_output_budget) with
    | NestedHalfDotDomain halfdot agrees=>
      match agrees as same in _=selected_policy return
        Kcert.Framework.TrackedExecutionHistory.tracked_execution_handle
          (initialized_nested_context target session bound
            (Build_compiled_nested_initialization _ _ _ selected_policy (NestedHalfDotDomain halfdot same)))->
        option (list checked_output_budget) with
      | eq_refl=>fun handle=>cached_nested_execution_api_output_budgets target session bound halfdot
          (Kcert.Framework.TrackedExecutionHistory.tracked_execution_core _ handle) values entries evidence end
    | NestedFmaDomain fma=>fun handle=>cached_fma_execution_api_output_budgets target session bound policy fma
        (Kcert.Framework.TrackedExecutionHistory.tracked_execution_core _ handle) values entries evidence
    | NestedAwqFmaDomain awq=>fun handle=>cached_awq_execution_api_output_budgets target session bound policy awq
        (Kcert.Framework.TrackedExecutionHistory.tracked_execution_core _ handle) values entries evidence end end current.
Theorem tracked_cached_nested_execution_output_budgets_correspond : forall target session bound initialized current values entries evidence,
  tracked_cached_nested_execution_output_budgets target session bound initialized current values entries evidence=
  numerical_execution_api_output_budgets (initialized_nested_context target session bound initialized)
    (Kcert.Framework.TrackedExecutionHistory.tracked_execution_core _ current) values entries evidence.
Proof.
  intros target session bound [policy [halfdot Agrees|fma|awq]] current values entries evidence.
  - destruct Agrees;apply cached_nested_execution_api_output_budgets_correspond.
  - apply cached_fma_execution_api_output_budgets_correspond.
  - apply cached_awq_execution_api_output_budgets_correspond.
Qed.
