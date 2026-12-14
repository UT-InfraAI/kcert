(** Finite caller-bound budget projections from the retained original context. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Framework Require Import SourceApi SourcePass SourceLaunch SourceFamily SourceNumericalPolicy NumericalBudgetRecipe SourceNumericalContext NumericalExecutionHandle.
From Kcert.Core Require Import ExecutionEvidenceApi.
From Kcert.Framework Require Import OwnedStageRepresentation.
Import ListNotations.
Open Scope Z_scope.
Unset Implicit Arguments.
Record checked_output_budget := {
 output_budget_slot:floating_output_slot;
 output_budget_contribution:Z;
 output_budget_limit:Z
}.
Fixpoint collect_output_budgets(recipe limit:numerical_budget_recipe)
 (context_of:normalized_invocation_input->floating_output_slot->numerical_recipe_context)
 (input:normalized_invocation_input)(slots:list floating_output_slot):option(list checked_output_budget) :=match slots with
 |[]=>Some[]
 |slot::rest=>let context:=context_of input slot in
 match evaluate_numerical_recipe recipe context,evaluate_numerical_recipe limit context with
 |Some charge,Some bound=>if charge<=?bound then
  match collect_output_budgets recipe limit context_of input rest with
  |Some tail=>Some({|output_budget_slot:=slot;output_budget_contribution:=charge;output_budget_limit:=bound|}::tail)
  |None=>None end
 else None
 |_,_=>None end end.
Definition output_budget_meaning(recipe limit:numerical_budget_recipe)
 (context_of:normalized_invocation_input->floating_output_slot->numerical_recipe_context)
 (input:normalized_invocation_input)(budget:checked_output_budget) :=
 evaluate_numerical_recipe recipe(context_of input(output_budget_slot budget))=Some(output_budget_contribution budget)/\
 evaluate_numerical_recipe limit(context_of input(output_budget_slot budget))=Some(output_budget_limit budget)/\
 0<=output_budget_contribution budget /\output_budget_contribution budget<=output_budget_limit budget.
Theorem collected_output_budgets_meaning :forall recipe limit context_of input slots result,
 collect_output_budgets recipe limit context_of input slots=Some result ->
 map output_budget_slot result=slots /\Forall(output_budget_meaning recipe limit context_of input)result.
Proof.
 intros recipe limit context_of input slots;induction slots as[|slot rest IH];intros result Collected.
 - cbn[collect_output_budgets]in Collected;inversion Collected;split;[reflexivity|constructor].
 - cbn[collect_output_budgets]in Collected.
   destruct(evaluate_numerical_recipe recipe(context_of input slot))as[charge|]eqn:Charge,
   (evaluate_numerical_recipe limit(context_of input slot))as[bound|]eqn:Bound;try discriminate.
   destruct(charge<=?bound)eqn:Fits;[|discriminate].
   destruct(collect_output_budgets recipe limit context_of input rest)as[tail|]eqn:Tail;[|discriminate].
   inversion Collected;subst result;destruct(IH tail eq_refl)as[Slots Mean].
   split;[cbn;rewrite Slots;reflexivity|constructor;[|exact Mean]].
   unfold output_budget_meaning;cbn;repeat split;try assumption.
   + eapply evaluated_numerical_recipe_nonnegative;exact Charge.
   + apply Z.leb_le;exact Fits.
Qed.
Theorem collect_output_budgets_total :forall recipe limit context_of input slots,
 (forall slot,In slot slots ->numerical_recipe_le(context_of input slot)recipe limit)->
 exists result,collect_output_budgets recipe limit context_of input slots=Some result.
Proof.
 intros recipe limit context_of input slots;induction slots as[|slot rest IH];intro Fits.
 - exists[];reflexivity.
 - destruct(Fits slot(or_introl eq_refl))as[charge[bound[Charge[Bound Le]]]].
   destruct(IH(fun chosen Member=>Fits chosen(or_intror Member)))as[tail Tail].
   exists({|output_budget_slot:=slot;output_budget_contribution:=charge;output_budget_limit:=bound|}::tail).
   cbn[collect_output_budgets];rewrite Charge,Bound,Tail.
   apply Z.leb_le in Le;rewrite Le;reflexivity.
Qed.
Section Api.
Context {target:Kcert.Spec.target.Baseline.baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)
 (session_schema _ session)(session_admission _ session)}{relations:source_numerical_context_relations}
 (context:source_numerical_context target session policy relations).
Definition numerical_execution_api_output_budgets(handle:numerical_execution_handle context)values entries evidence :=
 if numerical_execution_api_input_check_evidence context handle values entries evidence
 then let input:=serial_input values entries in
 collect_output_budgets(execution_handle_recipe context handle)(source_context_limit context)(source_context_of context)
 input(source_context_slots context input)else None.
Theorem checked_output_budgets_total :forall handle values entries evidence,
 numerical_execution_api_input_check_evidence context handle values entries evidence=true ->
 exists result,numerical_execution_api_output_budgets handle values entries evidence=Some result.
Proof.
 intros handle values entries evidence Checked.
 unfold numerical_execution_api_output_budgets;rewrite Checked.
 apply collect_output_budgets_total;intros slot Member.
 apply(@execution_handle_fits target session policy relations context handle);[|exact Member].
 eapply numerical_execution_api_evidence_checked_caller;exact Checked.
Qed.
Theorem checked_output_budgets_meaning :forall handle values entries evidence result,
 numerical_execution_api_output_budgets handle values entries evidence=Some result ->
 map output_budget_slot result=source_context_slots context(serial_input values entries)/\
 Forall(output_budget_meaning(execution_handle_recipe context handle)(source_context_limit context)(source_context_of context)
 (serial_input values entries))result.
Proof.
 intros handle values entries evidence result Collected;unfold numerical_execution_api_output_budgets in Collected.
 destruct(numerical_execution_api_input_check_evidence context handle values entries evidence);[|discriminate].
 eapply collected_output_budgets_meaning;exact Collected.
Qed.
Theorem checked_output_budgets_original_caller :forall handle values entries evidence result,
 numerical_execution_api_output_budgets handle values entries evidence=Some result ->
 execution_stage_callers _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))
 (serial_input values entries).
Proof.
 intros handle values entries evidence result Collected;unfold numerical_execution_api_output_budgets in Collected.
 destruct(numerical_execution_api_input_check_evidence context handle values entries evidence)eqn:Checked;[|discriminate].
 eapply numerical_execution_api_evidence_checked_caller;exact Checked.
Qed.
End Api.
