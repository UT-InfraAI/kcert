(** * The immutable original-source recipe for common execution candidates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Framework Require Import SourceFamily SourceLaunch OwnedStageRepresentation NumericalBudgetRecipe.
From Kcert.Framework Require Import NumericalExecutionPass.
Import ListNotations.
Open Scope Z_scope.
Record represented_execution_step original meaning context_of premise order slots target source selector schema
  (checked:checked_execution_stage target source selector schema) := {
  represented_execution_step_core:numerical_execution_step premise order slots target source selector schema checked;
  represented_execution_step_evidence:numerical_recipe_evidence original meaning context_of
    (execution_stage_callers _ _ _ _ checked) slots (numerical_execution_step_budget _ _ _ _ _ _ _ _ represented_execution_step_core)
}.
Definition wrap_numerical_execution_step original meaning context_of premise order slots target source selector schema checked
  (step:numerical_execution_step premise order slots target source selector schema checked)
  (evidence:numerical_recipe_evidence original meaning context_of (execution_stage_callers _ _ _ _ checked)
    slots (numerical_execution_step_budget _ _ _ _ _ _ _ _ step))
  : represented_execution_step original meaning context_of premise order slots target source selector schema checked :=
  {|represented_execution_step_core:=step;represented_execution_step_evidence:=evidence|}.
Record represented_execution_candidate meaning context_of premise order slots target original selector schema
  (initial:checked_serial_source target original selector schema) := {
  represented_execution_candidate_core:numerical_execution_candidate premise order slots target original selector schema initial;
  represented_execution_candidate_evidence:numerical_recipe_evidence original meaning context_of
    (execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial))) slots
    (numerical_execution_candidate_budget _ _ _ _ _ _ _ _ represented_execution_candidate_core)
}.
Definition initial_represented_execution_candidate meaning context_of premise order slots target original selector schema initial
  (Indexed:forall input slot,execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) input ->In slot (slots input) ->
    source_indexed_recipe_context original meaning input slot (context_of input slot))
  : represented_execution_candidate meaning context_of premise order slots target original selector schema initial :=
  {|represented_execution_candidate_core:=initial_numerical_execution_candidate premise order slots _ _ _ _ _;
    represented_execution_candidate_evidence:=zero_numerical_recipe_evidence original meaning context_of _ _ Indexed|}.
Definition compose_represented_execution_step meaning context_of premise order slots target original selector schema initial
  (current:represented_execution_candidate meaning context_of premise order slots target original selector schema initial)
  (step:represented_execution_step original meaning context_of premise order slots target
    (numerical_execution_candidate_source _ _ _ _ _ _ _ _ (represented_execution_candidate_core _ _ _ _ _ _ _ _ _ _ current))
    selector schema (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ (represented_execution_candidate_core _ _ _ _ _ _ _ _ _ _ current)))
  : represented_execution_candidate meaning context_of premise order slots target original selector schema initial.
Proof.
  pose (candidate:=represented_execution_candidate_core _ _ _ _ _ _ _ _ _ _ current).
  pose (next:=represented_execution_step_core _ _ _ _ _ _ _ _ _ _ _ step).
  refine {|represented_execution_candidate_core:=compose_numerical_execution_step premise order slots _ _ _ _ _ candidate next;
    represented_execution_candidate_evidence:=add_numerical_recipe_evidence original meaning context_of
      _ _ slots _ _ (represented_execution_candidate_evidence _ _ _ _ _ _ _ _ _ _ current)
      (represented_execution_step_evidence _ _ _ _ _ _ _ _ _ _ _ step) _|}.
  intros input Caller.
  apply (proj1 (execution_stage_same_signature _ _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial))
    (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ candidate)
    (numerical_execution_candidate_parameters _ _ _ _ _ _ _ _ candidate) input));exact Caller.
Defined.

Theorem represented_execution_candidate_within_recipe_limit : forall meaning context_of premise order slots target original selector schema initial
  (current:represented_execution_candidate meaning context_of premise order slots target original selector schema initial) limit,
  (forall input slot,execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) input ->In slot (slots input) ->
    numerical_recipe_le (context_of input slot)
      (evidenced_recipe _ _ _ _ _ _ (represented_execution_candidate_evidence _ _ _ _ _ _ _ _ _ _ current)) limit) ->
  numerical_execution_candidate_within_limit _ _ _ _ _ _ _ _ (represented_execution_candidate_core _ _ _ _ _ _ _ _ _ _ current)
    (fun input slot=>numerical_recipe_value limit (context_of input slot)).
Proof.
  intros meaning context_of premise order slots target original selector schema initial current limit Fits input Caller slot Slot.
  destruct (Fits input slot Caller Slot) as [x [y [First [Second Bound]]]].
  pose proof (evidenced_evaluation _ _ _ _ _ _ (represented_execution_candidate_evidence _ _ _ _ _ _ _ _ _ _ current)
    input slot Caller Slot) as Evaluated.
  rewrite First in Evaluated;inversion Evaluated;subst x.
  unfold numerical_recipe_value;rewrite Second;exact Bound.
Qed.
Theorem represented_execution_candidate_recipe_acceptance : forall meaning context_of premise order slots target original selector schema initial
  (current:represented_execution_candidate meaning context_of premise order slots target original selector schema initial) limit,
  (forall input slot,execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) input ->In slot (slots input) ->
    numerical_recipe_le (context_of input slot)
      (evidenced_recipe _ _ _ _ _ _ (represented_execution_candidate_evidence _ _ _ _ _ _ _ _ _ _ current)) limit) ->
  forall input actual,execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) input ->
    premise input ->
    execution_stage_outcome _ _ _ _ (numerical_execution_candidate_checked _ _ _ _ _ _ _ _
      (represented_execution_candidate_core _ _ _ _ _ _ _ _ _ _ current)) input actual ->
    exists reference,execution_stage_outcome _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) input reference /\
      budgeted_memory_observation order (slots input)
        (fun slot=>numerical_recipe_value limit (context_of input slot)) reference actual.
Proof.
  intros meaning context_of premise order slots target original selector schema initial current limit Fits.
  apply numerical_execution_candidate_acceptance.
  apply represented_execution_candidate_within_recipe_limit;exact Fits.
Qed.
Theorem represented_execution_candidate_recipe_completion : forall meaning context_of premise order slots target original selector schema initial
  (current:represented_execution_candidate meaning context_of premise order slots target original selector schema initial) input,
  execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) input ->
  exists memory,execution_stage_outcome _ _ _ _ (numerical_execution_candidate_checked _ _ _ _ _ _ _ _
    (represented_execution_candidate_core _ _ _ _ _ _ _ _ _ _ current)) input memory.
Proof. intros;apply numerical_execution_candidate_completion;exact H. Qed.
