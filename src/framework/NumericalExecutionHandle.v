(** * Recipe-backed typed handles with immutable source and selected limits.
    This wrapper reuses the represented candidate proof and records a universal
    selected-policy fit. Public receipts serialize projections, never this
    record, its functional budget, or its compiled context producer. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import NumericalObservation.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy NumericalSourcePass NumericalBudgetRecipe SourceNumericalContext SourceNumericalHandle OwnedStageRepresentation NumericalExecutionPass NumericalExecutionRecipe.
Import ListNotations.
Open Scope Z_scope.
Unset Implicit Arguments.

Section Handles.
Context {target:baseline_target} {session:source_session target}
  {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)}
  {relations:source_numerical_context_relations} (context:source_numerical_context target session policy relations).
Definition execution_represented_candidate := represented_execution_candidate
  (source_context_meaning relations) (source_context_of context) (source_context_premise context)
  (source_context_order context) (source_context_slots context)
  target (session_original _ session) (session_selector _ session) (session_schema _ session) (session_admission _ session).
Definition execution_represented_recipe (candidate:execution_represented_candidate) :=
  evidenced_recipe _ _ _ _ _ _ (represented_execution_candidate_evidence _ _ _ _ _ _ _ _ _ _ candidate).
Definition execution_represented_fits (candidate:execution_represented_candidate) : Prop :=
  forall input slot,execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input ->
    In slot (source_context_slots context input) ->
    numerical_recipe_le (source_context_of context input slot)
      (execution_represented_recipe candidate) (source_context_limit context).
Record numerical_execution_handle := {
  execution_handle_candidate:execution_represented_candidate;
  execution_handle_fits:execution_represented_fits execution_handle_candidate
}.
Definition execution_handle_core (handle:numerical_execution_handle) :=
  represented_execution_candidate_core _ _ _ _ _ _ _ _ _ _ (execution_handle_candidate handle).
Definition execution_handle_source (handle:numerical_execution_handle) :=
  numerical_execution_candidate_source _ _ _ _ _ _ _ _ (execution_handle_core handle).
Definition execution_handle_checked (handle:numerical_execution_handle) :=
  numerical_execution_candidate_checked _ _ _ _ _ _ _ _ (execution_handle_core handle).
Definition execution_handle_generation (handle:numerical_execution_handle) :=
  numerical_execution_candidate_generation _ _ _ _ _ _ _ _ (execution_handle_core handle).
Definition execution_handle_recipe (handle:numerical_execution_handle) := execution_represented_recipe (execution_handle_candidate handle).
Definition initial_numerical_execution_handle : numerical_execution_handle.
Proof.
  refine {|execution_handle_candidate:=initial_represented_execution_candidate
    (source_context_meaning relations) (source_context_of context) (source_context_premise context)
    (source_context_order context) (source_context_slots context)
    target (session_original _ session) (session_selector _ session) (session_schema _ session)
    (session_admission _ session) (source_context_indexed context)|}.
  intros input slot Caller Slot.
  destruct (@source_context_limit_total _ _ _ _ context input slot Caller Slot) as [limit [Evaluated Meaning]].
  exists 0,limit;split;[reflexivity|];split;[exact Evaluated|].
  eapply evaluated_numerical_recipe_nonnegative;exact Evaluated.
Defined.
Definition execution_represented_step (handle:numerical_execution_handle) := represented_execution_step
  (session_original _ session) (source_context_meaning relations) (source_context_of context) (source_context_premise context)
  (source_context_order context) (source_context_slots context) target (execution_handle_source handle)
  (session_selector _ session) (session_schema _ session) (execution_handle_checked handle).
Record numerical_execution_transition (handle:numerical_execution_handle) := {
  execution_transition_step:execution_represented_step handle;
  execution_transition_fits:execution_represented_fits
    (compose_represented_execution_step (source_context_meaning relations) (source_context_of context) (source_context_premise context)
      (source_context_order context) (source_context_slots context) target (session_original _ session)
      (session_selector _ session) (session_schema _ session) (session_admission _ session)
      (execution_handle_candidate handle) execution_transition_step)
}.
Definition compose_numerical_execution_transition (handle:numerical_execution_handle)
  (transition:numerical_execution_transition handle) : numerical_execution_handle :=
  {|execution_handle_candidate:=compose_represented_execution_step
      (source_context_meaning relations) (source_context_of context) (source_context_premise context)
      (source_context_order context) (source_context_slots context)
      target (session_original _ session) (session_selector _ session) (session_schema _ session) (session_admission _ session)
      (execution_handle_candidate handle) (execution_transition_step handle transition);
    execution_handle_fits:=execution_transition_fits handle transition|}.
(** A compiled exact stage constructor supplies actual stage admission and refinement. *)
Record exact_execution_step source (checked:checked_execution_stage target source
  (session_selector _ session) (session_schema _ session)) := {
  exact_execution_source:Kcert.Spec.ir.NormalizedDeclarations.normalized_module;
  exact_execution_checked:checked_execution_stage target exact_execution_source
    (session_selector _ session) (session_schema _ session);
  exact_execution_parameters:execution_stage_parameters _ _ _ _ checked=
    execution_stage_parameters _ _ _ _ exact_execution_checked;
  exact_execution_refinement:execution_stage_refines _ _ _ _ _ checked exact_execution_checked
}.
Definition exact_execution_transition (handle:numerical_execution_handle)
  (step:exact_execution_step (execution_handle_source handle) (execution_handle_checked handle))
  : numerical_execution_transition handle.
Proof.
  pose (core:=({|numerical_execution_step_source:=exact_execution_source _ _ step;
    numerical_execution_step_checked:=exact_execution_checked _ _ step;
    numerical_execution_step_parameters:=exact_execution_parameters _ _ step;
    numerical_execution_step_budget:=fun _ _=>0;
    numerical_execution_step_refinement:=exact_execution_numerical_refinement
      (source_context_premise context) (source_context_order context) (source_context_slots context) _ _ _ _ _ _ _
      (exact_execution_refinement _ _ step)|}:numerical_execution_step
      (source_context_premise context) (source_context_order context) (source_context_slots context) target (execution_handle_source handle)
      (session_selector _ session) (session_schema _ session) (execution_handle_checked handle))).
  assert (Indexed:forall input slot,execution_stage_callers _ _ _ _ (execution_handle_checked handle) input ->
    In slot (source_context_slots context input) ->source_indexed_recipe_context
      (session_original _ session) (source_context_meaning relations) input slot (source_context_of context input slot)).
  { intros input slot Caller Slot;apply source_context_indexed;[|exact Slot].
    apply (proj2 (execution_stage_same_signature _ _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session)))
      (execution_handle_checked handle) (numerical_execution_candidate_parameters _ _ _ _ _ _ _ _ (execution_handle_core handle)) input));exact Caller. }
  refine {|execution_transition_step:=wrap_numerical_execution_step (session_original _ session)
    (source_context_meaning relations) (source_context_of context) (source_context_premise context) (source_context_order context)
    (source_context_slots context) target (execution_handle_source handle) (session_selector _ session)
    (session_schema _ session) (execution_handle_checked handle) core
      (zero_numerical_recipe_evidence (session_original _ session) (source_context_meaning relations)
        (source_context_of context) _ _ Indexed)|}.
  intros input slot Caller Slot.
  destruct (execution_handle_fits handle input slot Caller Slot) as [old [limit [Old [Limit Fits]]]].
  exists (old+0),limit;split;[|split;[exact Limit|lia]].
  cbn [execution_represented_recipe compose_represented_execution_step add_numerical_recipe_evidence
    represented_execution_candidate_evidence wrap_numerical_execution_step represented_execution_step_evidence
    zero_numerical_recipe_evidence evidenced_recipe evaluate_numerical_recipe recipe_option_add].
  fold (execution_represented_recipe (execution_handle_candidate handle)).
  rewrite Old;reflexivity.
Defined.
Definition embed_legacy_numerical_handle (handle:numerical_source_handle context) : numerical_execution_handle :=
  {|execution_handle_candidate:={|represented_execution_candidate_core:=lift_legacy_numerical_candidate
      (source_context_premise context) (source_context_order context) (source_context_slots context) target (session_original _ session)
      (session_selector _ session) (session_schema _ session) (session_admission _ session)
      (numerical_handle_core context handle);
    represented_execution_candidate_evidence:=represented_candidate_evidence _ _ _ _ _ _ _ _ _
      (numerical_handle_candidate context handle)|};
    execution_handle_fits:=numerical_handle_fits context handle|}.
Theorem embed_legacy_handle_recipe : forall handle,
  execution_handle_recipe (embed_legacy_numerical_handle handle)=numerical_handle_recipe context handle.
Proof. reflexivity. Qed.
Theorem embed_legacy_handle_source : forall handle,
  execution_handle_source (embed_legacy_numerical_handle handle)=numerical_handle_source context handle.
Proof. reflexivity. Qed.
Theorem embed_legacy_handle_generation : forall handle,
  execution_handle_generation (embed_legacy_numerical_handle handle)=numerical_handle_generation context handle.
Proof. reflexivity. Qed.
Theorem embed_legacy_handle_stage : forall handle,
  execution_handle_checked (embed_legacy_numerical_handle handle)=
    ExistingExecutionStage (numerical_handle_checked context handle).
Proof. reflexivity. Qed.
Theorem execution_handle_signature : forall handle,
  execution_stage_parameters _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session)))=
    execution_stage_parameters _ _ _ _ (execution_handle_checked handle).
Proof. intros;apply numerical_execution_candidate_parameters. Qed.
Theorem execution_handle_completion : forall handle input,
  execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input ->
  exists memory,execution_stage_outcome _ _ _ _ (execution_handle_checked handle) input memory.
Proof. intros;apply represented_execution_candidate_recipe_completion;assumption. Qed.
Theorem execution_handle_acceptance : forall handle input actual,
  execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input ->
  source_context_premise context input ->
  execution_stage_outcome _ _ _ _ (execution_handle_checked handle) input actual ->
  exists reference,execution_stage_outcome _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input reference /\
    budgeted_memory_observation (source_context_order context) (source_context_slots context input)
      (fun slot=>numerical_recipe_value (source_context_limit context) (source_context_of context input slot)) reference actual.
Proof. intros;apply represented_execution_candidate_recipe_acceptance with
  (current:=execution_handle_candidate handle);[exact (execution_handle_fits handle)|assumption|assumption|assumption]. Qed.
Theorem execution_handle_source_context : forall (handle:numerical_execution_handle) input slot,
  execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) input ->
  In slot (source_context_slots context input) ->
  source_indexed_recipe_context (session_original _ session) (source_context_meaning relations)
    input slot (source_context_of context input slot).
Proof. intros;apply source_context_indexed;assumption. Qed.
Theorem execution_transition_generation : forall handle transition,
  execution_handle_generation (compose_numerical_execution_transition handle transition)=S(execution_handle_generation handle).
Proof. reflexivity. Qed.
Theorem execution_transition_recipe : forall handle transition,
  execution_handle_recipe (compose_numerical_execution_transition handle transition)=RecipeAdd
    (execution_handle_recipe handle)
    (evidenced_recipe _ _ _ _ _ _ (represented_execution_step_evidence _ _ _ _ _ _ _ _ _ _ _
      (execution_transition_step handle transition))).
Proof. reflexivity. Qed.
End Handles.
