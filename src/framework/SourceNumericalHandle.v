(** * Recipe-backed typed handles with immutable source and selected limits.
    This wrapper reuses the represented candidate proof and records a universal
    selected-policy fit. Public receipts serialize projections, never this
    record, its functional budget, or its compiled context producer. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import NumericalObservation.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy NumericalSourcePass NumericalBudgetRecipe SourceNumericalContext.
Import ListNotations.
Open Scope Z_scope.
Unset Implicit Arguments.

Section Handles.
Context {target:baseline_target} {session:source_session target}
  {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)}
  {relations:source_numerical_context_relations} (context:source_numerical_context target session policy relations).
Definition source_represented_candidate := represented_numerical_candidate
  (source_context_meaning relations) (source_context_of context)
  (source_context_order context) (source_context_slots context)
  target (session_original _ session) (session_selector _ session) (session_schema _ session) (session_admission _ session).
Definition source_represented_recipe (candidate:source_represented_candidate) :=
  evidenced_recipe _ _ _ _ _ _ (represented_candidate_evidence _ _ _ _ _ _ _ _ _ candidate).
Definition source_represented_fits (candidate:source_represented_candidate) : Prop :=
  forall input slot,source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) input ->
    In slot (source_context_slots context input) ->
    numerical_recipe_le (source_context_of context input slot)
      (source_represented_recipe candidate) (source_context_limit context).
Record numerical_source_handle := {
  numerical_handle_candidate:source_represented_candidate;
  numerical_handle_fits:source_represented_fits numerical_handle_candidate
}.
Definition numerical_handle_core (handle:numerical_source_handle) :=
  represented_candidate _ _ _ _ _ _ _ _ _ (numerical_handle_candidate handle).
Definition numerical_handle_source (handle:numerical_source_handle) :=
  numerical_candidate_source _ _ _ _ _ _ _ (numerical_handle_core handle).
Definition numerical_handle_checked (handle:numerical_source_handle) :=
  numerical_candidate_checked _ _ _ _ _ _ _ (numerical_handle_core handle).
Definition numerical_handle_generation (handle:numerical_source_handle) :=
  numerical_candidate_generation _ _ _ _ _ _ _ (numerical_handle_core handle).
Definition numerical_handle_recipe (handle:numerical_source_handle) := source_represented_recipe (numerical_handle_candidate handle).
Definition initial_numerical_source_handle : numerical_source_handle.
Proof.
  refine {|numerical_handle_candidate:=initial_represented_numerical_candidate
    (source_context_meaning relations) (source_context_of context) (source_context_order context) (source_context_slots context)
    target (session_original _ session) (session_selector _ session) (session_schema _ session)
    (session_admission _ session) (source_context_indexed context)|}.
  intros input slot Caller Slot.
  destruct (@source_context_limit_total _ _ _ _ context input slot Caller Slot) as [limit [Evaluated Meaning]].
  exists 0,limit;split;[reflexivity|];split;[exact Evaluated|].
  eapply evaluated_numerical_recipe_nonnegative;exact Evaluated.
Defined.
Definition source_represented_step (handle:numerical_source_handle) := represented_numerical_step
  (session_original _ session) (source_context_meaning relations) (source_context_of context)
  (source_context_order context) (source_context_slots context) target (numerical_handle_source handle)
  (session_selector _ session) (session_schema _ session) (numerical_handle_checked handle).
Record numerical_source_transition (handle:numerical_source_handle) := {
  numerical_transition_step:source_represented_step handle;
  numerical_transition_fits:source_represented_fits
    (compose_represented_numerical_step (source_context_meaning relations) (source_context_of context)
      (source_context_order context) (source_context_slots context) target (session_original _ session)
      (session_selector _ session) (session_schema _ session) (session_admission _ session)
      (numerical_handle_candidate handle) numerical_transition_step)
}.
Definition compose_numerical_source_transition (handle:numerical_source_handle)
  (transition:numerical_source_transition handle) : numerical_source_handle :=
  {|numerical_handle_candidate:=compose_represented_numerical_step
      (source_context_meaning relations) (source_context_of context) (source_context_order context) (source_context_slots context)
      target (session_original _ session) (session_selector _ session) (session_schema _ session) (session_admission _ session)
      (numerical_handle_candidate handle) (numerical_transition_step handle transition);
    numerical_handle_fits:=numerical_transition_fits handle transition|}.
Definition exact_source_transition (handle:numerical_source_handle)
  (step:source_step target (numerical_handle_source handle) (session_selector _ session)
    (session_schema _ session) (numerical_handle_checked handle)) : numerical_source_transition handle.
Proof.
  assert (Indexed:forall input slot,source_stage_callers _ _ _ _ (numerical_handle_checked handle) input ->
    In slot (source_context_slots context input) ->source_indexed_recipe_context
      (session_original _ session) (source_context_meaning relations) input slot (source_context_of context input slot)).
  { intros input slot Caller Slot;apply source_context_indexed;[|exact Slot].
    apply (proj2 (source_stage_same_signature _ _ _ _ _ (SerialSourceStage (session_admission _ session))
      (numerical_handle_checked handle) (numerical_candidate_parameters _ _ _ _ _ _ _ (numerical_handle_core handle)) input));exact Caller. }
  refine {|numerical_transition_step:=represented_exact_step (session_original _ session)
    (source_context_meaning relations) (source_context_of context) (source_context_order context)
    (source_context_slots context) target (numerical_handle_source handle) (session_selector _ session)
    (session_schema _ session) (numerical_handle_checked handle) step Indexed|}.
  intros input slot Caller Slot.
  destruct (numerical_handle_fits handle input slot Caller Slot) as [old [limit [Old [Limit Fits]]]].
  exists (old+0),limit;split;[|split;[exact Limit|lia]].
  cbn [source_represented_recipe compose_represented_numerical_step add_numerical_recipe_evidence
    represented_candidate_evidence represented_exact_step wrap_numerical_step represented_step_evidence
    zero_numerical_recipe_evidence evidenced_recipe evaluate_numerical_recipe recipe_option_add].
  fold (source_represented_recipe (numerical_handle_candidate handle)).
  rewrite Old;reflexivity.
Defined.
Definition embed_exact_source_handle (handle:source_handle target session) : numerical_source_handle.
Proof.
  pose (candidate:=({|numerical_candidate_source:=stage_source _ _ _ _ _ handle;
      numerical_candidate_checked:=stage_checked _ _ _ _ _ handle;
      numerical_candidate_parameters:=stage_parameters _ _ _ _ _ handle;
      numerical_candidate_budget:=fun _ _=>0;
      numerical_candidate_refinement:=exact_stage_numerical_refinement (source_context_order context)
        (source_context_slots context) _ _ _ _ _ _ _ (stage_refinement _ _ _ _ _ handle);
      numerical_candidate_generation:=stage_generation _ _ _ _ _ handle|}:numerical_source_candidate
      (source_context_order context) (source_context_slots context) target (session_original _ session)
      (session_selector _ session) (session_schema _ session) (session_admission _ session))).
  refine {|numerical_handle_candidate:={|represented_candidate:=candidate;
    represented_candidate_evidence:=zero_numerical_recipe_evidence (session_original _ session)
      (source_context_meaning relations) (source_context_of context) _ _ (source_context_indexed context)|}|}.
  intros input slot Caller Slot.
  destruct (@source_context_limit_total _ _ _ _ context input slot Caller Slot) as [limit [Evaluated Meaning]].
  exists 0,limit;split;[reflexivity|];split;[exact Evaluated|].
  eapply evaluated_numerical_recipe_nonnegative;exact Evaluated.
Defined.
Theorem embed_exact_source_handle_recipe : forall handle,
  numerical_handle_recipe (embed_exact_source_handle handle)=RecipeZero.
Proof. reflexivity. Qed.
Theorem embed_exact_source_handle_source : forall handle,
  numerical_handle_source (embed_exact_source_handle handle)=stage_source _ _ _ _ _ handle.
Proof. reflexivity. Qed.
Theorem embed_exact_source_handle_generation : forall handle,
  numerical_handle_generation (embed_exact_source_handle handle)=stage_generation _ _ _ _ _ handle.
Proof. reflexivity. Qed.
Theorem numerical_handle_signature : forall handle,
  source_stage_parameters _ _ _ _ (SerialSourceStage (session_admission _ session))=
    source_stage_parameters _ _ _ _ (numerical_handle_checked handle).
Proof. intros;apply numerical_candidate_parameters. Qed.
Theorem numerical_handle_completion : forall handle input,
  source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) input ->
  exists memory,source_stage_outcome _ _ _ _ (numerical_handle_checked handle) input memory.
Proof. intros;apply represented_candidate_recipe_completion;assumption. Qed.
Theorem numerical_handle_acceptance : forall handle input actual,
  source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) input ->
  source_stage_outcome _ _ _ _ (numerical_handle_checked handle) input actual ->
  exists reference,source_stage_outcome _ _ _ _ (SerialSourceStage (session_admission _ session)) input reference /\
    budgeted_memory_observation (source_context_order context) (source_context_slots context input)
      (fun slot=>numerical_recipe_value (source_context_limit context) (source_context_of context input slot)) reference actual.
Proof. intros;apply represented_candidate_recipe_acceptance with
  (current:=numerical_handle_candidate handle);[exact (numerical_handle_fits handle)|assumption|assumption]. Qed.
Theorem numerical_handle_source_context : forall (handle:numerical_source_handle) input slot,
  source_stage_callers _ _ _ _ (SerialSourceStage (session_admission _ session)) input ->
  In slot (source_context_slots context input) ->
  source_indexed_recipe_context (session_original _ session) (source_context_meaning relations)
    input slot (source_context_of context input slot).
Proof. intros;apply source_context_indexed;assumption. Qed.
Theorem numerical_transition_generation : forall handle transition,
  numerical_handle_generation (compose_numerical_source_transition handle transition)=S(numerical_handle_generation handle).
Proof. reflexivity. Qed.
Theorem numerical_transition_recipe : forall handle transition,
  numerical_handle_recipe (compose_numerical_source_transition handle transition)=RecipeAdd
    (numerical_handle_recipe handle)
    (evidenced_recipe _ _ _ _ _ _ (represented_step_evidence _ _ _ _ _ _ _ _ _ _
      (numerical_transition_step handle transition))).
Proof. reflexivity. Qed.
End Handles.
