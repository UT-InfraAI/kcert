(** * Numerical source-stage steps with input-bound, additive error accounting.
    Stages retain admission and the original caller signature. Exact extensions
    embed with zero additional error. No approximate rewrite is registered here. *)
From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.ir Require Import NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Framework Require Import SourceAdmission SourceFamily SourceLaunch SourcePass.
Open Scope Z_scope.

Definition numerical_stage_refines order slots budget target first second selector schema
  (before:checked_source_stage target first selector schema)
  (after:checked_source_stage target second selector schema) : Prop :=
  forall input actual,source_stage_callers _ _ _ _ before input ->
    source_stage_outcome _ _ _ _ after input actual ->
    exists reference,source_stage_outcome _ _ _ _ before input reference /\
      budgeted_memory_observation order (slots input) (budget input) reference actual.

(** The checked numerical stage guarantee is the specification's numerical refinement. *)
Theorem numerical_stage_refines_spec : forall order slots budget target first second selector schema
  (before:checked_source_stage target first selector schema) (after:checked_source_stage target second selector schema),
  numerical_stage_refines order slots budget _ _ _ _ _ before after <->
  source_numerical_refines order slots budget target first second selector schema (source_stage_kernel _ _ _ _ before)
    (source_stage_launch _ _ _ _ before) (source_stage_launch _ _ _ _ after).
Proof. intros;reflexivity. Qed.
Theorem exact_stage_numerical_refinement : forall order slots target first second selector schema
  (before:checked_source_stage target first selector schema)
  (after:checked_source_stage target second selector schema),
  source_stage_refines _ _ _ _ _ before after ->
  numerical_stage_refines order slots (fun _ _=>0) _ _ _ _ _ before after.
Proof.
  intros order slots target first second selector schema before after Hr input actual Hi Ho.
  exists actual;split;[apply Hr;assumption|].
  apply budgeted_observation_exact;[intros;lia|apply byte_memory_equiv_refl].
Qed.
Theorem numerical_stage_refines_trans : forall order slots first_budget second_budget target first middle last selector schema
  (before:checked_source_stage target first selector schema)
  (between:checked_source_stage target middle selector schema)
  (after:checked_source_stage target last selector schema),
  source_stage_parameters _ _ _ _ before=source_stage_parameters _ _ _ _ between ->
  numerical_stage_refines order slots first_budget _ _ _ _ _ before between ->
  numerical_stage_refines order slots second_budget _ _ _ _ _ between after ->
  numerical_stage_refines order slots (fun input slot=>first_budget input slot+second_budget input slot)
    _ _ _ _ _ before after.
Proof.
  intros order slots first_budget second_budget target first middle last selector schema before between after Ep Hfirst Hsecond input actual Hi Ho.
  assert (Hm:source_stage_callers _ _ _ _ between input).
  { apply (proj1 (source_stage_same_signature _ _ _ _ _ before between Ep input));exact Hi. }
  destruct (Hsecond input actual Hm Ho) as [intermediate [Hout Hobs]].
  destruct (Hfirst input intermediate Hi Hout) as [reference [Href Hobs']].
  exists reference;split;[exact Href|]. eapply budgeted_observation_trans;eassumption.
Qed.

Record numerical_source_step order slots target source selector schema
  (checked:checked_source_stage target source selector schema) := {
  numerical_step_source : normalized_module;
  numerical_step_checked : checked_source_stage target numerical_step_source selector schema;
  numerical_step_parameters : source_stage_parameters _ _ _ _ checked=
    source_stage_parameters _ _ _ _ numerical_step_checked;
  numerical_step_budget : _ -> floating_output_slot -> Z;
  numerical_step_refinement : numerical_stage_refines order slots numerical_step_budget
    _ _ _ _ _ checked numerical_step_checked
}.

Definition lift_exact_source_step order slots target source selector schema checked
  (step:source_step target source selector schema checked)
  : numerical_source_step order slots target source selector schema checked :=
  {|numerical_step_source:=step_source _ _ _ _ _ step;
    numerical_step_checked:=step_checked _ _ _ _ _ step;
    numerical_step_parameters:=step_parameters _ _ _ _ _ step;
    numerical_step_budget:=fun _ _=>0;
    numerical_step_refinement:=exact_stage_numerical_refinement order slots _ _ _ _ _ _ _
      (step_refinement _ _ _ _ _ step)|}.

Record numerical_source_candidate order slots target original selector schema
  (initial:checked_serial_source target original selector schema) := {
  numerical_candidate_source : normalized_module;
  numerical_candidate_checked : checked_source_stage target numerical_candidate_source selector schema;
  numerical_candidate_parameters : source_stage_parameters _ _ _ _ (SerialSourceStage initial)=
    source_stage_parameters _ _ _ _ numerical_candidate_checked;
  numerical_candidate_budget : _ -> floating_output_slot -> Z;
  numerical_candidate_refinement : numerical_stage_refines order slots numerical_candidate_budget
    _ _ _ _ _ (SerialSourceStage initial) numerical_candidate_checked;
  numerical_candidate_generation : nat
}.
Definition initial_numerical_candidate order slots target original selector schema initial
  : numerical_source_candidate order slots target original selector schema initial :=
  {|numerical_candidate_source:=original;
    numerical_candidate_checked:=SerialSourceStage initial;
    numerical_candidate_parameters:=eq_refl;
    numerical_candidate_budget:=fun _ _=>0;
    numerical_candidate_refinement:=exact_stage_numerical_refinement order slots _ _ _ _ _ _ _
      (source_stage_refines_refl _ _ _ _ (SerialSourceStage initial));
    numerical_candidate_generation:=0|}.

Definition compose_numerical_step order slots target original selector schema initial
  (current:numerical_source_candidate order slots target original selector schema initial)
  (step:numerical_source_step order slots target (numerical_candidate_source _ _ _ _ _ _ _ current)
    selector schema (numerical_candidate_checked _ _ _ _ _ _ _ current))
  : numerical_source_candidate order slots target original selector schema initial :=
  {|numerical_candidate_source:=numerical_step_source _ _ _ _ _ _ _ step;
    numerical_candidate_checked:=numerical_step_checked _ _ _ _ _ _ _ step;
    numerical_candidate_parameters:=eq_trans (numerical_candidate_parameters _ _ _ _ _ _ _ current)
      (numerical_step_parameters _ _ _ _ _ _ _ step);
    numerical_candidate_budget:=fun input slot=>numerical_candidate_budget _ _ _ _ _ _ _ current input slot+
      numerical_step_budget _ _ _ _ _ _ _ step input slot;
    numerical_candidate_refinement:=numerical_stage_refines_trans order slots _ _ _ _ _ _ _ _ _ _ _
      (numerical_candidate_parameters _ _ _ _ _ _ _ current)
      (numerical_candidate_refinement _ _ _ _ _ _ _ current)
      (numerical_step_refinement _ _ _ _ _ _ _ step);
    numerical_candidate_generation:=S (numerical_candidate_generation _ _ _ _ _ _ _ current)|}.

Definition numerical_candidate_within_limit order slots target original selector schema initial
  (current:numerical_source_candidate order slots target original selector schema initial) limit : Prop :=
  forall input,source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->
    forall slot,In slot (slots input) -> numerical_candidate_budget _ _ _ _ _ _ _ current input slot<=limit input slot.

Theorem numerical_candidate_acceptance : forall order slots target original selector schema initial
  (current:numerical_source_candidate order slots target original selector schema initial) limit,
  numerical_candidate_within_limit _ _ _ _ _ _ _ current limit ->
  forall input actual,source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->
    source_stage_outcome _ _ _ _ (numerical_candidate_checked _ _ _ _ _ _ _ current) input actual ->
    exists reference,source_stage_outcome _ _ _ _ (SerialSourceStage initial) input reference /\
      budgeted_memory_observation order (slots input) (limit input) reference actual.
Proof.
  intros order slots target original selector schema initial current limit Hlimit input actual Hi Ho.
  destruct (numerical_candidate_refinement _ _ _ _ _ _ _ current input actual Hi Ho) as [reference [Hr Hb]].
  exists reference;split;[exact Hr|]. eapply budgeted_observation_monotone;[apply Hlimit;exact Hi|exact Hb].
Qed.
Theorem numerical_candidate_completion : forall order slots target original selector schema initial
  (current:numerical_source_candidate order slots target original selector schema initial) input,
  source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->
  exists memory,source_stage_outcome _ _ _ _ (numerical_candidate_checked _ _ _ _ _ _ _ current) input memory.
Proof.
  intros;apply source_stage_outcome_exists.
  apply (proj1 (source_stage_same_signature _ _ _ _ _ (SerialSourceStage initial)
    (numerical_candidate_checked _ _ _ _ _ _ _ current)
    (numerical_candidate_parameters _ _ _ _ _ _ _ current) input));exact H.
Qed.
