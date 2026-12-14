(** * Numerical steps over common legacy and compiler-owned execution stages.
    Candidate completion uses the actual stage admission. Caller meaning is
    derived from parameters; error accounting remains indexed by original input. *)
From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.ir Require Import NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence NormalizedInvocation Invocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Framework Require Import SourceAdmission SourceInputContract SourceFamily SourceLaunch SourcePass NumericalSourcePass OwnedSourceStage OwnedSourcePreparation OwnedStageRepresentation.
From Kcert.Spec.problem Require Import BaselineSource InputContract.
Import ListNotations.
Open Scope Z_scope.

(** Caller meaning for the common stage is derived from its actual parameters. *)
Theorem execution_stage_parameter_domain : forall target source selector schema
  (stage:checked_execution_stage target source selector schema) input,
  execution_stage_callers _ _ _ _ stage input <->
  exists values entries,input=serial_input values entries /\
    input_contract_valid (source_contract_index target) (source_contract_memory target)
      (map snd (execution_stage_parameters _ _ _ _ stage)) schema (input_values input) (input_caller input) /\
    caller_globalsb entries=true.
Proof.
  intros target source selector schema [previous|original original_selector previous shape owned] input.
  - unfold execution_stage_callers,execution_stage_parameters,source_stage_callers,
      source_stage_parameters,launch_caller_contract,decoded_input_contract;reflexivity.
  - cbn [execution_stage_callers execution_stage_parameters].
    rewrite (owned_stage_parameter_preservation _ _ _ _ _ _ _ _ owned).
    unfold owned_stage_callers,source_stage_callers,source_stage_parameters,
      launch_caller_contract,decoded_input_contract;reflexivity.
Qed.
Theorem execution_stage_same_signature : forall target first second selector schema
  (before:checked_execution_stage target first selector schema)
  (after:checked_execution_stage target second selector schema),
  execution_stage_parameters _ _ _ _ before=execution_stage_parameters _ _ _ _ after ->
  forall input,execution_stage_callers _ _ _ _ before input <->execution_stage_callers _ _ _ _ after input.
Proof.
  intros target first second selector schema before after Signature input.
  rewrite !execution_stage_parameter_domain,Signature;reflexivity.
Qed.
Definition execution_stage_refines target first second selector schema
  (before:checked_execution_stage target first selector schema)
  (after:checked_execution_stage target second selector schema) :=
  forall input memory,execution_stage_callers _ _ _ _ before input ->
    execution_stage_outcome _ _ _ _ after input memory ->execution_stage_outcome _ _ _ _ before input memory.
Theorem execution_stage_refines_refl : forall target source selector schema
  (stage:checked_execution_stage target source selector schema),
  execution_stage_refines _ _ _ _ _ stage stage.
Proof. intros target source selector schema stage input memory Caller Outcome;exact Outcome. Qed.


Definition numerical_execution_refines (premise:normalized_invocation_input->Prop) order slots budget target first second selector schema
  (before:checked_execution_stage target first selector schema)
  (after:checked_execution_stage target second selector schema) : Prop :=
  forall input actual,execution_stage_callers _ _ _ _ before input -> premise input ->
    execution_stage_outcome _ _ _ _ after input actual ->
    exists reference,execution_stage_outcome _ _ _ _ before input reference /\
      budgeted_memory_observation order (slots input) (budget input) reference actual.

Theorem exact_execution_numerical_refinement : forall premise order slots target first second selector schema
  (before:checked_execution_stage target first selector schema)
  (after:checked_execution_stage target second selector schema),
  execution_stage_refines _ _ _ _ _ before after ->
  numerical_execution_refines premise order slots (fun _ _=>0) _ _ _ _ _ before after.
Proof.
  intros premise order slots target first second selector schema before after Hr input actual Hi _ Ho.
  exists actual;split;[apply Hr;assumption|].
  apply budgeted_observation_exact;[intros;lia|apply byte_memory_equiv_refl].
Qed.
Theorem numerical_execution_refines_trans : forall premise order slots first_budget second_budget target first middle last selector schema
  (before:checked_execution_stage target first selector schema)
  (between:checked_execution_stage target middle selector schema)
  (after:checked_execution_stage target last selector schema),
  execution_stage_parameters _ _ _ _ before=execution_stage_parameters _ _ _ _ between ->
  numerical_execution_refines premise order slots first_budget _ _ _ _ _ before between ->
  numerical_execution_refines premise order slots second_budget _ _ _ _ _ between after ->
  numerical_execution_refines premise order slots (fun input slot=>first_budget input slot+second_budget input slot)
    _ _ _ _ _ before after.
Proof.
  intros premise order slots first_budget second_budget target first middle last selector schema before between after Ep Hfirst Hsecond input actual Hi Hp Ho.
  assert (Hm:execution_stage_callers _ _ _ _ between input).
  { apply (proj1 (execution_stage_same_signature _ _ _ _ _ before between Ep input));exact Hi. }
  destruct (Hsecond input actual Hm Hp Ho) as [intermediate [Hout Hobs]].
  destruct (Hfirst input intermediate Hi Hp Hout) as [reference [Href Hobs']].
  exists reference;split;[exact Href|]. eapply budgeted_observation_trans;eassumption.
Qed.

Record numerical_execution_step premise order slots target source selector schema
  (checked:checked_execution_stage target source selector schema) := {
  numerical_execution_step_source : normalized_module;
  numerical_execution_step_checked : checked_execution_stage target numerical_execution_step_source selector schema;
  numerical_execution_step_parameters : execution_stage_parameters _ _ _ _ checked=
    execution_stage_parameters _ _ _ _ numerical_execution_step_checked;
  numerical_execution_step_budget : _ -> floating_output_slot -> Z;
  numerical_execution_step_refinement : numerical_execution_refines premise order slots numerical_execution_step_budget
    _ _ _ _ _ checked numerical_execution_step_checked
}.

Record numerical_execution_candidate premise order slots target original selector schema
  (initial:checked_serial_source target original selector schema) := {
  numerical_execution_candidate_source : normalized_module;
  numerical_execution_candidate_checked : checked_execution_stage target numerical_execution_candidate_source selector schema;
  numerical_execution_candidate_parameters : execution_stage_parameters _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial))=
    execution_stage_parameters _ _ _ _ numerical_execution_candidate_checked;
  numerical_execution_candidate_budget : _ -> floating_output_slot -> Z;
  numerical_execution_candidate_refinement : numerical_execution_refines premise order slots numerical_execution_candidate_budget
    _ _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) numerical_execution_candidate_checked;
  numerical_execution_candidate_generation : nat
}.
Definition initial_numerical_execution_candidate premise order slots target original selector schema initial
  : numerical_execution_candidate premise order slots target original selector schema initial :=
  {|numerical_execution_candidate_source:=original;
    numerical_execution_candidate_checked:=ExistingExecutionStage (SerialSourceStage initial);
    numerical_execution_candidate_parameters:=eq_refl;
    numerical_execution_candidate_budget:=fun _ _=>0;
    numerical_execution_candidate_refinement:=exact_execution_numerical_refinement premise order slots _ _ _ _ _ _ _
      (execution_stage_refines_refl _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)));
    numerical_execution_candidate_generation:=0|}.

Definition compose_numerical_execution_step premise order slots target original selector schema initial
  (current:numerical_execution_candidate premise order slots target original selector schema initial)
  (step:numerical_execution_step premise order slots target (numerical_execution_candidate_source _ _ _ _ _ _ _ _ current)
    selector schema (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ current))
  : numerical_execution_candidate premise order slots target original selector schema initial :=
  {|numerical_execution_candidate_source:=numerical_execution_step_source _ _ _ _ _ _ _ _ step;
    numerical_execution_candidate_checked:=numerical_execution_step_checked _ _ _ _ _ _ _ _ step;
    numerical_execution_candidate_parameters:=eq_trans (numerical_execution_candidate_parameters _ _ _ _ _ _ _ _ current)
      (numerical_execution_step_parameters _ _ _ _ _ _ _ _ step);
    numerical_execution_candidate_budget:=fun input slot=>numerical_execution_candidate_budget _ _ _ _ _ _ _ _ current input slot+
      numerical_execution_step_budget _ _ _ _ _ _ _ _ step input slot;
    numerical_execution_candidate_refinement:=numerical_execution_refines_trans premise order slots _ _ _ _ _ _ _ _ _ _ _
      (numerical_execution_candidate_parameters _ _ _ _ _ _ _ _ current)
      (numerical_execution_candidate_refinement _ _ _ _ _ _ _ _ current)
      (numerical_execution_step_refinement _ _ _ _ _ _ _ _ step);
    numerical_execution_candidate_generation:=S (numerical_execution_candidate_generation _ _ _ _ _ _ _ _ current)|}.

Definition numerical_execution_candidate_within_limit premise order slots target original selector schema initial
  (current:numerical_execution_candidate premise order slots target original selector schema initial) limit : Prop :=
  forall input,execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) input ->
    forall slot,In slot (slots input) -> numerical_execution_candidate_budget _ _ _ _ _ _ _ _ current input slot<=limit input slot.

Theorem numerical_execution_candidate_acceptance : forall premise order slots target original selector schema initial
  (current:numerical_execution_candidate premise order slots target original selector schema initial) limit,
  numerical_execution_candidate_within_limit _ _ _ _ _ _ _ _ current limit ->
  forall input actual,execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) input ->
    premise input ->
    execution_stage_outcome _ _ _ _ (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ current) input actual ->
    exists reference,execution_stage_outcome _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) input reference /\
      budgeted_memory_observation order (slots input) (limit input) reference actual.
Proof.
  intros premise order slots target original selector schema initial current limit Hlimit input actual Hi Hp Ho.
  destruct (numerical_execution_candidate_refinement _ _ _ _ _ _ _ _ current input actual Hi Hp Ho) as [reference [Hr Hb]].
  exists reference;split;[exact Hr|]. eapply budgeted_observation_monotone;[apply Hlimit;exact Hi|exact Hb].
Qed.
Theorem numerical_execution_candidate_completion : forall premise order slots target original selector schema initial
  (current:numerical_execution_candidate premise order slots target original selector schema initial) input,
  execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial)) input ->
  exists memory,execution_stage_outcome _ _ _ _ (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ current) input memory.
Proof.
  intros;apply execution_stage_outcome_exists.
  apply (proj1 (execution_stage_same_signature _ _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial))
    (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ current)
    (numerical_execution_candidate_parameters _ _ _ _ _ _ _ _ current) input));exact H.
Qed.

(** Existing proved steps embed with their complete budget and outcome meaning. *)
Definition lift_legacy_numerical_step premise order slots target source selector schema checked
  (step:numerical_source_step order slots target source selector schema checked)
  : numerical_execution_step premise order slots target source selector schema (ExistingExecutionStage checked) :=
  @Build_numerical_execution_step premise order slots target source selector schema (ExistingExecutionStage checked)
    (numerical_step_source _ _ _ _ _ _ _ step)
    (ExistingExecutionStage(numerical_step_checked _ _ _ _ _ _ _ step))
    (numerical_step_parameters _ _ _ _ _ _ _ step)
    (numerical_step_budget _ _ _ _ _ _ _ step)
    (fun input actual Hi _ Ho=>numerical_step_refinement _ _ _ _ _ _ _ step input actual Hi Ho).
Definition lift_legacy_numerical_candidate premise order slots target original selector schema initial
  (candidate:numerical_source_candidate order slots target original selector schema initial)
  :numerical_execution_candidate premise order slots target original selector schema initial :=
  @Build_numerical_execution_candidate premise order slots target original selector schema initial
    (numerical_candidate_source _ _ _ _ _ _ _ candidate)
    (ExistingExecutionStage(numerical_candidate_checked _ _ _ _ _ _ _ candidate))
    (numerical_candidate_parameters _ _ _ _ _ _ _ candidate)
    (numerical_candidate_budget _ _ _ _ _ _ _ candidate)
    (fun input actual Hi _ Ho=>numerical_candidate_refinement _ _ _ _ _ _ _ candidate input actual Hi Ho)
    (numerical_candidate_generation _ _ _ _ _ _ _ candidate).
Theorem lifted_legacy_step_budget : forall premise order slots target source selector schema checked step,
  numerical_execution_step_budget _ _ _ _ _ _ _ _(lift_legacy_numerical_step premise order slots target source selector schema checked step)=
    numerical_step_budget _ _ _ _ _ _ _ step.
Proof. reflexivity. Qed.
Theorem lifted_legacy_candidate_budget : forall premise order slots target original selector schema initial candidate,
  numerical_execution_candidate_budget _ _ _ _ _ _ _ _(lift_legacy_numerical_candidate premise order slots target original selector schema initial candidate)=
    numerical_candidate_budget _ _ _ _ _ _ _ candidate.
Proof. reflexivity. Qed.
Theorem lifted_legacy_candidate_composition_budget : forall premise order slots target original selector schema initial current step,
  numerical_execution_candidate_budget _ _ _ _ _ _ _ _
    (compose_numerical_execution_step premise order slots target original selector schema initial
      (lift_legacy_numerical_candidate premise _ _ _ _ _ _ _ current)
      (lift_legacy_numerical_step premise _ _ _ _ _ _ _ step))=
  numerical_candidate_budget _ _ _ _ _ _ _ (compose_numerical_step _ _ _ _ _ _ _ current step).
Proof. reflexivity. Qed.
Theorem lifted_legacy_candidate_composition_stage : forall premise order slots target original selector schema initial current step,
  numerical_execution_candidate_checked _ _ _ _ _ _ _ _
    (compose_numerical_execution_step premise order slots target original selector schema initial
      (lift_legacy_numerical_candidate premise _ _ _ _ _ _ _ current)
      (lift_legacy_numerical_step premise _ _ _ _ _ _ _ step))=
  ExistingExecutionStage(numerical_candidate_checked _ _ _ _ _ _ _
    (compose_numerical_step _ _ _ _ _ _ _ current step)).
Proof. reflexivity. Qed.
