(** Source preservation needs admission, not an independent result formula.
    Rejection cases cover empty contracts, invalid sources, and observation loss. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingValue FloatingResult NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource BaselinePass SourceRefinement FloatingObservation FloatingSourceRefinement.
From Kcert.Policies.kernelbench_relu Require Import Observation.
From Kcert.Policies.fma_scalar Require Import Model.
From Kcert.Test.ir Require Import SourceFamilyRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Module Fixture := SourceFamilyRegression.

Definition plain_program : modeled_program :=
  {|program_target:=Fixture.target;program_source:=Fixture.source;program_selector:=Fixture.selector;
    program_dynamic:=0;program_digest:="family-binary";program_receipt:=Fixture.receipt;
    program_adapter:=identity_launch_adapter|}.
Definition plain_family : program_family Fixture.contract plain_program.
Proof.
  eapply transport_source_family;[exact Fixture.family|].
  intros actual;split.
  - intros Hi;exists actual;split;[exact Hi|reflexivity].
  - intros [input [Hi Ea]];cbn in Ea;subst actual;exact Hi.
Defined.
Definition plain_problem := exact_source_problem plain_program Fixture.contract.
Definition plain_admission := exact_source_admission _ _ plain_family.
Definition plain_candidate := initial_source_candidate plain_problem plain_admission.
Example initial_candidate_keeps_the_source : candidate_source _ plain_candidate=Fixture.source.
Proof. reflexivity. Qed.
Example source_contract_does_not_require_a_result :
  source_contract plain_problem (Fixture.input 0) /\ source_contract plain_problem (Fixture.input 4294967295).
Proof. exact Fixture.the_source_contract_accepts_more_than_one_argument. Qed.
Example every_valid_input_has_source_behavior : forall input,
  Fixture.contract input -> exists memory,problem_output_spec (source_behavior_problem plain_problem) input memory.
Proof.
  intros input Hi;destruct (program_outcome_exists _ _ plain_family input Hi) as [memory Hr].
  exists memory;apply exact_source_observed_result;exact Hr.
Qed.
Example self_refinement_needs_no_mathematical_spec : program_refines exact_source_observation Fixture.contract plain_program plain_program.
Proof.
  apply program_refines_reflexive;unfold program_observations_defined;intros input memory Hi Hr;exact I.
Qed.
Example source_preservation_composes : forall middle last,
  program_refines exact_source_observation Fixture.contract plain_program middle ->
  program_refines exact_source_observation Fixture.contract middle last ->
  program_refines exact_source_observation Fixture.contract plain_program last.
Proof. intros;eapply program_refines_transitive;eassumption. Qed.
Example an_empty_contract_cannot_admit_a_source : forall program,~program_family (fun _=>False) program.
Proof.
  intros program family;destruct (family_nonempty _ _ _ _ _ _ _ family) as [actual [input [Hi _]]];exact Hi.
Qed.

Definition invalid_program : modeled_program :=
  {|program_target:=Fixture.target;program_source:={|module_header:=module_header Fixture.source;
      module_symbol:=None;module_attributes:=[];module_items:=[]|};
    program_selector:=Fixture.selector;program_dynamic:=0;program_digest:="family-binary";
    program_receipt:=Fixture.receipt;program_adapter:=identity_launch_adapter|}.
Example an_unsupported_source_has_no_completed_outcome : forall memory,~program_outcome invalid_program (Fixture.input 0) memory.
Proof.
  intros memory [prepared [schedule [final [events [Ep _]]]]];vm_compute in Ep;discriminate.
Qed.
Example an_unsupported_source_has_no_admission : ~program_family Fixture.contract invalid_program.
Proof.
  intros family;destruct (program_outcome_exists _ _ family (Fixture.input 0)
    (proj1 source_contract_does_not_require_a_result)) as [memory Hr].
  exact (an_unsupported_source_has_no_completed_outcome memory Hr).
Qed.


Definition nan_policy := floating_source_observation LittleEndian (fun _=>fma_slots Binary32).
Definition empty_slot_policy := floating_source_observation LittleEndian (fun _=>[]).
Definition empty_slots_defined : program_observations_defined Fixture.contract plain_program empty_slot_policy.
Proof. intros input memory Hi Hr slot Hin;inversion Hin. Qed.
Definition plain_floating_admission := floating_source_admission plain_program Fixture.contract LittleEndian
  (fun _=>[]) plain_family empty_slots_defined.
Example floating_initial_source_uses_relational_preservation :
  canonical_source_refinement (program_target plain_program) (program_source plain_program) (program_selector plain_program)
    (program_dynamic plain_program) (program_digest plain_program) (program_receipt plain_program)
    (Kcert.Spec.problem.FloatingSource.floating_reference_problem
      (floating_source_behavior_problem plain_program Fixture.contract LittleEndian (fun _=>[]))).
Proof.
  apply (floating_candidate_canonical_refinement plain_program plain_program Fixture.contract LittleEndian
    (fun _=>[]) plain_floating_admission plain_family).
  - apply program_refines_reflexive;exact empty_slots_defined.
  - reflexivity.
Qed.
Example arithmetic_nan_policy_accepts_permitted_bits :
  observes nan_policy (Fixture.input 0) (fma_output Binary32 2143289344) (fma_output Binary32 4290777652).
Proof. apply floating_writes_observation;apply floating_result_equivb_spec;vm_compute;reflexivity. Qed.
Example exact_source_policy_preserves_nan_bits :
  ~observes exact_source_observation (Fixture.input 0) (fma_output Binary32 2143289344) (fma_output Binary32 4290777652).
Proof.
  intros He.
  assert (E:=floating_slot_value_byte_equiv LittleEndian _ _
    {|output_format:=Binary32;output_allocation:=0;output_offset:=0|} He).
  unfold fma_output in E.
  rewrite !floating_written_slot_value in E by (vm_compute;split;congruence);discriminate.
Qed.
Example arithmetic_policy_does_not_ignore_undeclared_bytes :
  ~observes (floating_source_observation LittleEndian (fun _=>[])) (Fixture.input 0)
    (fma_output Binary32 2143289344) (fma_output Binary32 4290777652).
Proof.
  intros [_ [Hframe _]];specialize (Hframe 0%nat 0).
  assert (Hout:~floating_output_byte [] 0 0) by (intros [slot [Hin _]];inversion Hin).
  specialize (Hframe Hout);vm_compute in Hframe;discriminate.
Qed.
Definition weak_problem : baseline_problem :=
  {|problem_input_contract:=Fixture.contract;problem_output_spec:=fun _ _=>True;
    problem_output_stable:=fun _ _ _ _ _=>I|}.
Example a_weak_output_spec_does_not_justify_the_compatibility_bridge : ~unique_problem_results weak_problem.
Proof.
  intros Hunique;apply exact_source_policy_preserves_nan_bits.
  exact (Hunique (Fixture.input 0) _ _ (proj1 source_contract_does_not_require_a_result) I I).
Qed.
Example pairwise_tolerance_is_not_a_composition_law :
  ~ (forall first middle last:Z,Z.abs (first-middle)<=1 -> Z.abs (middle-last)<=1 -> Z.abs (first-last)<=1).
Proof.
  intros H.
  assert (Ha:Z.abs (0-1)<=1) by (change (1<=1);lia).
  assert (Hb:Z.abs (1-2)<=1) by (change (1<=1);lia).
  pose proof (H 0 1 2 Ha Hb) as Hbad;change (2<=1) in Hbad;lia.
Qed.
