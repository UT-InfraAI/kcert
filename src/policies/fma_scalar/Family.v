(** * Nonempty universal FP16 and FP32 source families with conditional acceptance. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding FloatingValue StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory ThreadStep Interleaving Barrier Trace Progress CollectiveRank
  StaticAttributions AttributedInvocation NormalizedInvocation MemoryEquivalence PhaseAdmission OperationalConfluence FloatingExecution.
From Kcert.Spec.problem Require Import BaselineSource FloatingSource FloatingObservation.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Policies.fma_scalar Require Import Model Coupling Normalized.
Import ListNotations.
Open Scope list_scope.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition fma_family_contract format input := exists x y z,fma_input_valid format x y z /\ input=fma_input format x y z.
Definition fma_output_spec format input memory := exists x y z,fma_input_valid format x y z /\ input=fma_input format x y z /\
  floating_memory_observation LittleEndian (fma_slots format) (fma_output format (fma_reference format x y z)) memory.
Lemma fma_family_nonempty : forall format,exists input,fma_family_contract format input.
Proof. intros format;exists (fma_input format 0 0 0);exists 0,0,0;split;[destruct format;vm_compute;repeat split;congruence|reflexivity]. Qed.
Definition fma_problem (format:floating_format) : floating_baseline_problem.
Proof.
  refine {|floating_problem_contract:=fma_family_contract format;floating_problem_order:=LittleEndian;
    floating_problem_slots:=fun _=>fma_slots format;floating_problem_spec:=fma_output_spec format|}.
  - intros input memory [x [y [z [Hv [Ei Ho]]]]];exact (proj2 (floating_memory_observation_defined _ _ _ _ Ho)).
  - intros input left right Ho [x [y [z [Hv [Ei Hleft]]]]];exists x,y,z;split;[exact Hv|];split;[exact Ei|].
    eapply floating_memory_observation_trans;eassumption.
Defined.
Lemma fma_output_caller_equiv : forall format x y z raw,
  byte_memory_equiv (fma_output format raw) (caller_result (fma_input format x y z) (fma_output format raw)).
Proof.
  intros format x y z raw [|id];cbn [caller_result fma_input input_caller fma_entries existsb entry_identity Nat.eqb].
  - exact (byte_memory_equiv_refl (fma_output format raw) 0%nat).
  - exact I.
Qed.
Lemma fma_caller_coupling : forall format x y z,fma_input_valid format x y z ->
  numerical_source_coupling (fma_initial format x y z) LittleEndian (fma_slots format)
    (numerical_caller_observe (fma_input format x y z)) (fma_related format x y z).
Proof.
  intros format x y z Hv;constructor.
  - apply FmaInitial.
  - intros reference actual action next events Hr Hstep;eapply fma_numerical_coupled_step;eassumption.
  - apply fma_related_finished.
  - intros reference actual Hr He;eapply fma_related_enabled;eassumption.
  - intros reference actual Hr Hfinished;destruct Hr;
      try (exfalso;eapply fma_running_unfinished;exact Hfinished).
    change (floating_memory_observation LittleEndian (fma_slots format)
      (caller_result (fma_input format x y z) (fma_output format (fma_reference format x y z)))
      (caller_result (fma_input format x y z) (fma_output format raw))).
    eapply floating_observation_transport;[apply fma_output_caller_equiv|apply fma_output_caller_equiv|].
    apply floating_writes_observation;exact H.
Qed.
Definition fma_reference_family device format `{floating_arithmetic_format format} digest receipt
  (Ht:check_target_request (a100_floating_default_target device) fma_shape [] 0 "fma_scalar" digest receipt=true)
  : admitted_source_family (a100_floating_default_target device) (fma_module format) fma_selector 0 digest receipt (fma_family_contract format).
Proof.
  constructor;[apply fma_family_nonempty| |].
  - intros input [x [y [z [Hv ->]]]];destruct (fma_invocation_prepared device format x y z digest receipt Hv Ht) as [prepared [Ep Ei]];
      exists prepared;exact Ep.
  - intros input prepared [x [y [z [Hv ->]]]] Ep.
    destruct (fma_invocation_prepared device format x y z digest receipt Hv Ht) as [checked [Ec Ei]].
    rewrite Ep in Ec;inversion Ec;subst checked;rewrite Ei;apply fma_source_certificate;exact Hv.
Defined.
Definition fma_floating_family device format `{floating_arithmetic_format format} digest receipt
  (Ht:check_target_request (a100_floating_default_target device) fma_shape [] 0 "fma_scalar" digest receipt=true)
  : admitted_floating_source_family (a100_floating_default_target device) (fma_module format) fma_selector 0 digest receipt (fma_problem format).
Proof.
  constructor.
  - exact (fma_reference_family device format digest receipt Ht).
  -
    intros input prepared [x [y [z [Hv ->]]]] Ep.
  destruct (fma_invocation_prepared device format x y z digest receipt Hv Ht) as [checked [Ec Ei]].
  rewrite Ep in Ec;inversion Ec;subst checked;rewrite Ei.
  exists (fma_related format x y z);apply fma_caller_coupling;exact Hv.
  - intros input prepared final events [x [y [z [Hv ->]]]] Ep Hrun.
    destruct (fma_invocation_prepared device format x y z digest receipt Hv Ht) as [checked [Ec Ei]].
    rewrite Ep in Ec;inversion Ec;subst checked;rewrite Ei in Hrun.
    eapply fma_numerical_trace_order;[exact Hv|exact Hrun].
Defined.
Theorem fma_canonical_refinement : forall device format `{floating_arithmetic_format format} digest receipt,
  check_target_request (a100_floating_default_target device) fma_shape [] 0 "fma_scalar" digest receipt=true ->
  canonical_source_refinement (a100_floating_default_target device) (fma_module format) fma_selector 0 digest receipt
    (floating_reference_problem (fma_problem format)).
Proof.
  intros device format Harith digest receipt Ht input prepared schedule final events [x [y [z [Hv ->]]]] Ep Ephase.
  destruct (fma_invocation_prepared device format x y z digest receipt Hv Ht) as [checked [Ec Ei]].
  rewrite Ep in Ec;inversion Ec;subst checked;rewrite Ei in Ephase.
  destruct (phase_source_reference_exists _ (fma_source_certificate format x y z Hv))
    as [reference_schedule [reference [reference_events [Er [Etrace [Hfinished Hrest]]]]]].
  rewrite Ephase in Er;inversion Er;subst reference_schedule reference reference_events.
  assert (Hmax:numerical_maximal (fma_initial format x y z) final events).
  { split;[apply reference_execution_numerical with schedule;exact Etrace|apply finished_no_numerical_action;exact Hfinished]. }
  destruct (fma_all_numerical_results _ _ _ _ _ _ Hv Hmax) as [_ Ho].
  exists x,y,z;split;[exact Hv|];split;[reflexivity|].
  change (floating_memory_observation LittleEndian (fma_slots format) (fma_output format (fma_reference format x y z))
    (caller_result (fma_input format x y z) (collective_memory final))).
  eapply floating_observation_transport;[apply byte_memory_equiv_refl| |exact Ho].
  destruct (numerical_reachable_simulation _ _ _ _ _ (fma_source_coupling format x y z Hv) final
    (numerical_execution_reachable _ _ _ _ (NumericalInitial _) (proj1 Hmax))) as [canonical [Hreach Hr]].
  destruct Hr;try (exfalso;eapply fma_running_unfinished;exact Hfinished);apply fma_output_caller_equiv.
Qed.
Theorem fma_family_all_results : forall device format `{floating_arithmetic_format format} digest receipt
  (Ht:check_target_request (a100_floating_default_target device) fma_shape [] 0 "fma_scalar" digest receipt=true) input prepared final events,
  fma_family_contract format input -> prepare_normalized_invocation (a100_floating_default_target device) (fma_module format) fma_selector
    input 0 digest receipt=Returned prepared -> numerical_maximal (prepared_initial prepared) final events ->
  collective_finished final /\ fma_output_spec format input (numerical_caller_observe input final).
Proof.
  intros device format Harith digest receipt Ht;exact (floating_family_all_results_match _ _ _ _ _ _ _
    (fma_floating_family device format digest receipt Ht) (fma_canonical_refinement device format digest receipt Ht)).
Qed.
Theorem fma_family_complete : forall device format `{floating_arithmetic_format format} digest receipt
  (Ht:check_target_request (a100_floating_default_target device) fma_shape [] 0 "fma_scalar" digest receipt=true) input,
  fma_family_contract format input -> exists prepared final events,
    prepare_normalized_invocation (a100_floating_default_target device) (fma_module format) fma_selector input 0 digest receipt=Returned prepared /\
    numerical_maximal (prepared_initial prepared) final events /\ collective_finished final.
Proof. intros device format Harith digest receipt Ht;exact (floating_family_complete _ _ _ _ _ _ _ (fma_floating_family device format digest receipt Ht)). Qed.
