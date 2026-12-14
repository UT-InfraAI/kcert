(** * Universal source families for the fixed-shape ReLU problem. *)
From Kcert.Policies.kernelbench_relu Require Export Observation.
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.problem Require Import BaselineSource BaselinePass.
From Kcert.Spec.target Require Import Baseline Resources.
From Kcert.Spec.machine Require Import MemoryEquivalence Interleaving Barrier Trace Progress CollectiveRank
  PhaseAdmission PhaseSchedule StaticScratch AttributedInvocation NormalizedInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline Floating Minimum.
From Kcert.Policies.kernelbench_relu Require Import Program Model Normalized Initialization Collective Result.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition relu_source_family device program digest receipt
  (Ht:check_target_request (a100_floating_default_target device) (relu_shape program) [] 0 "relu" digest receipt=true)
  : admitted_source_family (a100_floating_default_target device) (relu_module program) relu_selector
      0 digest receipt (relu_family_contract program).
Proof.
  constructor;[apply relu_family_nonempty| |].
  - intros input [storage [raw [Hv [Hr ->]]]].
    destruct (relu_invocation_prepared device program storage raw digest receipt (proj1 Hv) Ht)
      as [prepared [Ep Ei]];exists prepared;exact Ep.
  - intros input prepared [storage [raw [Hv [Hr ->]]]] Ep.
    destruct (relu_invocation_prepared device program storage raw digest receipt (proj1 Hv) Ht)
      as [checked [Ec Ei]].
    rewrite Ep in Ec;inversion Ec;subst checked;rewrite Ei;apply relu_source_certificate;[exact (proj1 Hv)|exact Hr].
Defined.

Theorem relu_canonical_refinement : forall device program digest receipt,
  check_target_request (a100_floating_default_target device) (relu_shape program) [] 0 "relu" digest receipt=true ->
  canonical_source_refinement (a100_floating_default_target device) (relu_module program) relu_selector
    0 digest receipt (relu_problem_for program).
Proof.
  intros device program digest receipt Ht input prepared schedule final events Hcontract Ep Ephase.
  intros storage raw Hv Hr Ei;subst input.
  destruct (relu_invocation_prepared device program storage raw digest receipt (proj1 Hv) Ht)
    as [checked [Ec Einitial]].
  rewrite Ep in Ec;inversion Ec;subst checked;rewrite Einitial in Ephase.
  pose (certificate:=relu_source_certificate program storage raw (proj1 Hv) Hr).
  destruct (run_phase_schedule_complete _ (phase_operational _ certificate) _ _ (ReachInitial _) (Nat.le_refl _))
    as [reference_schedule [reference [reference_events [Ereference Hfinished]]]].
  rewrite Ephase in Ereference;inversion Ereference;subst reference_schedule reference reference_events.
  pose proof (run_phase_schedule_erasure _ _ _ _ _ Ephase) as Etrace.
  assert (Hreach:reachable_collective (relu_initial program storage raw) final)
    by (eapply run_trace_reachable;[constructor|exact Etrace]).
  pose proof (relu_reachable_finished_result _ _ _ _ (proj1 Hv) Hr Hreach Hfinished) as Hresult.
  change (relu_observed_result storage raw
    (caller_result (relu_invocation_input program storage raw) (collective_memory (retire_invocation final [])))).
  cbn [retire_invocation collective_memory retire_scratch].
  apply relu_observed_caller_projection;exact Hresult.
Qed.

Theorem relu_family_all_results : forall device program digest receipt
  (Ht:check_target_request (a100_floating_default_target device) (relu_shape program) [] 0 "relu" digest receipt=true)
  input prepared schedule final events,
  relu_family_contract program input ->
  prepare_normalized_invocation (a100_floating_default_target device) (relu_module program) relu_selector
    input 0 digest receipt=Returned prepared ->
  maximal_finite_execution (prepared_initial prepared) schedule final events ->
  relu_output_spec program input (caller_result input (collective_memory (retire_invocation final (input_instances input)))).
Proof.
  intros device program digest receipt Ht.
  exact (admitted_family_all_results_match _ _ _ _ _ _ (relu_problem_for program)
    (relu_source_family device program digest receipt Ht) (relu_canonical_refinement device program digest receipt Ht)).
Qed.

Theorem relu_family_execution : forall device program digest receipt
  (Ht:check_target_request (a100_floating_default_target device) (relu_shape program) [] 0 "relu" digest receipt=true) input,
  relu_family_contract program input -> exists prepared schedule final events,
  prepare_normalized_invocation (a100_floating_default_target device) (relu_module program) relu_selector input 0 digest receipt=Returned prepared /\
  execute_normalized_invocation (collective_variant (prepared_initial prepared)) (a100_floating_default_target device)
    (relu_module program) relu_selector input 0 digest receipt=Returned
      (schedule,(retire_invocation final (input_instances input),events)) /\ collective_finished final /\
  relu_output_spec program input (caller_result input (collective_memory (retire_invocation final (input_instances input)))).
Proof.
  intros device program digest receipt Ht input Hi.
  destruct (admitted_family_complete _ _ _ _ _ _ _ (relu_source_family device program digest receipt Ht) input Hi)
    as [prepared [schedule [final [events [Ep [Horigin [Ee [Etrace [Hfinished Hall]]]]]]]]].
  exists prepared,schedule,final,events;split;[exact Ep|];split;[exact Ee|];split;[exact Hfinished|].
  eapply relu_family_all_results;[exact Ht|exact Hi|exact Ep|eapply finished_execution_maximal;eassumption].
Qed.
