(** * Source coupling between reference execution and permitted arithmetic choices. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory Interleaving Barrier Trace Ordering TraceAdmission Progress FloatingExecution.
From Kcert.Spec.problem Require Import FloatingObservation.
Import ListNotations.
Record numerical_source_coupling initial order slots (observe:barrier_state->byte_memory)
    (related:barrier_state->barrier_state->Prop) := {
  numerical_coupling_initial:related initial initial;
  numerical_coupling_step:forall reference actual action next events,
    related reference actual -> numerical_action action actual next events -> exists after reference_events,
      traced_action action reference=Returned (after,reference_events) /\ related after next;
  numerical_coupling_finished:forall reference actual,related reference actual ->
    (collective_finished reference <-> collective_finished actual);
  numerical_coupling_enabled:forall reference actual,related reference actual ->
    enabled_action reference -> numerical_enabled actual;
  numerical_coupling_output:forall reference actual,related reference actual -> collective_finished reference ->
    floating_memory_observation order slots (observe reference) (observe actual);
}.
Theorem numerical_execution_simulation : forall initial order slots observe related
  (coupling:numerical_source_coupling initial order slots observe related) reference actual final events,
  related reference actual -> numerical_execution actual final events -> exists schedule canonical canonical_events,
    run_trace schedule reference=Returned (canonical,canonical_events) /\ related canonical final.
Proof.
  intros initial order slots observe related coupling reference actual final events Hr Hrun;revert reference Hr.
  induction Hrun;intros reference Hr.
  - exists [],reference,[];split;[reflexivity|exact Hr].
  - destruct (numerical_coupling_step _ _ _ _ _ coupling _ _ _ _ _ Hr H) as [after [first_reference [E Hafter]]].
    destruct (IHHrun after Hafter) as [schedule [canonical [canonical_events [Er Hfinal]]]].
    exists (action::schedule),canonical,(first_reference++canonical_events);split;[cbn [run_trace];rewrite E;cbn [bind_execution];rewrite Er;reflexivity|exact Hfinal].
Qed.
Theorem numerical_reachable_simulation : forall initial order slots observe related
  (coupling:numerical_source_coupling initial order slots observe related) actual,
  numerical_reachable initial actual -> exists reference,reachable_collective initial reference /\ related reference actual.
Proof.
  intros initial order slots observe related coupling actual Hr;induction Hr.
  - exists initial;split;[apply ReachInitial|exact (numerical_coupling_initial _ _ _ _ _ coupling)].
  - destruct IHHr as [reference [Hreachable Hrelated]].
    destruct (numerical_coupling_step _ _ _ _ _ coupling _ _ _ _ _ Hrelated H) as [after [first [E Hafter]]].
    exists after;split;[eapply ReachAction;eassumption|exact Hafter].
Qed.
Theorem numerical_coupling_local_safety : forall initial order slots observe related
  (coupling:numerical_source_coupling initial order slots observe related) (progress:progress_certificate initial),
  numerical_local_safety initial.
Proof.
  intros initial order slots observe related coupling progress actual Hr Hunfinished.
  destruct (numerical_reachable_simulation _ _ _ _ _ coupling _ Hr) as [reference [Hreference Hrelated]].
  apply (numerical_coupling_enabled _ _ _ _ _ coupling reference actual Hrelated).
  apply (progress_enabled initial progress reference Hreference).
  intros Hfinish;apply Hunfinished;apply (proj1 (numerical_coupling_finished _ _ _ _ _ coupling _ _ Hrelated));exact Hfinish.
Qed.
Theorem numerical_coupling_maximal_observation : forall initial order slots observe related
  (coupling:numerical_source_coupling initial order slots observe related) (progress:progress_certificate initial) actual events,
  numerical_maximal initial actual events -> exists schedule canonical canonical_events,
    maximal_finite_execution initial schedule canonical canonical_events /\ collective_finished actual /\
    floating_memory_observation order slots (observe canonical) (observe actual).
Proof.
  intros initial order slots observe related coupling progress actual events Hmax.
  pose proof (numerical_maximal_finishes _ _ _ (numerical_coupling_local_safety _ _ _ _ _ coupling progress) Hmax) as Hfinished.
  destruct (numerical_execution_simulation _ _ _ _ _ coupling initial initial actual events
    (numerical_coupling_initial _ _ _ _ _ coupling) (proj1 Hmax)) as [schedule [canonical [canonical_events [Er Hr]]]].
  assert (Hcanonical : collective_finished canonical).
  { apply (proj2 (numerical_coupling_finished _ _ _ _ _ coupling _ _ Hr));exact Hfinished. }
  exists schedule,canonical,canonical_events;split;[apply finished_execution_maximal;assumption|].
  split;[exact Hfinished|apply (numerical_coupling_output _ _ _ _ _ coupling _ _ Hr Hcanonical)].
Qed.

From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.machine Require Import NormalizedInvocation AttributedInvocation CollectiveRank PhaseAdmission OperationalConfluence.
From Kcert.Spec.problem Require Import BaselineSource.
Record floating_baseline_problem := {
  floating_problem_contract:normalized_invocation_input->Prop;
  floating_problem_order:byte_order;
  floating_problem_slots:normalized_invocation_input->list floating_output_slot;
  floating_problem_spec:normalized_invocation_input->byte_memory->Prop;
  floating_problem_defined:forall input memory,floating_problem_spec input memory ->
    floating_observation_defined floating_problem_order (floating_problem_slots input) memory;
  floating_problem_stable:forall input left right,
    floating_memory_observation floating_problem_order (floating_problem_slots input) left right ->
    floating_problem_spec input left -> floating_problem_spec input right;
}.
Definition floating_reference_problem (problem:floating_baseline_problem) : baseline_problem.
Proof.
  refine {|problem_input_contract:=floating_problem_contract problem;problem_output_spec:=floating_problem_spec problem|}.
  intros input left right He Hspec;apply (floating_problem_stable problem input left right);[|exact Hspec].
  apply exact_memory_implies_floating_observation;[exact He|apply (floating_problem_defined problem input left);exact Hspec].
Defined.
Definition numerical_caller_observe input state :=
  caller_result input (collective_memory (retire_invocation state (input_instances input))).
Record admitted_floating_source_family target source selector dynamic digest receipt problem := {
  floating_reference_family:admitted_source_family target source selector dynamic digest receipt (floating_problem_contract problem);
  floating_family_coupling:forall input prepared,floating_problem_contract problem input ->
    prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
    exists related,numerical_source_coupling (prepared_initial prepared) (floating_problem_order problem)
      (floating_problem_slots problem input) (numerical_caller_observe input) related;
  floating_family_trace_order:forall input prepared final events,floating_problem_contract problem input ->
    prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
    numerical_execution (prepared_initial prepared) final events -> phase_ordered_trace events;
}.
Theorem floating_family_all_results_match : forall target source selector dynamic digest receipt problem
  (family:admitted_floating_source_family target source selector dynamic digest receipt problem),
  canonical_source_refinement target source selector dynamic digest receipt (floating_reference_problem problem) ->
  forall input prepared final events,floating_problem_contract problem input ->
  prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  numerical_maximal (prepared_initial prepared) final events ->
  collective_finished final /\ floating_problem_spec problem input (numerical_caller_observe input final).
Proof.
  intros target source selector dynamic digest receipt problem family Href input prepared final events Hinput Hprepare Hmax.
  destruct (floating_family_coupling _ _ _ _ _ _ _ family input prepared Hinput Hprepare) as [related coupling].
  pose (reference_family:=floating_reference_family _ _ _ _ _ _ _ family).
  pose (certificate:=family_source_proofs _ _ _ _ _ _ _ reference_family input prepared Hinput Hprepare).
  destruct (numerical_coupling_maximal_observation _ _ _ _ _ coupling
    (operational_progress_certificate _ (phase_operational _ certificate)) final events Hmax)
    as [schedule [canonical [canonical_events [Hcanonical [Hfinished Hobserve]]]]].
  split;[exact Hfinished|].
  apply (floating_problem_stable problem input (numerical_caller_observe input canonical) (numerical_caller_observe input final) Hobserve).
  exact (admitted_family_all_results_match target source selector dynamic digest receipt (floating_reference_problem problem)
    reference_family Href input prepared schedule canonical canonical_events Hinput Hprepare Hcanonical).
Qed.
Theorem floating_family_complete : forall target source selector dynamic digest receipt problem
  (family:admitted_floating_source_family target source selector dynamic digest receipt problem) input,
  floating_problem_contract problem input -> exists prepared final events,
    prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared /\
    numerical_maximal (prepared_initial prepared) final events /\ collective_finished final.
Proof.
  intros target source selector dynamic digest receipt problem family input Hinput.
  destruct (admitted_family_complete _ _ _ _ _ _ _ (floating_reference_family _ _ _ _ _ _ _ family) input Hinput)
    as [prepared [schedule [final [events [Hprepare [Horigin [Hchecked [Hrun [Hfinish Hother]]]]]]]]].
  exists prepared,final,events;split;[exact Hprepare|]. split;[split;[apply reference_execution_numerical with schedule;exact Hrun|apply finished_no_numerical_action;exact Hfinish]|exact Hfinish].
Qed.
Theorem floating_family_no_infinite : forall target source selector dynamic digest receipt problem
  (family:admitted_floating_source_family target source selector dynamic digest receipt problem) input prepared states actions events,
  floating_problem_contract problem input -> prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  ~numerical_infinite (prepared_initial prepared) states actions events.
Proof.
  intros target source selector dynamic digest receipt problem family input prepared states actions events Hinput Hprepare.
  apply numerical_positive_no_infinite_execution.
  exact (proj1 (proj2 (prepared_invocation_initial_valid _ _ _ _ _ _ _ _ (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ Hprepare)))).
Qed.

Theorem floating_family_trace_admitted : forall target source selector dynamic digest receipt problem
  (family:admitted_floating_source_family target source selector dynamic digest receipt problem) input prepared final events,
  floating_problem_contract problem input -> prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  numerical_execution (prepared_initial prepared) final events ->
  check_finite_trace (launch_index_width (baseline_launch (selected_contract target)))
    (settings_memory (baseline_settings target (input_shape input))) (prepared_entries input) events=true.
Proof.
  intros target source selector dynamic digest receipt problem family input prepared final events Hv Ep Hrun.
  pose proof (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ Ep) as Horigin.
  pose proof (prepared_invocation_initial_valid _ _ _ _ _ _ _ _ Horigin) as [_ [_ [Es Em]]].
  pose proof (numerical_execution_reference_memory _ _ _ Hrun) as Htrace;rewrite Es,Em in Htrace.
  eapply finite_phase_trace_admission;[exact (prepared_initial_finite_memory _ _ _ _ _ _ _ _ Horigin)|exact Htrace|].
  exact (floating_family_trace_order _ _ _ _ _ _ _ family input prepared final events Hv Ep Hrun).
Qed.
