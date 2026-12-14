(** * Universal source families for the selected normalized GPU fragment
    Initialization is checked. Execution completeness is derived from source
    safety, ownership, uniformity, finite control, layout, and phase proofs. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Visibility.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering TraceAdmission
  FiniteMemory StaticScratch StaticAttributions AttributedInvocation LaunchCoverage Progress CollectiveRank MemoryEquivalence
  BlockCommutation OperationalConfluence OwnershipFrontier PhaseSchedule.
From Kcert.Spec.machine Require Import PhaseAdmission NormalizedInvocation.
Import ListNotations.
Open Scope string_scope.
Definition prepared_entries input := invocation_entries (input_caller input) (input_instances input).
Definition prepared_execution fuel target input prepared : execution_outcome (list barrier_action*(barrier_state*list machine_event)) :=
  bind_execution (run_phase_schedule fuel (prepared_initial prepared)) (fun '(schedule,(final,events))=>
    if collective_finishedb final &&
      check_finite_trace (launch_index_width (baseline_launch (selected_contract target)))
        (settings_memory (baseline_settings target (input_shape input))) (prepared_entries input) events
    then Returned (schedule,(retire_invocation final (input_instances input),events))
    else Unsupported "source phase completion or byte trace").
Definition execute_normalized_invocation fuel target source selector input dynamic digest receipt :=
  bind_execution (prepare_normalized_invocation target source selector input dynamic digest receipt)
    (fun prepared=>prepared_execution fuel target input prepared).
Lemma prepared_initial_finite_memory : forall target source selector input dynamic digest receipt prepared,
  prepared_invocation_origin target source selector input dynamic digest receipt prepared ->
  check_finite_memory (settings_memory (baseline_settings target (input_shape input))) (prepared_entries input)=true.
Proof.
  intros target source selector input dynamic digest receipt prepared Horigin.
  destruct Horigin as [_ [_ [_ [_ [_ [Hi Hbindings]]]]]].
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Hi) as [_ [_ [Hs _]]]. exact Hs.
Qed.
Lemma prepared_trace_admitted : forall target source selector input dynamic digest receipt prepared schedule final events,
  prepared_invocation_origin target source selector input dynamic digest receipt prepared ->
  run_trace schedule (prepared_initial prepared)=Returned (final,events) -> phase_ordered_trace events ->
  check_finite_trace (launch_index_width (baseline_launch (selected_contract target)))
    (settings_memory (baseline_settings target (input_shape input))) (prepared_entries input) events=true.
Proof.
  intros target source selector input dynamic digest receipt prepared schedule final events Horigin Erun Horder.
  pose proof (prepared_invocation_initial_valid _ _ _ _ _ _ _ _ Horigin) as [_ [_ [Es Em]]].
  pose proof (run_trace_reference_memory _ _ _ _ Erun) as Htrace;rewrite Es,Em in Htrace.
  eapply finite_phase_trace_admission;[exact (prepared_initial_finite_memory _ _ _ _ _ _ _ _ Horigin)|exact Htrace|exact Horder].
Qed.
Lemma finished_run_executes : forall schedule initial final events,
  run_trace schedule initial=Returned (final,events) -> collective_finished final -> execute_trace schedule initial=Returned (final,events).
Proof.
  intros;unfold execute_trace;rewrite H;cbn.
  change ((if collective_finishedb final then Returned (final,events) else Exhausted)=Returned (final,events)).
  rewrite (proj2 (collective_finishedb_spec final) H0);reflexivity.
Qed.
Theorem prepared_phase_execution_exists : forall target source selector input dynamic digest receipt prepared
  (certificate:phase_source_certificate (prepared_initial prepared)) fuel,
  prepared_invocation_origin target source selector input dynamic digest receipt prepared ->
  (collective_variant (prepared_initial prepared)<=fuel)%nat ->
  exists schedule final events,
    run_phase_schedule fuel (prepared_initial prepared)=Returned (schedule,(final,events)) /\ collective_finished final /\
    prepared_execution fuel target input prepared=Returned (schedule,(retire_invocation final (input_instances input),events)) /\
    execute_attributed_invocation (baseline_settings target (input_shape input)) (baseline_barriers (selected_contract target))
      (decoded_body (decoded_function_region (prepared_kernel prepared))) (input_contexts input)
      (decoded_function_parameters (prepared_kernel prepared)) (input_values input) (input_caller input)
      (decoded_function_attributions (prepared_kernel prepared)) (input_instances input) schedule=
      Returned (retire_invocation final (input_instances input),events).
Proof.
  intros target source selector input dynamic digest receipt prepared certificate fuel Horigin Hbound.
  destruct (run_phase_schedule_complete _ (phase_operational _ certificate) fuel (prepared_initial prepared) (ReachInitial _) Hbound)
    as [schedule [final [events [Ephase Hfinish]]]].
  pose proof (run_phase_schedule_erasure _ _ _ _ _ Ephase) as Erun.
  pose proof (phase_source_order _ certificate _ _ _ Erun) as Horder.
  pose proof (prepared_trace_admitted _ _ _ _ _ _ _ _ _ _ _ Horigin Erun Horder) as Hcheck.
  exists schedule,final,events;split;[exact Ephase|]. split;[exact Hfinish|]. split.
  - unfold prepared_execution;rewrite Ephase;cbn -[collective_finishedb check_finite_trace prepared_entries baseline_settings];rewrite (proj2 (collective_finishedb_spec final) Hfinish),Hcheck;reflexivity.
  - destruct Horigin as [_ [_ [_ [_ [_ [Hi Hbindings]]]]]];unfold execute_attributed_invocation;rewrite Hi;cbn -[execute_trace check_finite_trace baseline_settings prepared_entries].
    rewrite (finished_run_executes _ _ _ _ Erun Hfinish);cbn -[check_finite_trace baseline_settings prepared_entries].
    change ((if check_finite_trace (launch_index_width (baseline_launch (selected_contract target)))
      (settings_memory (baseline_settings target (input_shape input))) (prepared_entries input) events
      then Returned (retire_invocation final (input_instances input),events) else Unsupported "invocation byte trace")=
      Returned (retire_invocation final (input_instances input),events)).
    rewrite Hcheck;reflexivity.
Qed.
Record admitted_source_family target source selector dynamic digest receipt (contract:normalized_invocation_input->Prop) := {
  family_nonempty:exists input,contract input;
  family_initialization:forall input,contract input -> exists prepared,
    prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared;
  family_source_proofs:forall input prepared,contract input ->
    prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
    phase_source_certificate (prepared_initial prepared);
}.
Definition ownership_phase_certificate initial policy
  (Hp:collective_positive initial) (Hv:collective_valid initial)
  (Hsafe:forall state,reachable_collective initial state -> collective_local_safety state)
  (Huniform:forall state,reachable_collective initial state -> collective_uniform state)
  (Howned:forall state,reachable_collective initial state -> frontier_owned state (policy state))
  (Hlayouts:forall state,reachable_collective initial state -> state_layouts_valid state)
  (Horder:forall schedule final events,run_trace schedule initial=Returned (final,events) -> phase_ordered_trace events) : phase_source_certificate initial :=
  {|phase_operational:=ownership_source_certificate initial policy Hp Hv Hsafe Huniform Howned;
    phase_source_layouts:=Hlayouts;phase_source_order:=Horder|}.
Definition prepared_ownership_certificate target source selector input dynamic digest receipt prepared
  (Horigin:prepared_invocation_origin target source selector input dynamic digest receipt prepared) policy
  (Hsafe:forall state,reachable_collective (prepared_initial prepared) state -> collective_local_safety state)
  (Huniform:forall state,reachable_collective (prepared_initial prepared) state -> collective_uniform state)
  (Howned:forall state,reachable_collective (prepared_initial prepared) state -> frontier_owned state (policy state))
  (Hlayouts:forall state,reachable_collective (prepared_initial prepared) state -> state_layouts_valid state)
  (Horder:forall schedule final events,run_trace schedule (prepared_initial prepared)=Returned (final,events) -> phase_ordered_trace events) : phase_source_certificate (prepared_initial prepared) :=
  let facts:=prepared_invocation_initial_valid target source selector input dynamic digest receipt prepared Horigin in
  ownership_phase_certificate (prepared_initial prepared) policy (proj1 (proj2 facts)) (proj1 (proj1 facts))
    Hsafe Huniform Howned Hlayouts Horder.
Theorem admitted_family_complete : forall target source selector dynamic digest receipt contract
  (family:admitted_source_family target source selector dynamic digest receipt contract) input,
  contract input -> exists prepared schedule final events,
    prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared /\
    prepared_invocation_origin target source selector input dynamic digest receipt prepared /\
    execute_normalized_invocation (collective_variant (prepared_initial prepared)) target source selector input dynamic digest receipt=
      Returned (schedule,(retire_invocation final (input_instances input),events)) /\
    run_trace schedule (prepared_initial prepared)=Returned (final,events) /\ collective_finished final /\
    forall other_schedule other other_events,maximal_finite_execution (prepared_initial prepared) other_schedule other other_events ->
      block_state_equiv final other.
Proof.
  intros target source selector dynamic digest receipt contract family input Hinput.
  destruct (family_initialization _ _ _ _ _ _ _ family input Hinput) as [prepared Eprepare].
  pose proof (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ Eprepare) as Horigin.
  pose (certificate:=family_source_proofs _ _ _ _ _ _ _ family input prepared Hinput Eprepare).
  destruct (prepared_phase_execution_exists _ _ _ _ _ _ _ _ certificate (collective_variant (prepared_initial prepared)) Horigin (Nat.le_refl _))
    as [schedule [final [events [Ephase [Hfinish [Echecked Eexisting]]]]]].
  pose proof (run_phase_schedule_erasure _ _ _ _ _ Ephase) as Erun.
  exists prepared,schedule,final,events;split;[exact Eprepare|]. split;[exact Horigin|]. split.
  - unfold execute_normalized_invocation;rewrite Eprepare;cbn -[prepared_execution];exact Echecked.
  - split;[exact Erun|]. split;[exact Hfinish|]. intros other_schedule other other_events Hother.
    exact (admitted_maximal_runs_equivalent _ (phase_operational _ certificate) schedule other_schedule final other events other_events
      (finished_execution_maximal _ _ _ _ Erun Hfinish) Hother).
Qed.
Theorem admitted_family_every_maximal_finishes : forall target source selector dynamic digest receipt contract
  (family:admitted_source_family target source selector dynamic digest receipt contract) input prepared,
  contract input -> prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  forall schedule final events,maximal_finite_execution (prepared_initial prepared) schedule final events -> collective_finished final.
Proof.
  intros target source selector dynamic digest receipt contract family input prepared Hinput Hprepare.
  exact (admitted_maximal_run_finished _ (phase_operational _ (family_source_proofs _ _ _ _ _ _ _ family input prepared Hinput Hprepare))).
Qed.
Theorem admitted_family_actual_trace_admission : forall target source selector dynamic digest receipt contract
  (family:admitted_source_family target source selector dynamic digest receipt contract) input prepared schedule final events,
  contract input -> prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  run_trace schedule (prepared_initial prepared)=Returned (final,events) ->
  check_finite_trace (launch_index_width (baseline_launch (selected_contract target)))
    (settings_memory (baseline_settings target (input_shape input))) (prepared_entries input) events=true.
Proof.
  intros;apply (prepared_trace_admitted target source selector input dynamic digest receipt prepared schedule final events
    (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ H0) H1).
  exact (phase_source_order _ (family_source_proofs _ _ _ _ _ _ _ family input prepared H H0) _ _ _ H1).
Qed.
Theorem admitted_family_read_visibility : forall target source selector dynamic digest receipt contract
  (family:admitted_source_family target source selector dynamic digest receipt contract) input prepared schedule final events,
  contract input -> prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  run_trace schedule (prepared_initial prepared)=Returned (final,events) ->
  exists sources,admitted_visibility (baseline_visibility (selected_contract target)) (listed_memory (prepared_entries input)) events sources.
Proof.
  intros;pose proof (admitted_family_actual_trace_admission _ _ _ _ _ _ _ family _ _ _ _ _ H H0 H1) as Hcheck.
  unfold check_finite_trace in Hcheck;apply Bool.andb_true_iff in Hcheck as [_ Htrace];eapply checked_trace_target_witness;exact Htrace.
Qed.
Theorem admitted_family_no_infinite_execution : forall target source selector dynamic digest receipt contract
  (family:admitted_source_family target source selector dynamic digest receipt contract) input prepared,
  contract input -> prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  forall states actions events,~infinite_execution (prepared_initial prepared) states actions events.
Proof.
  intros target source selector dynamic digest receipt contract family input prepared Hinput Hprepare states actions events.
  apply collective_positive_no_infinite_execution.
  exact (source_positive _ (phase_operational _ (family_source_proofs _ _ _ _ _ _ _ family input prepared Hinput Hprepare))).
Qed.
Theorem admitted_family_fair_progress : forall target source selector dynamic digest receipt contract
  (family:admitted_source_family target source selector dynamic digest receipt contract) input prepared,
  contract input -> prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  forall states choices events,stuttering_execution (prepared_initial prepared) states choices events -> transition_fair states choices ->
  forall start,exists finish,(start<=finish)%nat /\ collective_finished (states finish).
Proof.
  intros target source selector dynamic digest receipt contract family input prepared Hinput Hprepare.
  apply (fair_stuttering_execution_finishes _ (operational_progress_certificate _
    (phase_operational _ (family_source_proofs _ _ _ _ _ _ _ family input prepared Hinput Hprepare)))).
Qed.
Lemma retire_allocation_equiv : forall first second,
  allocation_equiv first second -> allocation_equiv (retire_allocation first) (retire_allocation second).
Proof.
  intros [ad ab az al ar aw ac] [bd bb bz bl br bw bc] [Hheader Hcells];unfold allocation_header in Hheader;cbn in Hheader;
  inversion Hheader;subst;split;[reflexivity|exact Hcells].
Qed.
Lemma retire_scratch_equiv : forall first second reservations,
  byte_memory_equiv first second -> byte_memory_equiv (retire_scratch first reservations) (retire_scratch second reservations).
Proof.
  intros first second reservations H id;specialize (H id);unfold retire_scratch;
  destruct (existsb _ _);[|exact H];destruct (first id),(second id);cbn in *;try contradiction;[apply retire_allocation_equiv;exact H|exact I].
Qed.
Theorem retire_invocation_equiv : forall first second instances,
  block_state_equiv first second -> block_state_equiv (retire_invocation first instances) (retire_invocation second instances).
Proof.
  intros first second instances [Hs [Hc [Ht [Hm Hp]]]];unfold block_state_equiv,retire_invocation;cbn.
  split;[exact Hs|]. split;[exact Hc|]. split;[exact Ht|]. split;[apply retire_scratch_equiv;exact Hm|exact Hp].
Qed.
Definition caller_result input (memory:byte_memory) : byte_memory := fun id=>
  if existsb (fun entry=>Nat.eqb id (entry_identity entry)) (input_caller input) then memory id else None.
Lemma caller_result_equiv : forall input first second,
  byte_memory_equiv first second -> byte_memory_equiv (caller_result input first) (caller_result input second).
Proof. intros input first second H id;unfold caller_result;destruct (existsb _ _);[apply H|exact I]. Qed.
Record baseline_problem := {
  problem_input_contract:normalized_invocation_input->Prop;
  problem_output_spec:normalized_invocation_input->byte_memory->Prop;
  problem_output_stable:forall input first second,byte_memory_equiv first second -> problem_output_spec input first -> problem_output_spec input second;
}.
Definition canonical_source_refinement target source selector dynamic digest receipt problem : Prop :=
  forall input prepared schedule final events,
  problem_input_contract problem input -> prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  run_phase_schedule (collective_variant (prepared_initial prepared)) (prepared_initial prepared)=Returned (schedule,(final,events)) ->
  problem_output_spec problem input (caller_result input (collective_memory (retire_invocation final (input_instances input)))).
Theorem admitted_family_all_results_match : forall target source selector dynamic digest receipt problem
  (family:admitted_source_family target source selector dynamic digest receipt (problem_input_contract problem)),
  canonical_source_refinement target source selector dynamic digest receipt problem ->
  forall input prepared schedule final events,problem_input_contract problem input ->
  prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  maximal_finite_execution (prepared_initial prepared) schedule final events ->
  problem_output_spec problem input (caller_result input (collective_memory (retire_invocation final (input_instances input)))).
Proof.
  intros target source selector dynamic digest receipt problem family Href input prepared schedule final events Hinput Hprepare Hrun.
  pose (certificate:=family_source_proofs _ _ _ _ _ _ _ family input prepared Hinput Hprepare).
  destruct (bounded_phase_reference _ (phase_operational _ certificate)) as [canonical [reference [trace [Ephase [Erun [Hfinished [Hbound Hother]]]]]]].
  pose proof (Href _ _ _ _ _ Hinput Hprepare Ephase) as Hresult.
  pose proof (retire_invocation_equiv _ _ (input_instances input) (Hother _ _ _ Hrun)) as Heq.
  destruct Heq as [_ [_ [_ [Hmemory _]]]]. eapply problem_output_stable;[apply caller_result_equiv;exact Hmemory|exact Hresult].
Qed.
