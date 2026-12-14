(** * Collective certificates from independent actual accesses.
    Residual admission establishes completion and safe local steps. A shared
    access capability establishes independence across reachable states. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering
  Progress CollectiveRank OperationalConfluence PhaseAdmission OperationalCommutation OperationalFork BlockCommutation.
From Kcert.Analyses Require Import collective.IterationCollective contextual.ContextualValueCollectiveAdmission.
Import ListNotations.

Definition collective_accesses_independent launch :=
  forall first_state second_state first_index second_index first_thread second_thread first_event second_event,
    reachable_collective launch first_state -> reachable_collective launch second_state ->
    nth_error (collective_threads first_state) first_index=Some first_thread ->
    nth_error (collective_threads second_state) second_index=Some second_thread ->
    collective_access (collective_settings first_state) first_thread (collective_memory first_state)=Returned (Some first_event) ->
    collective_access (collective_settings second_state) second_thread (collective_memory second_state)=Returned (Some second_event) ->
    event_owner first_event<>event_owner second_event -> ~byte_conflict first_event second_event.
Lemma collective_actual_access_owner : forall settings thread memory event,
  collective_access settings thread memory=Returned (Some event) ->
  event_owner event=physical_access_context (thread_context (collective_thread thread)).
Proof. intros;exact (proj2 (thread_access_valid _ _ _ _ _ _ H)). Qed.

Theorem independent_collective_frontier : forall launch state,
  collective_valid launch -> collective_accesses_independent launch -> reachable_collective launch state -> frontier_nonconflicting state.
Proof.
  intros launch state Hvalid Hindependent Hreachable first second left right first_events second_events Hdistinct Efirst Esecond a b Ha Hb.
  destruct (traced_advance_memory_origin _ _ _ _ _ Efirst Ha) as [ta [Eta Eaa]].
  destruct (traced_advance_memory_origin _ _ _ _ _ Esecond Hb) as [tb [Etb Eab]].
  pose proof (reachable_collective_valid _ _ Hvalid Hreachable) as Hstate.
  pose proof (collective_distinct_nth_owners (collective_threads state) first second ta tb
    (proj2 (proj2 (proj2 (proj1 Hstate)))) Eta Etb Hdistinct) as Howners.
  eapply Hindependent;[exact Hreachable|exact Hreachable|exact Eta|exact Etb|exact Eaa|exact Eab|].
  rewrite (collective_actual_access_owner _ _ _ _ Eaa),(collective_actual_access_owner _ _ _ _ Eab);exact Howners.
Qed.
Definition independent_value_collective_operational scope base launch
  (Hadmitted:contextual_value_collective_admitted scope base launch)
  (Hvalid:collective_valid launch) (Hindependent:collective_accesses_independent launch) : operational_source_certificate launch.
Proof.
  refine {|source_positive:=contextual_value_collective_positive _ _ _ Hadmitted;source_valid:=Hvalid|}.
  - intros state Hr;eapply contextual_value_collective_local_safety;eapply contextual_value_collective_reachable;eassumption.
  - intros state Hr;eapply contextual_value_collective_uniform;eapply contextual_value_collective_reachable;eassumption.
  - intros state Hr;eapply independent_collective_frontier;eassumption.
Defined.
Theorem independent_collective_phase_order : forall launch,
  collective_accesses_independent launch -> forall schedule final events,
    run_trace schedule launch=Returned (final,events) -> phase_ordered_trace events.
Proof.
  intros launch Hindependent schedule final events E i j a b Hlt Ea Eb Hconflict.
  destruct (run_trace_memory_origin _ _ _ _ _ _ (ReachInitial launch) E (nth_error_In _ _ Ea))
    as [sa [ia [ta [Hra [Eta Eaa]]]]].
  destruct (run_trace_memory_origin _ _ _ _ _ _ (ReachInitial launch) E (nth_error_In _ _ Eb))
    as [sb [ib [tb [Hrb [Etb Eab]]]]].
  destruct (owner_eqb (event_owner a) (event_owner b)) eqn:Eowners.
  - apply owner_eqb_spec in Eowners;eapply ProgramOrder;eassumption.
  - exfalso;apply (Hindependent sa sb ia ib ta tb a b Hra Hrb Eta Etb Eaa Eab);[|exact Hconflict].
    intros Eowner;rewrite (proj2 (owner_eqb_spec _ _) Eowner) in Eowners;discriminate.
Qed.
Definition independent_value_collective_phase scope base launch
  (Hadmitted:contextual_value_collective_admitted scope base launch)
  (Hvalid:collective_valid launch) (Hindependent:collective_accesses_independent launch) : phase_source_certificate launch.
Proof.
  refine {|phase_operational:=independent_value_collective_operational scope base launch Hadmitted Hvalid Hindependent|}.
  - intros state Hr;eapply contextual_value_collective_layouts;eapply contextual_value_collective_reachable;eassumption.
  - apply independent_collective_phase_order;exact Hindependent.
Defined.
