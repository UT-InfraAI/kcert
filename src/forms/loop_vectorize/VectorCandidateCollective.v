(** * Original source access origins certify collective event ordering.
    Group and tail ownership establish independence across participants.
    Existing collective admission supplies local safety and progress. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace
  Ordering OperationalFork OperationalCommutation PhaseAdmission AddressBinding Progress.
From Kcert.Analyses Require Import base.AnalysisInterface execution.IterationIndependence collective.IterationCollective.
From Kcert.Forms.loop_vectorize Require Import VectorCandidateOrigins.
Import ListNotations.
Open Scope Z_scope.

Definition vector_collective_access_origins width parameters values induction body owner stride groups state :=
  forall position thread event,nth_error (collective_threads state) position=Some thread ->
    collective_access (collective_settings state) thread (collective_memory state)=Returned (Some event) ->
    vector_candidate_access_origin width (collective_settings state) parameters values induction body owner stride groups
      thread (collective_memory state) event.

Theorem vector_candidate_collective_frontier : forall width parameters schema values entries lower upper step induction body owner stride groups state,
  (0<width)%nat ->
  input_contract_valid (launch_index_width (settings_limits (collective_settings state))) (settings_memory (collective_settings state))
    (map snd parameters) schema values entries ->
  iteration_independence_check {|iteration_parameters:=parameters;iteration_schema:=schema;
    iteration_instruction:=ForInstruction lower upper step induction [] [] [] [] body|} tt tt=WitnessProved ->
  0<stride -> 0<=groups ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings state))
    (settings_shape (collective_settings state)) context=Returned tt -> 0<=owner context<stride) ->
  (forall first second,check_bound_launch_context (settings_limits (collective_settings state))
    (settings_shape (collective_settings state)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings state)) (settings_shape (collective_settings state)) second=Returned tt ->
    owner first=owner second -> physical_access_context first=physical_access_context second) ->
  memory_headers_equal (listed_memory entries) (collective_memory state) -> collective_valid state ->
  vector_collective_access_origins width parameters values induction body owner stride groups state -> frontier_nonconflicting state.
Proof.
  intros width parameters schema values entries lower upper step induction body owner stride groups state
    Hwidth Hinput Hindependent Hstride Hgroups Hrange Hinjective Hheaders Hvalid Horigins first second left right first_events second_events
    Hdifferent Efirst Esecond a b Ha Hb.
  destruct (traced_advance_memory_origin _ _ _ _ _ Efirst Ha) as [ta [Eta Eaa]].
  destruct (traced_advance_memory_origin _ _ _ _ _ Esecond Hb) as [tb [Etb Eab]].
  eapply vector_candidate_events_nonconflicting;
    [exact Hwidth|exact Hinput|exact Hindependent|exact Hstride|exact Hgroups|exact Hrange|exact Hinjective|
      eapply Horigins;[exact Eta|exact Eaa]|eapply Horigins;[exact Etb|exact Eab]|exact Hheaders|exact Hheaders|].
  pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eaa)) as Eoa.
  pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eab)) as Eob.
  rewrite Eoa,Eob;cbn [execution_access_context].
  eapply collective_distinct_nth_owners;[exact (proj2 (proj2 (proj2 (proj1 Hvalid))))|exact Eta|exact Etb|exact Hdifferent].
Qed.

Theorem vector_candidate_collective_phase_order : forall width parameters schema values entries lower upper step induction body
    owner stride groups initial schedule final events,
  (0<width)%nat ->
  input_contract_valid (launch_index_width (settings_limits (collective_settings initial))) (settings_memory (collective_settings initial))
    (map snd parameters) schema values entries ->
  iteration_independence_check {|iteration_parameters:=parameters;iteration_schema:=schema;
    iteration_instruction:=ForInstruction lower upper step induction [] [] [] [] body|} tt tt=WitnessProved ->
  0<stride -> 0<=groups ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings initial))
    (settings_shape (collective_settings initial)) context=Returned tt -> 0<=owner context<stride) ->
  (forall first second,check_bound_launch_context (settings_limits (collective_settings initial))
    (settings_shape (collective_settings initial)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings initial)) (settings_shape (collective_settings initial)) second=Returned tt ->
    owner first=owner second -> physical_access_context first=physical_access_context second) ->
  (forall state,reachable_collective initial state ->
    memory_headers_equal (listed_memory entries) (collective_memory state) /\
    vector_collective_access_origins width parameters values induction body owner stride groups state) ->
  run_trace schedule initial=Returned (final,events) -> phase_ordered_trace events.
Proof.
  intros width parameters schema values entries lower upper step induction body owner stride groups initial schedule final events
    Hwidth Hinput Hindependent Hstride Hgroups Hrange Hinjective Hinvariant E i j a b Hlt Ea Eb Hconflict.
  destruct (run_trace_memory_origin _ _ _ _ _ _ (ReachInitial initial) E (nth_error_In _ _ Ea))
    as [sa [ia [ta [Hra [Eta Eaa]]]]].
  destruct (run_trace_memory_origin _ _ _ _ _ _ (ReachInitial initial) E (nth_error_In _ _ Eb))
    as [sb [ib [tb [Hrb [Etb Eab]]]]].
  destruct (Hinvariant sa Hra) as [Hma Hoa];destruct (Hinvariant sb Hrb) as [Hmb Hob].
  pose proof (Hoa _ _ _ Eta Eaa) as Hta;pose proof (Hob _ _ _ Etb Eab) as Htb.
  rewrite (reachable_collective_settings _ _ Hra) in Hta.
  rewrite (reachable_collective_settings _ _ Hrb) in Htb.
  destruct (owner_eqb (event_owner a) (event_owner b)) eqn:Eowners.
  - apply owner_eqb_spec in Eowners;eapply ProgramOrder;eassumption.
  - exfalso;apply (vector_candidate_events_nonconflicting width (collective_settings initial) parameters schema values entries
      lower upper step induction body owner stride groups ta tb (collective_memory sa) (collective_memory sb) a b
      Hwidth Hinput Hindependent Hstride Hgroups Hrange Hinjective Hta Htb Hma Hmb);[|exact Hconflict].
    intros Eeq;apply owner_eqb_spec in Eeq;rewrite Eeq in Eowners;discriminate.
Qed.
