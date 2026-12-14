(** * Actual two-loop progress establishes candidate collective independence.
    Group and tail accesses retain their original scalar source origins.
    Generic mapped admission supplies initialization, local safety, and progress. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryTotality LaunchContext ThreadStep Interleaving Barrier Trace
  SingleThread Progress OperationalFork OperationalConfluence CollectiveRank PhaseAdmission AddressBinding.
From Kcert.Analyses Require Import base.AnalysisInterface prefix.PurePrefix execution.IterationFootprints execution.IterationIndependence admission.MappedCollectiveAdmission collective.IterationCollective execution.SequentialIterationControl collective.SequentialIterationProgress collective.SequentialIterationCollectiveProgress.
From Kcert.Forms.loop_vectorize Require Import VectorCandidateOrigins VectorCandidateCollective.
From Kcert.Forms.loop_vectorize Require Import Control Access.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_collective_progress_access_origins : forall width parameters values induction body bound fresh local_ids group element prefix initial
    (group_loop tail_loop:launch_context->sequential_iteration_loop) owner stride groups state,
  (forall context,sequential_loop_induction (group_loop context)=group) ->
  (forall context,sequential_loop_induction (tail_loop context)=induction) -> induction<>group ->
  (forall context,sequential_loop_start (group_loop context)=owner context) ->
  (forall context,sequential_loop_limit (group_loop context)=groups) ->
  (forall context,sequential_loop_start (tail_loop context)=Z.of_nat width*groups+owner context) ->
  (forall context,sequential_loop_body (tail_loop context)=body) -> forallb pure_prefix_instruction prefix=true ->
  sequential_collective_progress prefix initial (fun context=>[group_loop context;tail_loop context]) stride
    (fun context=>vector_two_loop_progress width parameters values induction body bound fresh local_ids group element
      (launch_index_width (settings_limits (collective_settings state)))
      (PhysicalContext (settings_limits (collective_settings state)) context)) state ->
  vector_collective_access_origins width parameters values induction body owner stride groups state.
Proof.
  intros width parameters values induction body bound fresh local_ids group element prefix initial group_loop tail_loop owner stride groups state
    Egroup Etail Hdifferent Egroupstart Egrouplimit Etailstart Etailbody Hprefix Hprogress position thread event Ethread Eaccess.
  assert (Hthread:sequential_participant_progress (collective_settings state) prefix initial
    (fun context=>[group_loop context;tail_loop context]) stride
    (fun context=>vector_two_loop_progress width parameters values induction body bound fresh local_ids group element
      (launch_index_width (settings_limits (collective_settings state)))
      (PhysicalContext (settings_limits (collective_settings state)) context)) thread).
  { apply (proj1 (Forall_forall _ _) Hprogress);eapply nth_error_In;exact Ethread. }
  destruct Hthread as [context [control [-> [Hcontext Hcontrol]]]].
  eapply vector_two_loop_access_origin;
    [apply Egroup|apply Etail|exact Hdifferent|apply Egroupstart|apply Egrouplimit|apply Etailstart|apply Etailbody|
      exact Hcontext|exact Hprefix|exact Hcontrol|exact Eaccess].
Qed.

Theorem vector_two_loop_phase_certificate : forall width parameters schema values entries lower upper step induction body bound fresh local_ids
    group element prefix initial_environment (group_loop tail_loop:launch_context->sequential_iteration_loop)
    owner stride groups initial,
  input_contract_valid (launch_index_width (settings_limits (collective_settings initial))) (settings_memory (collective_settings initial))
    (map snd parameters) schema values entries ->
  iteration_independence_check {|iteration_parameters:=parameters;iteration_schema:=schema;
    iteration_instruction:=ForInstruction lower upper step induction [] [] [] [] body|} tt tt=WitnessProved ->
  (forall context,sequential_loop_induction (group_loop context)=group) ->
  (forall context,sequential_loop_induction (tail_loop context)=induction) -> induction<>group ->
  (forall context,sequential_loop_start (group_loop context)=owner context) ->
  (forall context,sequential_loop_limit (group_loop context)=groups) ->
  (forall context,sequential_loop_start (tail_loop context)=Z.of_nat width*groups+owner context) ->
  (forall context,sequential_loop_body (tail_loop context)=body) ->
  (0<width)%nat -> 0<stride -> 0<=groups ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings initial))
    (settings_shape (collective_settings initial)) context=Returned tt -> 0<=owner context<stride) ->
  (forall first second,check_bound_launch_context (settings_limits (collective_settings initial))
    (settings_shape (collective_settings initial)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings initial)) (settings_shape (collective_settings initial)) second=Returned tt ->
    owner first=owner second -> physical_access_context first=physical_access_context second) ->
  mapped_collective_admitted (listed_memory entries) initial -> collective_valid initial -> collective_positive initial ->
  sequential_collective_progress_conditions (collective_settings initial) prefix initial_environment
    (fun context=>[group_loop context;tail_loop context]) stride
    (fun context=>vector_two_loop_progress width parameters values induction body bound fresh local_ids group element
      (launch_index_width (settings_limits (collective_settings initial)))
      (PhysicalContext (settings_limits (collective_settings initial)) context)) ->
  sequential_collective_progress prefix initial_environment (fun context=>[group_loop context;tail_loop context]) stride
    (fun context=>vector_two_loop_progress width parameters values induction body bound fresh local_ids group element
      (launch_index_width (settings_limits (collective_settings initial)))
      (PhysicalContext (settings_limits (collective_settings initial)) context)) initial ->
  phase_source_certificate initial.
Proof.
  intros width parameters schema values entries lower upper step induction body bound fresh local_ids group element prefix initial_environment
    group_loop tail_loop owner stride groups initial Hinput Hindependent Egroup Etail Hdifferent Egroupstart Egrouplimit Etailstart Etailbody
    Hwidth Hstride Hgroups Hrange Hinjective Hadmitted Hvalid Hpositive Hconditions Hinitial.
  assert (Hmapped:forall state,reachable_collective initial state -> mapped_collective_admitted (listed_memory entries) state)
    by (intros state Hreach;eapply mapped_collective_reachable;eassumption).
  assert (Horigins:forall state,reachable_collective initial state ->
    vector_collective_access_origins width parameters values induction body owner stride groups state).
  { intros state Hreach;eapply vector_collective_progress_access_origins;
      [exact Egroup|exact Etail|exact Hdifferent|exact Egroupstart|exact Egrouplimit|exact Etailstart|exact Etailbody|
        exact (sequential_progress_conditions_prefix _ _ _ _ _ _ Hconditions)|].
    rewrite (reachable_collective_settings _ _ Hreach).
    eapply sequential_collective_progress_reachable;[exact Hconditions|exact Hadmitted|exact Hinitial|exact Hreach]. }
  assert (Hheaders:forall state,reachable_collective initial state -> memory_headers_equal (listed_memory entries) (collective_memory state)).
  { intros state Hreach;apply initialized_extension_headers_equal;exact (proj1 (Hmapped state Hreach)). }
  constructor.
  - constructor.
    + exact Hpositive.
    + exact Hvalid.
    + intros state Hreach;apply (mapped_collective_local_safety (listed_memory entries));apply Hmapped;exact Hreach.
    + intros state Hreach;apply (mapped_collective_uniform (listed_memory entries));apply Hmapped;exact Hreach.
    + intros state Hreach;eapply vector_candidate_collective_frontier;[exact Hwidth| | | | | | | | |].
      * rewrite (reachable_collective_settings _ _ Hreach);exact Hinput.
      * exact Hindependent.
      * exact Hstride.
      * exact Hgroups.
      * rewrite (reachable_collective_settings _ _ Hreach);exact Hrange.
      * rewrite (reachable_collective_settings _ _ Hreach);exact Hinjective.
      * apply Hheaders;exact Hreach.
      * eapply reachable_collective_valid;[exact Hvalid|exact Hreach].
      * apply Horigins;exact Hreach.
  - intros state Hreach;apply (mapped_collective_layouts (listed_memory entries));apply Hmapped;exact Hreach.
  - intros schedule final events E;eapply vector_candidate_collective_phase_order;
      [exact Hwidth|exact Hinput|exact Hindependent|exact Hstride|exact Hgroups|exact Hrange|exact Hinjective| |exact E].
    intros state Hreach;split;[apply Hheaders|apply Horigins];exact Hreach.
Qed.
