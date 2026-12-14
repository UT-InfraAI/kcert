(** * Source access origins for logical lanes in existing thread controls.
    The logical indices are distinct even when physical contexts are equal.
    Successful machine transitions preserve source suffixes and arguments. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext ThreadStep Interleaving Barrier
  FixedViews SingleThread AccessEvents Trace AddressBinding Progress OperationalCommutation BlockCommutation.
From Kcert.Analyses Require Import base.AnalysisInterface memory.RankOneAccess execution.IterationFootprints execution.IterationControl execution.IterationIndependence collective.IterationCollective admission.MappedCollectiveAdmission collective.CollectiveThreadExecution collective.CollectivePoolExecution vector.VectorLaneSchedule.
Import ListNotations.
Open Scope Z_scope.

Inductive vector_source_control_origin parameters values induction body index : thread_control -> Prop :=
| VectorSourceRunning : forall suffix environment,
    iteration_suffix suffix body -> iteration_environment parameters values induction index environment ->
    vector_source_control_origin parameters values induction body index
      (ThreadRunning YieldExit [] suffix environment FinishThread)
| VectorSourceFinished : vector_source_control_origin parameters values induction body index ThreadFinished.

Lemma vector_footprint_region_fixed : forall parameters induction body footprints,
  region_iteration_footprints parameters induction body=Some footprints -> fixed_views_region body=true.
Proof.
  intros parameters induction body;induction body as [kind ids|instruction following IH];intros footprints E.
  - reflexivity.
  - cbn [region_iteration_footprints] in E.
    destruct (instruction_iteration_footprints parameters induction instruction) as [head|] eqn:Ehead;[|discriminate].
    destruct (region_iteration_footprints parameters induction following) as [tail|] eqn:Etail;[|discriminate].
    cbn [fixed_views_region];rewrite (IH tail eq_refl).
    destruct instruction;cbn [instruction_iteration_footprints] in Ehead;try discriminate;reflexivity.
Qed.

Lemma vector_source_origin_views : forall parameters values induction body index control footprints,
  region_iteration_footprints parameters induction body=Some footprints ->
  vector_source_control_origin parameters values induction body index control -> control_views (fun _=>True) control.
Proof.
  intros parameters values induction body index control footprints E Horigin;
    destruct Horigin as [suffix environment Hsuffix Henv|];[|exact I].
  split;[|split;[unfold environment_views;intros id binding Ebind;destruct binding;exact I|exact I]].
  pose proof (vector_footprint_region_fixed _ _ _ _ E) as Hfixed.
  clear E Henv footprints.
  revert Hfixed;induction Hsuffix as [whole|head rest suffix Hsuffix IH];intros Hfixed;[exact Hfixed|].
  cbn [fixed_views_region] in Hfixed;apply Bool.andb_true_iff in Hfixed as [_ Hfixed];apply IH;exact Hfixed.
Qed.

Theorem vector_source_origin_step : forall parameters values induction body index footprints iw cfg context control memory after final,
  check_execution_context iw context=Returned tt ->
  region_iteration_footprints parameters induction body=Some footprints ->
  vector_source_control_origin parameters values induction body index control ->
  step_thread iw cfg context control memory=Returned (after,final) ->
  vector_source_control_origin parameters values induction body index after.
Proof.
  intros parameters values induction body index footprints iw cfg context control memory after final Hcontext Ebody Horigin E.
  destruct Horigin as [suffix environment Hsuffix Henv|].
  - destruct suffix as [kind ids|instruction following].
    + destruct (iteration_suffix_end _ _ _ _ _ _ Ebody Hsuffix) as [-> ->].
      unfold step_thread in E;rewrite Hcontext in E;cbn [exit_eqb lookup_bindings runtime_arguments_check resume_continuation bind_execution] in E.
      inversion E;subst;constructor.
    + pose proof (iteration_suffix_member _ _ _ Hsuffix) as Hmember.
      destruct (region_iteration_footprints_member _ _ _ _ _ Ebody Hmember) as [localfoot [Efoot Hfoot]].
      assert (Hprimitive:primitive_instruction instruction=true).
      { destruct instruction;cbn [instruction_iteration_footprints] in Efoot;try discriminate;reflexivity. }
      rewrite (step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Hprimitive Hcontext) in E.
      destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction environment memory)
        as [[local middle]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate;inversion E;subst after final.
      constructor;[eapply iteration_suffix_next;exact Hsuffix|].
      eapply iteration_environment_preserved;[eapply iteration_instruction_preserves_existing;[exact Efoot|exact Estep]|exact Henv].
  - unfold step_thread in E;rewrite Hcontext in E;discriminate.
Qed.

Definition vector_source_pool_origins parameters values induction body indices state :=
  forall position thread,nth_error (collective_threads state) position=Some thread ->
  exists index context control,nth_error indices position=Some index /\ thread=single_thread context control /\
    check_bound_launch_context (settings_limits (collective_settings state))
      (settings_shape (collective_settings state)) context=Returned tt /\
    vector_source_control_origin parameters values induction body index control.

Theorem vector_source_pool_step : forall parameters values induction body indices footprints state action next events,
  region_iteration_footprints parameters induction body=Some footprints ->
  vector_source_pool_origins parameters values induction body indices state ->
  traced_action action state=Returned (next,events) ->
  vector_source_pool_origins parameters values induction body indices next.
Proof.
  intros parameters values induction body indices footprints state [position|position] next events Ebody Horigins E.
  - destruct (traced_advance_origin _ _ _ _ E) as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
    destruct (Horigins position thread Et) as [index [context [control [Eindex [Ethread [Hcontext Horigin]]]]]].
    subst thread.
    rewrite (fixed_views_collective_step (fun _=>True) _ _ _ _ _ Hcontext
      (vector_source_origin_views _ _ _ _ _ _ _ Ebody Horigin)) in Estep.
    destruct (step_thread _ _ _ _ _) as [[active final]|r| |r|r] eqn:Eactive;
      cbn [bind_execution] in Estep;try discriminate;inversion Estep;subst after memory.
    subst next;intros other found Efound;cbn [with_collective collective_threads] in Efound.
    destruct (Nat.eq_dec other position) as [->|Hdifferent].
    + rewrite (replace_collective_lookup _ _ _ _ Et) in Efound;inversion Efound;subst found.
      exists index,context,active;split;[exact Eindex|];split;[reflexivity|];split;[exact Hcontext|].
      eapply vector_source_origin_step;[eapply bound_context_execution;exact Hcontext|exact Ebody|exact Horigin|exact Eactive].
    + rewrite replace_collective_frame in Efound by exact Hdifferent.
      destruct (Horigins other found Efound) as [i [ctx [ctrl [Ei [Ethread [Hctx Hctrl]]]]]].
      exists i,ctx,ctrl;repeat split;assumption.
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ewait Hrest]]]].
    destruct (Horigins position thread Et) as [index [context [control [Eindex [Ethread Hrest_thread]]]]].
    subst thread;discriminate.
Qed.

Theorem vector_source_pool_reachable : forall parameters values induction body indices footprints initial state,
  region_iteration_footprints parameters induction body=Some footprints ->
  vector_source_pool_origins parameters values induction body indices initial -> reachable_collective initial state ->
  vector_source_pool_origins parameters values induction body indices state.
Proof.
  intros parameters values induction body indices footprints initial state Ebody Hinitial Hreach;induction Hreach.
  - exact Hinitial.
  - eapply vector_source_pool_step;eassumption.
Qed.

Theorem vector_source_pool_access_origin : forall parameters values induction body indices state position thread memory event,
  vector_source_pool_origins parameters values induction body indices state ->
  nth_error (collective_threads state) position=Some thread ->
  collective_access (collective_settings state) thread memory=Returned (Some event) ->
  exists index context instruction following environment,
    nth_error indices position=Some index /\
    thread=single_thread context (ThreadRunning YieldExit [] (RegionDo instruction following) environment FinishThread) /\
    iteration_instruction_in instruction body /\ iteration_environment parameters values induction index environment.
Proof.
  intros parameters values induction body indices state position thread memory event Horigins Et Eaccess.
  destruct (Horigins position thread Et) as [index [context [control [Eindex [Ethread [Hcontext Horigin]]]]]].
  subst thread;destruct Horigin as [suffix environment Hsuffix Henv|];[|cbn [collective_access single_thread thread_access] in Eaccess;discriminate].
  destruct suffix as [kind ids|instruction following];[cbn [collective_access single_thread thread_access] in Eaccess;discriminate|].
  exists index,context,instruction,following,environment;split;[exact Eindex|];split;[reflexivity|];split;[eapply iteration_suffix_member;exact Hsuffix|exact Henv].
Qed.

Theorem vector_source_pool_schedule_independence : forall parameters schema values entries lower upper step induction body
    indices footprints initial,
  region_iteration_footprints parameters induction body=Some footprints -> NoDup indices ->
  iteration_independence_check {|iteration_parameters:=parameters;iteration_schema:=schema;
    iteration_instruction:=ForInstruction lower upper step induction [] [] [] [] body|} tt tt=WitnessProved ->
  input_contract_valid (launch_index_width (settings_limits (collective_settings initial))) (settings_memory (collective_settings initial))
    (map snd parameters) schema values entries ->
  memory_headers_equal (listed_memory entries) (collective_memory initial) ->
  vector_source_pool_origins parameters values induction body indices initial -> vector_lane_schedule_nonconflicting initial.
Proof.
  intros parameters schema values entries lower upper step induction body indices footprints initial
    Ebody Hunique Hindependent Hinput Hheaders Hinitial prefix first second state middle next pe fe se Ep Hdifferent Ef Es a b Ha Hb.
  assert (Hstate:reachable_collective initial state) by (eapply run_trace_reachable;[constructor|exact Ep]).
  assert (Hmiddle:reachable_collective initial middle) by (eapply ReachAction;[exact Hstate|exact Ef]).
  pose proof (vector_source_pool_reachable _ _ _ _ _ _ _ _ Ebody Hinitial Hstate) as Ostate.
  pose proof (vector_source_pool_reachable _ _ _ _ _ _ _ _ Ebody Hinitial Hmiddle) as Omiddle.
  destruct (traced_advance_memory_origin _ _ _ _ _ Ef Ha) as [ta [Eta Eaa]].
  destruct (traced_advance_memory_origin _ _ _ _ _ Es Hb) as [tb [Etb Eab]].
  destruct (vector_source_pool_access_origin _ _ _ _ _ _ _ _ _ _ Ostate Eta Eaa)
    as [i [ca [ia [fa [ea [Ei [Eta_origin [Hia Hea]]]]]]]].
  destruct (vector_source_pool_access_origin _ _ _ _ _ _ _ _ _ _ Omiddle Etb Eab)
    as [j [cb [ib [fb [eb [Ej [Etb_origin [Hib Heb]]]]]]]].
  assert (Hij:i<>j).
  { intros Eij;subst j;apply Hdifferent;eapply nodup_nth_error_unique;eassumption. }
  pose proof (reachable_collective_settings _ _ Hstate) as Sstate.
  pose proof (reachable_collective_settings _ _ Hmiddle) as Smiddle.
  subst ta tb;unfold collective_access in Eaa,Eab;cbn [single_thread collective_thread thread_context thread_state] in Eaa,Eab.
  rewrite Sstate in Eaa;rewrite Smiddle in Eab.
  eapply checked_loop_iteration_accesses_nonconflicting;
    [exact Hindependent|exact Hinput|exact Hij|exact Hia|exact Hib|exact Hea|exact Heb|exact Eaa|exact Eab| |].
  - intros id;rewrite (Hheaders id).
    exact (reference_trace_headers_equal _ _ _ _ _ (run_trace_reference_memory _ _ _ _ Ep) id).
  - intros id;rewrite (Hheaders id).
    eapply eq_trans;[exact (reference_trace_headers_equal _ _ _ _ _ (run_trace_reference_memory _ _ _ _ Ep) id)|].
    exact (reference_trace_headers_equal _ _ _ _ _ (traced_action_reference_memory _ _ _ _ Ef) id).
Qed.
