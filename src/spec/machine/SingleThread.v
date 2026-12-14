(** * Collective source certificates for a fixed-view single-thread program
    Actual traced collective prefixes project to successful primitive thread prefixes.
    Target limits and memory configuration are parameters. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence ThreadRank FixedViews
  Interleaving Barrier AccessEvents Trace Ordering Progress CollectiveRank MemoryEquivalence OperationalCommutation
  OperationalFork OperationalConfluence PhaseAdmission.
Import ListNotations.
Definition single_thread ctx control : barrier_thread :=
  {|collective_thread:={|thread_context:=ctx;thread_state:=control|};collective_generation:=0;collective_wait:=None|}.
Definition single_thread_state settings capabilities ctx control memory : barrier_state :=
  {|collective_settings:=settings;collective_capabilities:=capabilities;collective_threads:=[single_thread ctx control];
    collective_memory:=memory;collective_publications:=[]|}.
Definition single_owner_trace owner events := Forall (fun event=>match event with
  | MemoryEvent access=>event_owner access=owner | PublicationEvent _=>False end) events.
Lemma fixed_views_collective_step : forall P settings capabilities ctx control memory,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) ctx=Returned tt -> control_views P control ->
  step_collective_thread settings capabilities (single_thread ctx control) memory=
    bind_execution (step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) ctx) control memory)
      (fun '(next,next_memory)=>Returned (single_thread ctx next,next_memory)).
Proof.
  intros P settings capabilities ctx control memory Ec Hviews.
  unfold step_collective_thread;cbn [single_thread collective_thread thread_context collective_wait thread_state];rewrite Ec;cbn [bind_execution].
  destruct control as [expected types region env k|];[|reflexivity].
  destruct Hviews as [Hr Hrest];destruct region as [kind ids|instruction following];[reflexivity|].
  cbn [fixed_views_region] in Hr;apply Bool.andb_true_iff in Hr as [Hi Hf].
  destruct instruction;try reflexivity;discriminate.
Qed.
Theorem single_thread_traced_step : forall P settings capabilities ctx control memory action next events,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) ctx=Returned tt -> control_views P control ->
  traced_action action (single_thread_state settings capabilities ctx control memory)=Returned (next,events) ->
  exists active active_memory,
    step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) ctx) control memory=Returned (active,active_memory) /\
    next=single_thread_state settings capabilities ctx active active_memory /\ control_views P active /\
    single_owner_trace (physical_access_context ctx) events.
Proof.
  intros P settings capabilities ctx control memory [index|index] next events Ec Hviews E.
  - destruct (traced_advance_origin _ _ _ _ E) as [thread [after [after_memory [observation [Et [Es [Eo [En Ee]]]]]]]].
    destruct index as [|index];cbn [single_thread_state collective_threads] in Et;[|destruct index;discriminate].
    inversion Et;subst thread.
    change (step_collective_thread settings capabilities (single_thread ctx control) memory=Returned (after,after_memory)) in Es.
    rewrite (fixed_views_collective_step P settings capabilities ctx control memory Ec Hviews) in Es.
    destruct (step_thread _ _ _ _ _) as [[active active_memory]|r| |r|r] eqn:Estep;cbn [bind_execution] in Es;try discriminate.
    inversion Es;subst after after_memory.
    exists active,active_memory;split;[reflexivity|];split.
    + rewrite En;reflexivity.
    + split;[eapply step_thread_views;eassumption|].
      rewrite Ee;destruct observation as [access|];constructor;[|constructor].
      exact (proj2 (thread_access_valid _ _ _ _ _ _ Eo)).
  - unfold traced_action,collective_action,release_block in E;cbn [single_thread_state collective_threads] in E.
    destruct index as [|index];[discriminate|destruct index;discriminate].
Qed.
Theorem single_thread_reachable : forall P settings capabilities ctx control memory state,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) ctx=Returned tt -> control_views P control ->
  reachable_collective (single_thread_state settings capabilities ctx control memory) state ->
  exists active active_memory,state=single_thread_state settings capabilities ctx active active_memory /\
    thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) ctx) control memory active active_memory /\ control_views P active.
Proof.
  intros P settings capabilities ctx control memory state Ec Hviews Hr;induction Hr.
  - exists control,memory;split;[reflexivity|];split;[constructor|exact Hviews].
  - destruct IHHr as [active [active_memory [Es [Hp Hv]]]];subst s.
    destruct (single_thread_traced_step P _ _ _ _ _ _ _ _ Ec Hv H) as [after [after_memory [Estep [En [Hafter Ho]]]]].
    exists after,after_memory;split;[exact En|];split;[eapply thread_execution_trans;[exact Hp|eapply thread_execution_once;exact Estep]|exact Hafter].
Qed.
Theorem single_thread_trace : forall schedule P settings capabilities ctx control memory next events,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) ctx=Returned tt -> control_views P control ->
  run_trace schedule (single_thread_state settings capabilities ctx control memory)=Returned (next,events) ->
  exists active active_memory,next=single_thread_state settings capabilities ctx active active_memory /\
    thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) ctx) control memory active active_memory /\
    single_owner_trace (physical_access_context ctx) events.
Proof.
  induction schedule as [|action rest IH];intros P settings capabilities ctx control memory next events Ec Hv E;cbn [run_trace] in E.
  - inversion E;subst;exists control,memory;split;[reflexivity|];split;constructor.
  - destruct (traced_action _ _) as [[middle first]|r| |r|r] eqn:Et;cbn [bind_execution] in E;try discriminate.
    destruct (run_trace rest middle) as [[final later]|r| |r|r] eqn:Er;cbn [bind_execution] in E;try discriminate.
    inversion E;subst next events.
    destruct (single_thread_traced_step P _ _ _ _ _ _ _ _ Ec Hv Et) as [active [active_memory [Estep [Em [Hactive Hfirst]]]]];subst middle.
    destruct (IH P _ _ _ _ _ _ _ Ec Hactive Er) as [after [after_memory [En [Hsteps Hlater]]]].
    exists after,after_memory;split;[exact En|];split.
    + eapply thread_execution_step;[exact Estep|exact Hsteps].
    + apply Forall_app;auto.
Qed.
Lemma single_owner_phase_order : forall owner events,
  single_owner_trace owner events -> phase_ordered_trace events.
Proof.
  intros owner events Howner i j a b Hlt Ha Hb Hconf.
  assert (Ea:event_owner a=owner) by (apply (proj1 (Forall_forall _ _) Howner (MemoryEvent a));eapply nth_error_In;exact Ha).
  assert (Eb:event_owner b=owner) by (apply (proj1 (Forall_forall _ _) Howner (MemoryEvent b));eapply nth_error_In;exact Hb).
  eapply ProgramOrder;[exact Hlt|exact Ha|exact Hb|congruence].
Qed.
Lemma single_thread_frontier : forall settings capabilities ctx control memory,
  frontier_nonconflicting (single_thread_state settings capabilities ctx control memory).
Proof.
  intros settings capabilities ctx control memory first second left right first_events second_events Hneq Ef Es.
  destruct (traced_advance_origin _ _ _ _ Ef) as [tf [af [mf [of [Etf Hf]]]]].
  destruct (traced_advance_origin _ _ _ _ Es) as [ts [as_ [ms [os [Ets Hs]]]]].
  destruct first as [|first];cbn [single_thread_state collective_threads] in Etf;[|destruct first;discriminate].
  destruct second as [|second];cbn [single_thread_state collective_threads] in Ets;[contradiction|destruct second;discriminate].
Qed.
Definition single_thread_phase_certificate settings capabilities ctx body env memory
  (Ec:check_bound_launch_context (settings_limits settings) (settings_shape settings) ctx=Returned tt)
  (Hv:collective_valid (single_thread_state settings capabilities ctx (initial_thread_control body env) memory))
  (Hviews:control_views descriptor_injective (initial_thread_control body env))
  (Hdone:exists final,thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) ctx) (initial_thread_control body env) memory ThreadFinished final)
  : phase_source_certificate (single_thread_state settings capabilities ctx (initial_thread_control body env) memory).
Proof.
  refine {|phase_operational:={|source_positive:=_;source_valid:=Hv;source_local_safety:=_;source_uniform:=_;source_independent_frontier:=_|};
    phase_source_layouts:=_;phase_source_order:=_|}.
  - constructor;[apply initial_thread_positive|constructor].
  - intros state Hr index thread Et Hw Hf.
    destruct (single_thread_reachable _ _ _ _ _ _ _ Ec Hviews Hr) as [active [active_memory [Es [Hp Hactive]]]];subst state.
    destruct index as [|index];cbn [single_thread_state collective_threads] in Et;[|destruct index;discriminate].
    inversion Et;subst thread;cbn [single_thread collective_thread thread_state] in Hf.
    destruct Hdone as [final Hdone];destruct (terminating_thread_prefix_enabled _ _ _ _ _ _ _ _ Hdone Hp Hf) as [after [after_memory Eafter]].
    change (exists after_thread after_bytes,step_collective_thread settings capabilities (single_thread ctx active) active_memory=Returned (after_thread,after_bytes)).
    exists (single_thread ctx after),after_memory.
    rewrite (fixed_views_collective_step _ _ _ _ _ _ Ec Hactive),Eafter;reflexivity.
  - intros state Hr thread wait Hin Hw.
    destruct (single_thread_reachable _ _ _ _ _ _ _ Ec Hviews Hr) as [active [active_memory [Es Hp]]];subst state.
    destruct Hin as [Et|[]];subst thread;discriminate.
  - intros state Hr;destruct (single_thread_reachable _ _ _ _ _ _ _ Ec Hviews Hr) as [active [active_memory [Es Hp]]];subst state.
    apply single_thread_frontier.
  - intros state Hr;destruct (single_thread_reachable _ _ _ _ _ _ _ Ec Hviews Hr) as [active [active_memory [Es [Hp Ha]]]];subst state.
    constructor;[|constructor];destruct active as [expected types region local k|];[|exact I].
    destruct Ha as [Hregion [Henv Hk]];intros id descriptor Ed;exact (Henv id (MemrefBinding descriptor) Ed).
  - intros schedule final events E;destruct (single_thread_trace _ _ _ _ _ _ _ _ _ Ec Hviews E) as [active [active_memory [Es [Hp Ho]]]].
    eapply single_owner_phase_order;exact Ho.
Defined.
