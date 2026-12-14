(** * Internal invocations bind one checked caller and argument table to a full grid *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory AddressBinding LaunchContext ThreadStep Interleaving Barrier Ordering Trace TraceAdmission LaunchCoverage FiniteMemory KernelArguments.
From Kcert.Spec.target Require Import Launch Barrier Visibility.
Import ListNotations.
Open Scope string_scope.
Definition caller_globalsb (entries : list allocation_entry) :=
  forallb (fun entry => domain_eqb (allocation_domain (entry_allocation entry)) GlobalDomain) entries.
Lemma caller_globalsb_spec : forall entries,
  caller_globalsb entries=true <-> Forall (fun entry => allocation_domain (entry_allocation entry)=GlobalDomain) entries.
Proof. intros. unfold caller_globalsb. rewrite forallb_forall,Forall_forall. setoid_rewrite domain_eqb_spec. tauto. Qed.
Theorem checked_caller_global : forall entries id allocation,
  caller_globalsb entries=true -> listed_memory entries id=Some allocation -> allocation_domain allocation=GlobalDomain.
Proof.
  intros entries id allocation Hc Ha. apply caller_globalsb_spec in Hc.
  destruct (lookup_allocation_entry _ _ _ Ha) as [entry [Hin [_ Ea]]].
  rewrite Forall_forall in Hc. rewrite <- Ea. apply Hc. exact Hin.
Qed.
Definition uniform_participants (contexts : list launch_context) arguments :=
  map (fun context => {|participant_context:=context;participant_environment:=argument_environment arguments|}) contexts.
Definition initialize_invocation settings capabilities body contexts parameters values entries : execution_outcome barrier_state :=
  let iw := launch_index_width (settings_limits settings) in
  let cfg := settings_memory settings in
  if caller_globalsb entries && check_finite_memory cfg entries then
    bind_execution (attach_arguments parameters values) (fun arguments =>
      if check_arguments iw cfg (listed_memory entries) arguments then
        initialize_full_launch settings capabilities body (uniform_participants contexts arguments) (listed_memory entries)
      else Unsupported "kernel argument type, value, or identity")
  else Unsupported "caller allocation table".
Theorem initialize_invocation_origin : forall settings capabilities body contexts parameters values entries initial,
  initialize_invocation settings capabilities body contexts parameters values entries=Returned initial ->
  caller_globalsb entries=true /\ check_finite_memory (settings_memory settings) entries=true /\ exists arguments,
    attach_arguments parameters values=Returned arguments /\
    argument_signature arguments=parameters /\ map argument_binding arguments=values /\
    check_arguments (launch_index_width (settings_limits settings)) (settings_memory settings) (listed_memory entries) arguments=true /\
    initialize_full_launch settings capabilities body (uniform_participants contexts arguments) (listed_memory entries)=Returned initial.
Proof.
  intros settings capabilities body contexts parameters values entries initial H. unfold initialize_invocation in H.
  destruct (caller_globalsb entries && check_finite_memory _ _) eqn:Em;[|discriminate].
  apply Bool.andb_true_iff in Em as [Hg Hm].
  destruct (attach_arguments _ _) as [arguments|r| |r|r] eqn:Ea;cbn in H;try discriminate.
  destruct (check_arguments _ _ _ _) eqn:Ev;[|discriminate].
  destruct (attach_arguments_exact _ _ _ Ea) as [Es Evalues].
  split;[exact Hg|]. split;[exact Hm|]. exists arguments. repeat split;assumption.
Qed.
Theorem initialize_invocation_sound : forall settings capabilities body contexts parameters values entries initial,
  initialize_invocation settings capabilities body contexts parameters values entries=Returned initial ->
  launch_pool_complete initial /\ collective_settings initial=settings /\ collective_memory initial=listed_memory entries /\
  bindings_cover (collective_memory initial) (listed_bindings entries) /\ allocations_disjoint (collective_memory initial).
Proof.
  intros. destruct (initialize_invocation_origin _ _ _ _ _ _ _ _ H) as [_ [Hm [arguments [_ [_ [_ [_ Hi]]]]]]].
  pose proof (initialize_full_launch_sound _ _ _ _ _ _ Hi) as Hv.
  destruct (initialize_full_launch_origin _ _ _ _ _ _ Hi) as [_ [Es [Em _]]].
  destruct (check_finite_memory_sound _ _ Hm) as [_ [_ [Hcover Hseparate]]].
  split;[exact Hv|]. split;[exact Es|]. split;[exact Em|]. rewrite Em. split;assumption.
Qed.
Lemma initialize_interleaving_pool : forall settings seeds memory s,
  initialize_interleaving settings seeds memory=Returned s -> machine_threads s=map start_thread seeds.
Proof.
  intros. unfold initialize_interleaving in H.
  destruct (check_launch _ _) as [[]|r| |r|r];cbn in H;try discriminate.
  destruct (check_pool _ _) as [[]|r| |r|r];cbn in H;try discriminate.
  destruct (owners_distinctb _);[|discriminate]. inversion H;reflexivity.
Qed.
Lemma initialize_barriers_pool : forall settings capabilities body participants memory s,
  initialize_barriers settings capabilities body participants memory=Returned s ->
  collective_threads s=map (fun participant => start_collective (start_thread
    {|seed_context:=participant_context participant;seed_body:=body;seed_environment:=participant_environment participant|})) participants.
Proof.
  intros. unfold initialize_barriers in H.
  destruct (barrier_capabilities_check _ && region_barriers_check _ && unique_barrier_sitesb _);[|discriminate].
  destruct (initialize_interleaving _ _ _) as [initial|r| |r|r] eqn:E;cbn in H;try discriminate.
  destruct (full_blocksb _ _);[|discriminate]. inversion H;subst s. cbn.
  rewrite (initialize_interleaving_pool _ _ _ _ E),!map_map. reflexivity.
Qed.
Theorem initialize_invocation_threads : forall settings capabilities body contexts parameters values entries initial,
  initialize_invocation settings capabilities body contexts parameters values entries=Returned initial -> exists arguments,
  arguments_valid (launch_index_width (settings_limits settings)) (settings_memory settings) (listed_memory entries) arguments /\
  argument_signature arguments=parameters /\ map argument_binding arguments=values /\
  Forall (fun thread => In (thread_context (collective_thread thread)) contexts /\
    thread_state (collective_thread thread)=initial_thread_control body (argument_environment arguments) /\
    collective_wait thread=None /\ collective_generation thread=0%N) (collective_threads initial).
Proof.
  intros. destruct (initialize_invocation_origin _ _ _ _ _ _ _ _ H) as [_ [_ [arguments [_ [Hs [Hv [Hcheck Hi]]]]]]].
  destruct (initialize_full_launch_origin _ _ _ _ _ _ Hi) as [Hb _].
  exists arguments. split;[apply check_arguments_spec;exact Hcheck|]. split;[exact Hs|]. split;[exact Hv|].
  rewrite (initialize_barriers_pool _ _ _ _ _ _ Hb). unfold uniform_participants. rewrite map_map.
  apply Forall_forall. intros thread Hin. apply in_map_iff in Hin as [context [Et Hin]]. subst thread. cbn.
  split;[exact Hin|]. repeat split;reflexivity.
Qed.
Definition execute_checked_invocation settings capabilities body contexts parameters values entries schedule :=
  bind_execution (initialize_invocation settings capabilities body contexts parameters values entries) (fun initial =>
    bind_execution (execute_trace schedule initial) (fun '(next,events) =>
      if check_finite_trace (launch_index_width (settings_limits settings)) (settings_memory settings) entries events
      then Returned (next,events) else Unsupported "invocation byte trace" )).
Theorem checked_invocation_origin : forall settings capabilities body contexts parameters values entries schedule next events,
  execute_checked_invocation settings capabilities body contexts parameters values entries schedule=Returned (next,events) ->
  exists initial, initialize_invocation settings capabilities body contexts parameters values entries=Returned initial /\
    execute_trace schedule initial=Returned (next,events) /\
    check_finite_trace (launch_index_width (settings_limits settings)) (settings_memory settings) entries events=true.
Proof.
  intros. unfold execute_checked_invocation in H.
  destruct (initialize_invocation _ _ _ _ _ _ _) as [initial|r| |r|r] eqn:Ei;cbn in H;try discriminate.
  destruct (execute_trace _ _) as [[final trace]|r| |r|r] eqn:Et;cbn in H;try discriminate.
  destruct (check_finite_trace _ _ _ _) eqn:Ec;[|discriminate]. inversion H;subst. exists initial. auto.
Qed.
Theorem checked_invocation_complete : forall settings capabilities body contexts parameters values entries schedule next events,
  execute_checked_invocation settings capabilities body contexts parameters values entries schedule=Returned (next,events) ->
  launch_pool_complete next /\
  Forall (fun thread => thread_state (collective_thread thread)=ThreadFinished /\ collective_wait thread=None) (collective_threads next).
Proof.
  intros. destruct (checked_invocation_origin _ _ _ _ _ _ _ _ _ _ H) as [initial [Hi [Ht _]]].
  destruct (initialize_invocation_sound _ _ _ _ _ _ _ _ Hi) as [Hcomplete _].
  destruct Hcomplete as [Hv Hg]. pose proof (execute_trace_valid_complete _ _ _ _ Hv Ht) as [_ Hfinished].
  unfold execute_trace in Ht. destruct (run_trace _ _) as [[final trace]|r| |r|r] eqn:E;cbn in Ht;try discriminate.
  destruct (forallb _ _);[|discriminate]. inversion Ht;subst. split;[|exact Hfinished].
  eapply run_trace_preserves_full_launch;[split;eassumption|exact E].
Qed.
Theorem checked_invocation_visibility_witness : forall contract settings capabilities body contexts parameters values entries schedule next events,
  execute_checked_invocation settings capabilities body contexts parameters values entries schedule=Returned (next,events) ->
  exists sources, admitted_visibility contract (listed_memory entries) events sources.
Proof.
  intros. destruct (checked_invocation_origin _ _ _ _ _ _ _ _ _ _ H) as [initial [_ [_ Hcheck]]].
  unfold check_finite_trace in Hcheck. apply Bool.andb_true_iff in Hcheck as [_ Htrace].
  eapply checked_trace_target_witness;exact Htrace.
Qed.
