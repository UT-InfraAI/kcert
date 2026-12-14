(** * Collective safety from scoped residual admission.
    Each participant keeps its source facts and saved loop certificates. The
    pool shares one initialized-memory extension. A successful store preserves
    that extension, so every admitted participant can continue after the store.
    These results cover completion. Memory independence remains a separate
    premise for transformation refinement. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments MemoryTotality LaunchContext CompactParticipants ThreadStep
  Interleaving Barrier FixedViews Trace Progress CollectiveRank PhaseAdmission SingleThread OperationalCommutation BlockCommutation.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualAdmissionTree contextual.ContextualControlAdmission contextual.ContextualSourceAdmission base.LaunchInitialization base.CompleteLaunchInitialization admission.ArgumentAdmission base.ContractInitialization.
Import ListNotations.

Definition contextual_participant_admitted scope settings base thread :=
  exists context control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    scope (PhysicalContext (settings_limits settings) context) /\
    contextual_control_admitted (launch_index_width (settings_limits settings)) scope (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) base control /\ control_views descriptor_injective control.
Definition contextual_collective_admitted scope base state :=
  memory_initialized_extension base (collective_memory state) /\
  Forall (contextual_participant_admitted scope (collective_settings state) base) (collective_threads state).

Lemma contextual_bound_context_execution : forall limits shape context,
  check_bound_launch_context limits shape context=Returned tt ->
  check_execution_context (launch_index_width limits) (PhysicalContext limits context)=Returned tt.
Proof.
  intros limits shape context E;unfold check_bound_launch_context in E.
  destruct (launch_shape_eqb _ _) eqn:Eshape;[|discriminate].
  cbn [check_execution_context];rewrite (proj2 (index_width_eqb_spec _ _) eq_refl);exact E.
Qed.
Lemma contextual_replace_collective_Forall : forall threads index next (P:barrier_thread->Prop),
  Forall P threads -> P next -> Forall P (replace_collective index next threads).
Proof.
  induction threads as [|thread rest IH];intros [|index] next P Hthreads Hnext;cbn;[constructor|constructor| |].
  - inversion Hthreads;subst;constructor;assumption.
  - inversion Hthreads;subst;constructor;[assumption|apply IH;assumption].
Qed.
Theorem contextual_collective_step_preserves : forall scope base state action next events,
  contextual_collective_admitted scope base state -> traced_action action state=Returned (next,events) ->
  contextual_collective_admitted scope base next.
Proof.
  intros scope base state [index|index] next events [Hmemory Hthreads] E.
  - destruct (traced_advance_origin _ _ _ _ E)
      as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
    assert (Hthread:contextual_participant_admitted scope (collective_settings state) base thread).
    { apply (proj1 (Forall_forall _ _) Hthreads);eapply nth_error_In;exact Et. }
    destruct Hthread as [context [control [Ethread [Hcontext [Hscope [Hcontrol Hviews]]]]]];subst thread.
    rewrite (fixed_views_collective_step descriptor_injective _ _ _ _ _ Hcontext Hviews) in Estep.
    destruct (step_thread _ _ _ _ _) as [[active final]|r| |r|r] eqn:Ethreadstep;
      cbn [bind_execution] in Estep;try discriminate.
    inversion Estep;subst after memory.
    destruct (contextual_control_step_preserves _ _ _ _ _ _ _ _ _ Hscope
      (contextual_bound_context_execution _ _ _ Hcontext) Hcontrol Hmemory Ethreadstep) as [Hactive Hfinal].
    subst next;split;[exact Hfinal|];cbn [with_collective collective_settings collective_threads].
    apply contextual_replace_collective_Forall;[exact Hthreads|].
    exists context,active;split;[reflexivity|];split;[exact Hcontext|];split;[exact Hscope|];split;[exact Hactive|].
    eapply step_thread_views;[exact Hviews|exact Ethreadstep].
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ewait Hrest]]]].
    assert (Hthread:contextual_participant_admitted scope (collective_settings state) base thread).
    { apply (proj1 (Forall_forall _ _) Hthreads);eapply nth_error_In;exact Et. }
    destruct Hthread as [context [control [Ethread Hrest_thread]]];subst thread;discriminate.
Qed.
Theorem contextual_collective_reachable : forall scope base initial state,
  contextual_collective_admitted scope base initial -> reachable_collective initial state ->
  contextual_collective_admitted scope base state.
Proof.
  intros scope base initial state Hinitial Hreachable;induction Hreachable;[exact Hinitial|].
  eapply contextual_collective_step_preserves;eassumption.
Qed.
Theorem contextual_collective_local_safety : forall scope base state,
  contextual_collective_admitted scope base state -> collective_local_safety state.
Proof.
  intros scope base state [Hmemory Hthreads] index thread Et Hwait Hunfinished.
  assert (Hthread:contextual_participant_admitted scope (collective_settings state) base thread).
  { apply (proj1 (Forall_forall _ _) Hthreads);eapply nth_error_In;exact Et. }
  destruct Hthread as [context [control [Ethread [Hcontext [Hscope [Hcontrol Hviews]]]]]];subst thread.
  cbn [single_thread collective_thread thread_state] in Hunfinished.
  destruct (contextual_control_step _ _ _ _ _ _ _ Hscope (contextual_bound_context_execution _ _ _ Hcontext)
    Hcontrol Hmemory Hunfinished) as [active [final [Estep Hrest]]].
  exists (single_thread context active),final.
  rewrite (fixed_views_collective_step descriptor_injective _ _ _ _ _ Hcontext Hviews),Estep;reflexivity.
Qed.
Theorem contextual_collective_no_wait : forall scope base state thread,
  contextual_collective_admitted scope base state -> In thread (collective_threads state) -> collective_wait thread=None.
Proof.
  intros scope base state thread [_ Hthreads] Hin;apply (proj1 (Forall_forall _ _) Hthreads) in Hin.
  destruct Hin as [context [control [Ethread Hrest]]];subst thread;reflexivity.
Qed.
Theorem contextual_collective_uniform : forall scope base state,
  contextual_collective_admitted scope base state -> collective_uniform state.
Proof.
  intros scope base state H thread wait Hin Ewait.
  rewrite (contextual_collective_no_wait _ _ _ _ H Hin) in Ewait;discriminate.
Qed.
Theorem contextual_collective_layouts : forall scope base state,
  contextual_collective_admitted scope base state -> state_layouts_valid state.
Proof.
  intros scope base state [Hmemory Hthreads];apply Forall_forall;intros thread Hin.
  apply (proj1 (Forall_forall _ _) Hthreads) in Hin.
  destruct Hin as [context [control [Ethread [Hcontext [Hscope [Hcontrol Hviews]]]]]];subst thread.
  destruct control as [expected types region env continuation|];[|exact I].
  destruct Hviews as [Hregion [Henv Hcontinuation]].
  intros id descriptor E;exact (Henv id (MemrefBinding descriptor) E).
Qed.
Theorem contextual_collective_positive : forall scope base state,
  contextual_collective_admitted scope base state -> collective_positive state.
Proof.
  intros scope base state [_ Hthreads];apply Forall_forall;intros thread Hin.
  apply (proj1 (Forall_forall _ _) Hthreads) in Hin.
  destruct Hin as [context [control [Ethread [Hcontext [Hscope [Hcontrol Hviews]]]]]];subst thread.
  cbn [barrier_thread_positive single_thread collective_wait collective_thread thread_state].
  eapply contextual_control_positive;exact Hcontrol.
Qed.
Theorem contextual_collective_enabled : forall scope base state,
  contextual_collective_admitted scope base state -> ~collective_finished state -> enabled_action state.
Proof.
  intros scope base state H Hunfinished;destruct (existsb runnable_threadb (collective_threads state)) eqn:Er.
  - apply collective_runnable_enabled;[eapply contextual_collective_local_safety;exact H|exact Er].
  - exfalso;apply Hunfinished;apply no_runnable_or_pending_finished;[exact Er|].
    apply Bool.not_true_is_false;intros Ep;apply existsb_exists in Ep as [thread [Hin Ep]].
    unfold pending_threadb in Ep;rewrite (contextual_collective_no_wait _ _ _ _ H Hin) in Ep;discriminate.
Qed.
Definition contextual_collective_progress scope base initial
  (Hinitial:contextual_collective_admitted scope base initial) : progress_certificate initial.
Proof.
  refine {|progress_variant:=collective_variant|}.
  - intros state Hr Hunfinished;eapply contextual_collective_enabled;[|exact Hunfinished].
    eapply contextual_collective_reachable;eassumption.
  - intros state action next events Hr E;apply traced_action_variant_decreases with action events.
    + eapply contextual_collective_positive;eapply contextual_collective_reachable;eassumption.
    + exact E.
Defined.
Theorem contextual_collective_complete : forall scope base initial,
  contextual_collective_admitted scope base initial -> exists schedule final events,
    run_trace schedule initial=Returned (final,events) /\ collective_finished final /\
    memory_initialized_extension base (collective_memory final) /\ state_layouts_valid final /\
    (length schedule<=collective_variant initial)%nat.
Proof.
  intros scope base initial Hinitial.
  destruct (progress_complete_run_exists initial (contextual_collective_progress scope base initial Hinitial) initial (ReachInitial initial))
    as [schedule [final [events [E [Hfinished Hbound]]]]].
  pose proof (contextual_collective_reachable _ _ _ _ Hinitial (run_trace_reachable _ _ _ _ _ (ReachInitial initial) E)) as Hfinal.
  exists schedule,final,events;split;[exact E|];split;[exact Hfinished|];split;[exact (proj1 Hfinal)|];split.
  - eapply contextual_collective_layouts;exact Hfinal.
  - exact Hbound.
Qed.
Theorem contextual_initial_launch_admitted : forall scope settings capabilities contexts body env base facts,
  check_launch_contexts settings contexts=Returned tt ->
  contextual_admission_tree (launch_index_width (settings_limits settings)) scope ReturnExit facts body ->
  fixed_views_region body=true -> environment_views descriptor_injective env ->
  (forall context,In context contexts -> scope (PhysicalContext (settings_limits settings) context)) ->
  (forall context,In context contexts -> admission_environment_models (launch_index_width (settings_limits settings))
    (settings_memory settings) (physical_access_context context) base facts env) ->
  contextual_collective_admitted scope base (initial_launch_state settings capabilities contexts body env base).
Proof.
  intros scope settings capabilities contexts body env base facts Hcontexts Htree Hfixed Hviews Hscope Henv.
  split;[apply memory_initialized_extension_refl|].
  cbn [initial_launch_state collective_settings collective_threads];unfold initial_launch_threads.
  apply Forall_forall;intros thread Hthread;apply in_map_iff in Hthread as [context [<- Hcontext]].
  exists context,(initial_thread_control body env);split;[reflexivity|];split.
  - apply (proj1 (Forall_forall _ _) (checked_contexts_bound _ _ Hcontexts) context Hcontext).
  - split;[apply Hscope;exact Hcontext|];split.
    + eapply contextual_initial_control_admitted;[exact Htree|apply Henv;exact Hcontext].
    + split;[exact Hfixed|];split;[exact Hviews|exact I].
Qed.
Theorem contextual_caller_launch_admitted : forall settings capabilities contexts body schema parameters
  (checked:checked_contextual_mapped_tree (launch_index_width (settings_limits settings)) (settings_memory settings)
    schema parameters body (settings_shape settings)) values entries arguments,
  check_launch_contexts settings contexts=Returned tt -> fixed_views_region body=true ->
  input_contract_valid (launch_index_width (settings_limits settings)) (settings_memory settings) (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments -> environment_views descriptor_injective (argument_environment arguments) ->
  contextual_collective_admitted (launch_context_scope (settings_shape settings)) (listed_memory entries)
    (initial_launch_state settings capabilities contexts body (argument_environment arguments) (listed_memory entries)).
Proof.
  intros settings capabilities contexts body schema parameters checked values entries arguments Hcontexts Hfixed Hi Earguments Hviews.
  eapply contextual_initial_launch_admitted with (facts:=contextual_tree_initial_facts _ _ _ _ _ _ checked);
    [exact Hcontexts|apply contextual_tree_body;exact checked|exact Hfixed|exact Hviews| |].
  - intros context Hin;exists (settings_limits settings),context;split;[reflexivity|].
    destruct (check_bound_launch_context_sound _ _ _
      ((proj1 (Forall_forall _ _) (checked_contexts_bound _ _ Hcontexts)) context Hin)) as [Hshape Hvalid];exact Hshape.
  - intros context Hin;eapply generated_argument_environment;
      [exact Hi|exact Earguments|apply contextual_tree_facts_generated;exact checked].
Qed.

(** Complete participants are supplied by the shared constructor. The checker
    need only inspect the launch shape, source tree, and caller signature. *)
Theorem contextual_complete_caller_launch_admitted : forall settings capabilities body schema parameters
  (checked:checked_contextual_mapped_tree (launch_index_width (settings_limits settings)) (settings_memory settings)
    schema parameters body (settings_shape settings)) values entries arguments,
  check_launch (settings_limits settings) (settings_shape settings)=Returned tt -> fixed_views_region body=true ->
  forallb (fun parameter=>identity_argument_type (snd parameter)) parameters=true ->
  input_contract_valid (launch_index_width (settings_limits settings)) (settings_memory settings) (map snd parameters) schema values entries ->
  attach_arguments parameters values=Returned arguments ->
  contextual_collective_admitted (launch_context_scope (settings_shape settings)) (listed_memory entries)
    (initial_launch_state settings capabilities
      (materialize_participants (settings_shape settings) CompleteLaunchParticipants) body (argument_environment arguments) (listed_memory entries)).
Proof.
  intros settings capabilities body schema parameters checked values entries arguments Hlaunch Hfixed Hidentity Hi Earguments.
  eapply contextual_caller_launch_admitted;[exact checked|eapply complete_launch_contexts_checked;exact Hlaunch|
    exact Hfixed|exact Hi|exact Earguments|].
  eapply contract_argument_environment_injective;eassumption.
Qed.
