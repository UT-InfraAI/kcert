(** * Reachable-state safety from residual mapped thread admission.
    The invariant includes every saved control and a common memory extension.
    Independence and transformation refinement are separate obligations. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep Interleaving Barrier
  FixedViews Trace Progress CollectiveRank OperationalCommutation BlockCommutation PhaseAdmission SingleThread.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.MappedControlAdmission admission.MappedSourceAdmission admission.MappedProgramAdmission admission.FloatToIntegerAdmission base.LaunchInitialization.
Import ListNotations.

Lemma bound_context_execution : forall limits shape context,
  check_bound_launch_context limits shape context=Returned tt ->
  check_execution_context (launch_index_width limits) (PhysicalContext limits context)=Returned tt.
Proof.
  intros limits shape context E;unfold check_bound_launch_context in E.
  destruct (launch_shape_eqb _ _) eqn:Eshape;[|discriminate].
  cbn [check_execution_context];rewrite (proj2 (index_width_eqb_spec _ _) eq_refl);exact E.
Qed.



Definition mapped_participant_admitted settings base thread :=
  exists context control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    mapped_control_admitted (launch_index_width (settings_limits settings)) (settings_memory settings)
      context (settings_shape settings) base control /\ control_views descriptor_injective control.
Definition mapped_collective_admitted base state :=
  memory_initialized_extension base (collective_memory state) /\
  Forall (mapped_participant_admitted (collective_settings state) base) (collective_threads state).

Lemma replace_collective_Forall : forall threads index next (P:barrier_thread->Prop),
  Forall P threads -> P next -> Forall P (replace_collective index next threads).
Proof.
  induction threads as [|thread rest IH];intros [|index] next P Hthreads Hnext;cbn;[constructor|constructor| |].
  - inversion Hthreads;subst;constructor;assumption.
  - inversion Hthreads;subst;constructor;[assumption|apply IH;assumption].
Qed.

Theorem mapped_collective_step_preserves : forall base state action next events,
  mapped_collective_admitted base state -> traced_action action state=Returned (next,events) ->
  mapped_collective_admitted base next.
Proof.
  intros base state [index|index] next events [Hmemory Hthreads] E.
  - destruct (traced_advance_origin _ _ _ _ E)
      as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
    assert (Hthread:mapped_participant_admitted (collective_settings state) base thread).
    { apply (proj1 (Forall_forall _ _) Hthreads);eapply nth_error_In;exact Et. }
    destruct Hthread as [context [control [Ethread [Hcontext [Hcontrol Hviews]]]]];subst thread.
    rewrite (fixed_views_collective_step descriptor_injective _ _ _ _ _ Hcontext Hviews) in Estep.
    destruct (step_thread _ _ _ _ _) as [[active final]|r| |r|r] eqn:Ethreadstep;
      cbn [bind_execution] in Estep;try discriminate.
    inversion Estep;subst after memory.
    destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Hshape Hvalid].
    destruct (mapped_control_step_preserves _ _ _ _ _ _ _ _ _ _
      (bound_context_execution _ _ _ Hcontext) Hshape Hcontrol Hmemory Ethreadstep) as [Hactive Hfinal].
    subst next;split;[exact Hfinal|];cbn [with_collective collective_settings collective_threads].
    apply replace_collective_Forall;[exact Hthreads|].
    exists context,active;split;[reflexivity|];split;[exact Hcontext|];split;[exact Hactive|].
    eapply step_thread_views;[exact Hviews|exact Ethreadstep].
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ewait Hrest]]]].
    assert (Hthread:mapped_participant_admitted (collective_settings state) base thread).
    { apply (proj1 (Forall_forall _ _) Hthreads);eapply nth_error_In;exact Et. }
    destruct Hthread as [context [control [Ethread Hrest_thread]]];subst thread;discriminate.
Qed.

Theorem mapped_collective_reachable : forall base initial state,
  mapped_collective_admitted base initial -> reachable_collective initial state -> mapped_collective_admitted base state.
Proof.
  intros base initial state Hinitial Hreachable;induction Hreachable;[exact Hinitial|].
  eapply mapped_collective_step_preserves;eassumption.
Qed.

Theorem mapped_collective_local_safety : forall base state,
  mapped_collective_admitted base state -> collective_local_safety state.
Proof.
  intros base state [Hmemory Hthreads] index thread Et Hwait Hunfinished.
  assert (Hthread:mapped_participant_admitted (collective_settings state) base thread).
  { apply (proj1 (Forall_forall _ _) Hthreads);eapply nth_error_In;exact Et. }
  destruct Hthread as [context [control [Ethread [Hcontext [Hcontrol Hviews]]]]];subst thread.
  destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Hshape Hvalid].
  cbn [single_thread collective_thread thread_state] in Hunfinished.
  destruct (mapped_control_step _ _ _ _ _ _ _ _ (bound_context_execution _ _ _ Hcontext)
    Hshape Hcontrol Hmemory Hunfinished) as [active [final [Estep Hrest]]].
  exists (single_thread context active),final.
  rewrite (fixed_views_collective_step descriptor_injective _ _ _ _ _ Hcontext Hviews),Estep;reflexivity.
Qed.

Theorem mapped_collective_uniform : forall base state,
  mapped_collective_admitted base state -> collective_uniform state.
Proof.
  intros base state [Hmemory Hthreads] thread wait Hin Ewait.
  apply (proj1 (Forall_forall _ _) Hthreads) in Hin.
  destruct Hin as [context [control [Ethread Hrest]]];subst thread;discriminate.
Qed.

Theorem mapped_collective_layouts : forall base state,
  mapped_collective_admitted base state -> state_layouts_valid state.
Proof.
  intros base state [Hmemory Hthreads];apply Forall_forall;intros thread Hin.
  apply (proj1 (Forall_forall _ _) Hthreads) in Hin.
  destruct Hin as [context [control [Ethread [Hcontext [Hcontrol Hviews]]]]];subst thread.
  destruct control as [expected types region env continuation|];[|exact I].
  destruct Hviews as [Hregion [Henv Hcontinuation]].
  intros id descriptor E;exact (Henv id (MemrefBinding descriptor) E).
Qed.

Theorem mapped_initial_launch_admitted : forall settings capabilities contexts body env base schema parameters
  (checked:checked_mapped_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
    schema parameters body (settings_shape settings)),
  check_launch_contexts settings contexts=Returned tt ->
  fixed_views_region body=true -> environment_views descriptor_injective env ->
  (forall context,In context contexts -> admission_environment_models (launch_index_width (settings_limits settings))
    (settings_memory settings) (physical_access_context context) base
    (mapped_initial_facts _ _ _ _ _ _ checked) env) ->
  mapped_collective_admitted base (initial_launch_state settings capabilities contexts body env base).
Proof.
  intros settings capabilities contexts body env base schema parameters checked Hcontexts Hfixed Hviews Henv.
  split;[apply memory_initialized_extension_refl|].
  cbn [initial_launch_state collective_settings collective_threads];unfold initial_launch_threads.
  apply Forall_forall;intros thread Hthread;apply in_map_iff in Hthread as [context [<- Hcontext]].
  exists context,(initial_thread_control body env);split;[reflexivity|];split.
  - apply (proj1 (Forall_forall _ _) (checked_contexts_bound _ _ Hcontexts) context Hcontext).
  - split.
    + destruct (mapped_body_checked _ _ _ _ _ _ checked) as [next E].
      apply checked_binary_mapped_program_budget in E.
      eapply MappedControlTop;[exact E|apply Henv;exact Hcontext|apply float_env_models_nil].
    + split;[exact Hfixed|];split;[exact Hviews|exact I].
Qed.
