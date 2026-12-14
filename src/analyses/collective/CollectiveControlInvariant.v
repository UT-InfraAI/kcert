(** * Lift a local control invariant to actual collective interleavings.
    Fixed-view participants use the shared thread-step correspondence. The
    caller supplies one local preservation proof for its control property. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier FixedViews AccessEvents Trace
  Progress OperationalCommutation BlockCommutation SingleThread.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission collective.IterationCollective base.LaunchInitialization.
Import ListNotations.
Definition participant_control_invariant P (invariant:interleaving_settings->launch_context->thread_control->Prop) settings thread :=
  exists context control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    control_views P control /\ invariant settings context control.
Definition collective_control_invariant P invariant state :=
  Forall (participant_control_invariant P invariant (collective_settings state)) (collective_threads state).
Theorem collective_control_invariant_step : forall P invariant state action next events,
  (forall context control memory active final,
    check_bound_launch_context (settings_limits (collective_settings state)) (settings_shape (collective_settings state)) context=Returned tt ->
    invariant (collective_settings state) context control ->
    step_thread (launch_index_width (settings_limits (collective_settings state)))
      (settings_memory (collective_settings state)) (PhysicalContext (settings_limits (collective_settings state)) context)
      control memory=Returned (active,final) -> invariant (collective_settings state) context active) ->
  collective_control_invariant P invariant state -> traced_action action state=Returned (next,events) ->
  collective_control_invariant P invariant next.
Proof.
  intros P invariant state [index|index] next events Hlocal Howned E.
  - destruct (traced_advance_origin _ _ _ _ E)
      as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
    assert (Ho:participant_control_invariant P invariant (collective_settings state) thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread [Hcontext [Hviews Hcontrol]]]]];subst thread.
    rewrite (fixed_views_collective_step P _ _ _ _ _ Hcontext Hviews) in Estep.
    destruct (step_thread _ _ _ _ _) as [[active final]|r| |r|r] eqn:Ethread;
      cbn [bind_execution] in Estep;try discriminate;inversion Estep;subst after memory.
    subst next;unfold collective_control_invariant;cbn [with_collective collective_settings collective_threads].
    apply replace_collective_Forall;[exact Howned|].
    exists context,active;split;[reflexivity|];split;[exact Hcontext|];split.
    + eapply step_thread_views;eassumption.
    + eapply Hlocal;eassumption.
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ewait Hrest]]]].
    assert (Ho:participant_control_invariant P invariant (collective_settings state) thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread Hrest_thread]]];subst thread;discriminate.
Qed.
Theorem collective_control_invariant_reachable : forall P invariant launch,
  (forall context control memory active final,
    check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) context=Returned tt ->
    invariant (collective_settings launch) context control ->
    step_thread (launch_index_width (settings_limits (collective_settings launch)))
      (settings_memory (collective_settings launch)) (PhysicalContext (settings_limits (collective_settings launch)) context)
      control memory=Returned (active,final) -> invariant (collective_settings launch) context active) ->
  collective_control_invariant P invariant launch -> forall state,reachable_collective launch state ->
  collective_control_invariant P invariant state.
Proof.
  intros P invariant launch Hlocal Hlaunch state Hreachable;induction Hreachable;[exact Hlaunch|].
  eapply collective_control_invariant_step;[|exact IHHreachable|exact H].
  rewrite (reachable_collective_settings _ _ Hreachable);exact Hlocal.
Qed.
Theorem collective_control_invariant_initial : forall P invariant settings capabilities contexts body env memory,
  Forall (fun context=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt) contexts ->
  fixed_views_region body=true -> environment_views P env ->
  (forall context,In context contexts -> invariant settings context (initial_thread_control body env)) ->
  collective_control_invariant P invariant (initial_launch_state settings capabilities contexts body env memory).
Proof.
  intros P invariant settings capabilities contexts body env memory Hcontexts Hregion Hviews Hinitial.
  unfold collective_control_invariant;cbn [initial_launch_state collective_settings collective_threads];unfold initial_launch_threads.
  apply Forall_forall;intros thread Hin;apply in_map_iff in Hin as [context [<- Hin]].
  exists context,(initial_thread_control body env);split;[reflexivity|];split.
  - apply (proj1 (Forall_forall _ _) Hcontexts context Hin).
  - split.
    + unfold control_views,initial_thread_control;repeat split;assumption || exact I.
    + apply Hinitial;exact Hin.
Qed.
