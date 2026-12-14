(** * Nested ownership under actual collective interleavings.
    Each participant carries both loop frames and a fixed-view certificate.
    Ownership does not depend on a particular thread schedule. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier FixedViews AccessEvents Trace
  Progress OperationalCommutation BlockCommutation SingleThread.
From Kcert.Analyses Require Import execution.IterationControl mapping.NestedOwnership prefix.PurePrefix admission.MappedCollectiveAdmission collective.IterationCollective base.LaunchInitialization.
Import ListNotations.
Open Scope Z_scope.

Definition nested_participant_owned P settings parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride thread :=
  exists context control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    control_views P control /\
    nested_control_owned (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      parameters values ids prefix initial setup body (row_owner context) row_stride (column_owner context) column_stride control.
Definition nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state :=
  Forall (nested_participant_owned P (collective_settings state) parameters values ids prefix initial setup body
    row_owner row_stride column_owner column_stride) (collective_threads state).
Theorem nested_collective_step_preserves : forall P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride
    state action next events,
  forallb pure_prefix_instruction prefix=true -> forallb nested_leaf_instructionb setup=true -> nested_leaf_regionb body=true ->
  parameter_environment parameters values initial ->
  0<row_stride<scalar_half (launch_index_width (settings_limits (collective_settings state))) Index ->
  0<column_stride<scalar_half (launch_index_width (settings_limits (collective_settings state))) Index ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings state)) (settings_shape (collective_settings state)) context=Returned tt ->
    0<=row_owner context<row_stride /\ 0<=column_owner context<column_stride) ->
  (forall context env,check_bound_launch_context (settings_limits (collective_settings state)) (settings_shape (collective_settings state)) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits (collective_settings state)))
      (PhysicalContext (settings_limits (collective_settings state)) context) prefix initial=Returned env ->
    nested_mapping_environment ids (row_owner context) row_stride (column_owner context) column_stride env) ->
  nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state ->
  traced_action action state=Returned (next,events) ->
  nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride next.
Proof.
  intros P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state [index|index] next events
    Hprefix Hsetup Hbody Hinitial Hrs Hcs Howners Hmapping Howned E.
  - destruct (traced_advance_origin _ _ _ _ E)
      as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
    assert (Ho:nested_participant_owned P (collective_settings state) parameters values ids prefix initial setup body
      row_owner row_stride column_owner column_stride thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread [Hcontext [Hviews Hcontrol]]]]];subst thread.
    rewrite (fixed_views_collective_step P _ _ _ _ _ Hcontext Hviews) in Estep.
    destruct (step_thread _ _ _ _ _) as [[active final]|r| |r|r] eqn:Ethread;
      cbn [bind_execution] in Estep;try discriminate;inversion Estep;subst after memory.
    subst next;unfold nested_collective_owned;cbn [with_collective collective_settings collective_threads].
    apply replace_collective_Forall;[exact Howned|].
    exists context,active;split;[reflexivity|];split;[exact Hcontext|];split.
    + eapply step_thread_views;eassumption.
    + destruct (Howners context Hcontext) as [Hr Hc].
      eapply nested_control_step_preserves;[eapply bound_context_execution;exact Hcontext|exact Hprefix|exact Hsetup|exact Hbody|
        exact Hinitial|exact Hr|exact Hrs|exact Hc|exact Hcs| |exact Hcontrol|exact Ethread].
      intros env Eenv;apply (Hmapping context env Hcontext Eenv).
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ewait Hrest]]]].
    assert (Ho:nested_participant_owned P (collective_settings state) parameters values ids prefix initial setup body
      row_owner row_stride column_owner column_stride thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread Hrest_thread]]];subst thread;discriminate.
Qed.
Theorem nested_collective_reachable : forall P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride launch,
  forallb pure_prefix_instruction prefix=true -> forallb nested_leaf_instructionb setup=true -> nested_leaf_regionb body=true ->
  parameter_environment parameters values initial ->
  0<row_stride<scalar_half (launch_index_width (settings_limits (collective_settings launch))) Index ->
  0<column_stride<scalar_half (launch_index_width (settings_limits (collective_settings launch))) Index ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) context=Returned tt ->
    0<=row_owner context<row_stride /\ 0<=column_owner context<column_stride) ->
  (forall context env,check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits (collective_settings launch)))
      (PhysicalContext (settings_limits (collective_settings launch)) context) prefix initial=Returned env ->
    nested_mapping_environment ids (row_owner context) row_stride (column_owner context) column_stride env) ->
  nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride launch ->
  forall state,reachable_collective launch state ->
    nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state.
Proof.
  intros P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride launch
    Hprefix Hsetup Hbody Hinitial Hrs Hcs Howners Hmapping Hlaunch state Hreachable.
  induction Hreachable;[exact Hlaunch|].
  eapply nested_collective_step_preserves;[exact Hprefix|exact Hsetup|exact Hbody|exact Hinitial| | | | |exact IHHreachable|exact H].
  all:rewrite (reachable_collective_settings _ _ Hreachable);assumption.
Qed.
Theorem nested_collective_access_origin : forall P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride
    state index thread event,
  forallb pure_prefix_instruction prefix=true ->
  nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state ->
  nth_error (collective_threads state) index=Some thread ->
  collective_access (collective_settings state) thread (collective_memory state)=Returned (Some event) ->
  exists context control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits (collective_settings state)) (settings_shape (collective_settings state)) context=Returned tt /\
    event_owner event=physical_access_context context /\
    nested_access_origin parameters values ids setup body (row_owner context) row_stride (column_owner context) column_stride control.
Proof.
  intros P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state index thread event
    Hprefix Howned Et Eaccess.
  assert (Ho:nested_participant_owned P (collective_settings state) parameters values ids prefix initial setup body
    row_owner row_stride column_owner column_stride thread).
  { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
  destruct Ho as [context [control [Ethread [Hcontext [Hviews Hcontrol]]]]];subst thread.
  cbn [collective_access single_thread collective_thread thread_context thread_state] in Eaccess.
  exists context,control;split;[reflexivity|];split;[exact Hcontext|];split.
  - exact (proj2 (thread_access_valid _ _ _ _ _ _ Eaccess)).
  - eapply nested_owned_access_origin;eassumption.
Qed.

Theorem nested_collective_initial_owned : forall P settings capabilities contexts parameters values ids prefix initial setup body
    row_owner row_stride column_owner column_stride memory,
  Forall (fun context=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt) contexts ->
  fixed_views_region (nested_top_region ids prefix setup body)=true -> environment_views P initial ->
  nested_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride
    (initial_launch_state settings capabilities contexts (nested_top_region ids prefix setup body) initial memory).
Proof.
  intros P settings capabilities contexts parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride memory
    Hcontexts Hregion Hviews.
  unfold nested_collective_owned;cbn [initial_launch_state collective_settings collective_threads];unfold initial_launch_threads.
  apply Forall_forall;intros thread Hin;apply in_map_iff in Hin as [context [<- Hin]].
  exists context,(initial_thread_control (nested_top_region ids prefix setup body) initial);split;[reflexivity|];split.
  - apply (proj1 (Forall_forall _ _) Hcontexts context Hin).
  - split.
    + unfold control_views,initial_thread_control;repeat split;assumption || exact I.
    + unfold initial_thread_control;eapply (NestedOwnedPrefix _ _ _ _ _ _ _ _ _ _ _ _ _ [] prefix initial);reflexivity.
Qed.
