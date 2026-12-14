(** * Collective ownership and actual-access independence.
    Residual admission and ownership are separate preserved invariants. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryTotality AddressBinding LaunchContext ThreadStep Interleaving Barrier
  FixedViews AccessEvents Trace Ordering OperationalCommutation BlockCommutation Progress CollectiveRank OperationalFork PhaseAdmission SingleThread.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationIndependence execution.IterationControl prefix.PurePrefix affine.GridStride admission.MappedCollectiveAdmission base.LaunchInitialization collective.IterationCollective mapping.NestedOwnership execution.GroupedIterationControl memory.GroupedIndexOwnership.
Import ListNotations.
Open Scope Z_scope.

Definition grouped_participant_owned settings parameters values prefix initial lower upper step induction body owner stride thread :=
  exists context control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    iteration_control_owned (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      parameters values prefix initial lower upper step induction body (owner context) stride control /\
    grouped_index_owned (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      prefix initial lower upper step induction body stride control.
Definition grouped_collective_owned parameters values prefix initial lower upper step induction body owner stride state :=
  Forall (grouped_participant_owned (collective_settings state) parameters values prefix initial lower upper step induction body owner stride)
    (collective_threads state).
Theorem grouped_collective_step_preserves : forall parameters values prefix initial lower upper step induction body owner stride
    base state action next events,
  forallb pure_prefix_instruction prefix=true -> nested_leaf_regionb body=true ->
  parameter_environment parameters values initial ->
  0<stride<scalar_half (launch_index_width (settings_limits (collective_settings state))) Index ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings state))
    (settings_shape (collective_settings state)) context=Returned tt -> 0<=owner context<stride) ->
  (forall context env,check_bound_launch_context (settings_limits (collective_settings state))
    (settings_shape (collective_settings state)) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits (collective_settings state)))
      (PhysicalContext (settings_limits (collective_settings state)) context) prefix initial=Returned env ->
    env lower=Some (ScalarBinding (Bits Index (owner context))) /\ env step=Some (ScalarBinding (Bits Index stride))) ->
  mapped_collective_admitted base state ->
  grouped_collective_owned parameters values prefix initial lower upper step induction body owner stride state ->
  traced_action action state=Returned (next,events) ->
  grouped_collective_owned parameters values prefix initial lower upper step induction body owner stride next.
Proof.
  intros parameters values prefix initial lower upper step induction body owner stride base state [index|index] next events
    Hprefix Hbody Hinitial Hstride Howners Hmapping [Hmemory Hadmitted] Howned E.
  - destruct (traced_advance_origin _ _ _ _ E)
      as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
    assert (Ho:grouped_participant_owned (collective_settings state) parameters values prefix initial lower upper step induction body owner stride thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    assert (Ha:mapped_participant_admitted (collective_settings state) base thread).
    { apply (proj1 (Forall_forall _ _) Hadmitted);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread [Hcontext [Hcontrol Hindices]]]]].
    destruct Ha as [actual [old [Eactual [Hactual [Hold Hviews]]]]].
    rewrite Ethread in Eactual;inversion Eactual;subst actual old thread.
    rewrite (fixed_views_collective_step descriptor_injective _ _ _ _ _ Hcontext Hviews) in Estep.
    destruct (step_thread _ _ _ _ _) as [[active final]|r| |r|r] eqn:Ethreadstep;
      cbn [bind_execution] in Estep;try discriminate;inversion Estep;subst after memory.
    subst next;unfold grouped_collective_owned;cbn [with_collective collective_settings collective_threads].
    apply replace_collective_Forall;[exact Howned|].
    exists context,active;split;[reflexivity|];split;[exact Hcontext|];split.
    + eapply grouped_iteration_control_step_preserves;[eapply bound_context_execution;exact Hcontext|exact Hprefix|exact Hbody|exact Hinitial|
      apply Howners;exact Hcontext|exact Hstride| |exact Hcontrol|exact Ethreadstep].
      intros env Eenv;apply (Hmapping context env Hcontext Eenv).
    + eapply grouped_index_step_preserves with (owner:=owner context);
        [eapply bound_context_execution;exact Hcontext|exact Hprefix|exact Hbody|apply Howners;exact Hcontext|
          exact Hstride| |exact Hindices|exact Ethreadstep].
      intros env Eenv;apply (Hmapping context env Hcontext Eenv).
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ewait Hrest]]]].
    assert (Ho:grouped_participant_owned (collective_settings state) parameters values prefix initial lower upper step induction body owner stride thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread Hrest_thread]]];subst thread;discriminate.
Qed.
Theorem grouped_initial_launch_owned : forall settings capabilities contexts parameters values prefix initial lower upper step induction body owner stride memory,
  check_launch_contexts settings contexts=Returned tt ->
  grouped_collective_owned parameters values prefix initial lower upper step induction body owner stride
    (initial_launch_state settings capabilities contexts
      (iteration_prefix_region prefix lower upper step induction body) initial memory).
Proof.
  intros settings capabilities contexts parameters values prefix initial lower upper step induction body owner stride memory Hcontexts.
  unfold grouped_collective_owned;cbn [initial_launch_state collective_settings collective_threads];unfold initial_launch_threads.
  apply Forall_forall;intros thread Hin;apply in_map_iff in Hin as [context [<- Hcontext]].
  exists context,(initial_thread_control (iteration_prefix_region prefix lower upper step induction body) initial);split;[reflexivity|];split.
  - apply (proj1 (Forall_forall _ _) (checked_contexts_bound _ _ Hcontexts) context Hcontext).
  - split.
    + eapply (IterationOwnedPrefix _ _ _ _ _ _ _ _ _ _ _ _ _ [] prefix initial);reflexivity.
    + eapply (GroupedIndexPrefix _ _ _ _ _ _ _ _ _ _ [] prefix initial);reflexivity.
Qed.

Theorem grouped_collective_reachable : forall parameters values prefix initial lower upper step induction body owner stride base launch,
  forallb pure_prefix_instruction prefix=true -> nested_leaf_regionb body=true ->
  parameter_environment parameters values initial ->
  0<stride<scalar_half (launch_index_width (settings_limits (collective_settings launch))) Index ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings launch))
    (settings_shape (collective_settings launch)) context=Returned tt -> 0<=owner context<stride) ->
  (forall context env,check_bound_launch_context (settings_limits (collective_settings launch))
    (settings_shape (collective_settings launch)) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits (collective_settings launch)))
      (PhysicalContext (settings_limits (collective_settings launch)) context) prefix initial=Returned env ->
    env lower=Some (ScalarBinding (Bits Index (owner context))) /\ env step=Some (ScalarBinding (Bits Index stride))) ->
  (forall state,reachable_collective launch state -> mapped_collective_admitted base state) ->
  grouped_collective_owned parameters values prefix initial lower upper step induction body owner stride launch ->
  forall state,reachable_collective launch state ->
    grouped_collective_owned parameters values prefix initial lower upper step induction body owner stride state.
Proof.
  intros parameters values prefix initial lower upper step induction body owner stride base launch
    Hprefix Hbody Hinitial Hstride Howners Hmapping Hadmitted Hlaunch state Hreachable.
  induction Hreachable;[exact Hlaunch|].
  eapply grouped_collective_step_preserves;[exact Hprefix|exact Hbody|exact Hinitial| | | |apply Hadmitted;exact Hreachable|
    exact IHHreachable|exact H].
  - rewrite (reachable_collective_settings _ _ Hreachable);exact Hstride.
  - rewrite (reachable_collective_settings _ _ Hreachable);exact Howners.
  - rewrite (reachable_collective_settings _ _ Hreachable);exact Hmapping.
Qed.

Theorem grouped_collective_iteration_owned : forall parameters values prefix initial lower upper step induction body owner stride state,
  grouped_collective_owned parameters values prefix initial lower upper step induction body owner stride state ->
  iteration_collective_owned parameters values prefix initial lower upper step induction body owner stride state.
Proof.
  intros parameters values prefix initial lower upper step induction body owner stride state H.
  apply Forall_forall;intros thread Hin;apply Forall_forall with (x:=thread) in H;[|exact Hin].
  destruct H as [context [control [Et [Hcontext [Hcontrol Hindices]]]]];exists context,control;auto.
Qed.
