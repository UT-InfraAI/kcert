(** * Collective ownership for consecutive flat loops.
    Existing mapped admission supplies fixed views and local safety.
    This module transports control ownership, not memory independence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews Trace Progress SingleThread OperationalCommutation BlockCommutation PhaseAdmission.
From Kcert.Analyses Require Import execution.IterationControl prefix.PurePrefix admission.MappedCollectiveAdmission execution.SequentialIterationControl collective.SequentialIterationProgress.
Import ListNotations.
Open Scope Z_scope.

Record sequential_collective_conditions settings parameters values prefix initial
    (loops:launch_context->list sequential_iteration_loop) stride : Prop := {
  sequential_conditions_prefix:forallb pure_prefix_instruction prefix=true;
  sequential_conditions_initial:parameter_environment parameters values initial;
  sequential_conditions_stride:0<stride<scalar_half (launch_index_width (settings_limits settings)) Index;
  sequential_conditions_bounds:forall context,
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    sequential_loop_bounds (launch_index_width (settings_limits settings)) (loops context);
  sequential_conditions_headers:forall context parent,
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      prefix initial=Returned parent ->
    sequential_loop_headers (launch_index_width (settings_limits settings)) stride (loops context) parent;
  sequential_conditions_bodies:forall context,
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    forall loop,In loop (loops context) -> primitive_iteration_region (sequential_loop_body loop);
  sequential_conditions_preserve:forall context,
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    sequential_body_bindings_preserved (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) (loops context)
}.

Definition sequential_participant_owned settings parameters values prefix initial loops stride thread :=
  exists context control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    sequential_iteration_control_owned (launch_index_width (settings_limits settings))
      (PhysicalContext (settings_limits settings) context) parameters values prefix initial (loops context) stride control.
Definition sequential_collective_owned parameters values prefix initial loops stride state :=
  Forall (sequential_participant_owned (collective_settings state) parameters values prefix initial loops stride)
    (collective_threads state).

Theorem sequential_collective_step_preserves : forall parameters values prefix initial loops stride base state action next events,
  sequential_collective_conditions (collective_settings state) parameters values prefix initial loops stride ->
  mapped_collective_admitted base state ->
  sequential_collective_owned parameters values prefix initial loops stride state ->
  traced_action action state=Returned (next,events) ->
  sequential_collective_owned parameters values prefix initial loops stride next.
Proof.
  intros parameters values prefix initial loops stride base state [index|index] next events
    [Hprefix Hinitial Hstride Hbounds Hheaders Hbodies Hpreserve] [Hmemory Hadmitted] Howned E.
  - destruct (traced_advance_origin _ _ _ _ E)
      as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
    assert (Ho:sequential_participant_owned (collective_settings state) parameters values prefix initial loops stride thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    assert (Ha:mapped_participant_admitted (collective_settings state) base thread).
    { apply (proj1 (Forall_forall _ _) Hadmitted);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread [Hcontext Hcontrol]]]].
    destruct Ha as [actual [old [Eactual [Hactual [Hold Hviews]]]]].
    rewrite Ethread in Eactual;inversion Eactual;subst actual old thread.
    rewrite (fixed_views_collective_step descriptor_injective _ _ _ _ _ Hcontext Hviews) in Estep.
    destruct (step_thread _ _ _ _ _) as [[active final]|r| |r|r] eqn:Ethreadstep;
      cbn [bind_execution] in Estep;try discriminate;inversion Estep;subst after memory.
    subst next;unfold sequential_collective_owned;cbn [with_collective collective_settings collective_threads].
    apply replace_collective_Forall;[exact Howned|].
    exists context,active;split;[reflexivity|];split;[exact Hcontext|].
    eapply sequential_iteration_control_step_preserves;
      [eapply bound_context_execution;exact Hcontext|exact Hprefix|exact Hinitial|exact Hstride|
        apply Hbounds;exact Hcontext| |apply Hbodies;exact Hcontext|apply Hpreserve;exact Hcontext|exact Hcontrol|exact Ethreadstep].
    intros parent Eparent;apply (Hheaders context parent Hcontext Eparent).
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ewait Hrest]]]].
    assert (Ho:sequential_participant_owned (collective_settings state) parameters values prefix initial loops stride thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread Hrest_thread]]];subst thread;discriminate.
Qed.

Theorem sequential_collective_reachable : forall parameters values prefix initial loops stride base start state,
  sequential_collective_conditions (collective_settings start) parameters values prefix initial loops stride ->
  mapped_collective_admitted base start -> sequential_collective_owned parameters values prefix initial loops stride start ->
  reachable_collective start state -> sequential_collective_owned parameters values prefix initial loops stride state.
Proof.
  intros parameters values prefix initial loops stride base start state Hconditions Hadmitted Howned Hreach.
  assert (Hboth:sequential_collective_owned parameters values prefix initial loops stride state /\
    sequential_collective_conditions (collective_settings state) parameters values prefix initial loops stride).
  { induction Hreach as [|before next action events Hreachable IH Eaction].
    - split;assumption.
    - destruct IH as [Hprevious Hcurrent];split.
      + eapply sequential_collective_step_preserves;
          [exact Hcurrent|eapply mapped_collective_reachable;[exact Hadmitted|exact Hreachable]|exact Hprevious|exact Eaction].
      + rewrite (traced_action_settings _ _ _ _ Eaction);exact Hcurrent. }
  exact (proj1 Hboth).
Qed.
