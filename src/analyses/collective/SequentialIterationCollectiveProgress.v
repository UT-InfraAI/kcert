(** * Collective body facts for consecutive flat loops.
    Existing mapped admission supplies fixed views and local safety.
    The pass supplies internal initialization and preservation proofs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews Trace Progress SingleThread OperationalCommutation BlockCommutation PhaseAdmission.
From Kcert.Analyses Require Import execution.IterationControl prefix.PurePrefix base.LaunchInitialization admission.MappedCollectiveAdmission execution.SequentialIterationControl collective.SequentialIterationProgress.
Import ListNotations.
Open Scope Z_scope.

Record sequential_collective_progress_conditions settings prefix initial
    (loops:launch_context->list sequential_iteration_loop) stride (P:launch_context->sequential_body_predicate) : Prop := {
  sequential_progress_conditions_prefix:forallb pure_prefix_instruction prefix=true;
  sequential_progress_conditions_initial:forall context,
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    sequential_progress_initializes (launch_index_width (settings_limits settings))
      (PhysicalContext (settings_limits settings) context) prefix initial (loops context) stride (P context);
  sequential_progress_conditions_stride:0<stride<scalar_half (launch_index_width (settings_limits settings)) Index;
  sequential_progress_conditions_bounds:forall context,
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    sequential_loop_bounds (launch_index_width (settings_limits settings)) (loops context);
  sequential_progress_conditions_headers:forall context parent,
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      prefix initial=Returned parent ->
    sequential_loop_headers (launch_index_width (settings_limits settings)) stride (loops context) parent;
  sequential_progress_conditions_bodies:forall context,
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    forall loop,In loop (loops context) -> primitive_iteration_region (sequential_loop_body loop);
  sequential_progress_conditions_preserve:forall context,
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    sequential_progress_preserved (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context) (loops context) (P context)
}.

Definition sequential_participant_progress settings prefix initial loops stride P thread :=
  exists context control,thread=single_thread context control /\
    check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt /\
    sequential_iteration_progress (launch_index_width (settings_limits settings))
      (PhysicalContext (settings_limits settings) context) prefix initial (loops context) stride (P context) control.
Definition sequential_collective_progress prefix initial loops stride P state :=
  Forall (sequential_participant_progress (collective_settings state) prefix initial loops stride P)
    (collective_threads state).

Theorem sequential_collective_progress_initial : forall settings capabilities contexts body initial memory prefix loops stride P,
  Forall (fun context=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt) contexts ->
  (forall context,In context contexts -> body=sequential_prefix_region prefix (loops context)) ->
  sequential_collective_progress prefix initial loops stride P
    (initial_launch_state settings capabilities contexts body initial memory).
Proof.
  intros settings capabilities contexts body initial memory prefix loops stride P Hcontexts Hbody.
  unfold sequential_collective_progress;cbn [initial_launch_state collective_settings collective_threads].
  unfold initial_launch_threads;apply Forall_map;apply (proj2 (Forall_forall _ _));intros context Hin.
  exists context,(initial_thread_control body initial);split;[reflexivity|];split.
  - apply (proj1 (Forall_forall _ _) Hcontexts);exact Hin.
  - unfold initial_thread_control;rewrite (Hbody context Hin);apply sequential_iteration_progress_initial.
Qed.

Theorem sequential_collective_progress_step_preserves : forall prefix initial loops stride P base state action next events,
  sequential_collective_progress_conditions (collective_settings state) prefix initial loops stride P ->
  mapped_collective_admitted base state ->
  sequential_collective_progress prefix initial loops stride P state ->
  traced_action action state=Returned (next,events) ->
  sequential_collective_progress prefix initial loops stride P next.
Proof.
  intros prefix initial loops stride P base state [index|index] next events
    [Hprefix Hinitial Hstride Hbounds Hheaders Hbodies Hpreserve] [Hmemory Hadmitted] Howned E.
  - destruct (traced_advance_origin _ _ _ _ E)
      as [thread [after [memory [observation [Et [Estep [Eaccess [En Ee]]]]]]]].
    assert (Ho:sequential_participant_progress (collective_settings state) prefix initial loops stride P thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    assert (Ha:mapped_participant_admitted (collective_settings state) base thread).
    { apply (proj1 (Forall_forall _ _) Hadmitted);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread [Hcontext Hcontrol]]]].
    destruct Ha as [actual [old [Eactual [Hactual [Hold Hviews]]]]].
    rewrite Ethread in Eactual;inversion Eactual;subst actual old thread.
    rewrite (fixed_views_collective_step descriptor_injective _ _ _ _ _ Hcontext Hviews) in Estep.
    destruct (step_thread _ _ _ _ _) as [[active final]|r| |r|r] eqn:Ethreadstep;
      cbn [bind_execution] in Estep;try discriminate;inversion Estep;subst after memory.
    subst next;unfold sequential_collective_progress;cbn [with_collective collective_settings collective_threads].
    apply replace_collective_Forall;[exact Howned|].
    exists context,active;split;[reflexivity|];split;[exact Hcontext|].
    eapply sequential_iteration_progress_step_preserves;
      [eapply bound_context_execution;exact Hcontext|exact Hprefix|apply Hinitial;exact Hcontext|exact Hstride|
        apply Hbounds;exact Hcontext| |apply Hbodies;exact Hcontext|apply Hpreserve;exact Hcontext|exact Hcontrol|exact Ethreadstep].
    intros parent Eparent;apply (Hheaders context parent Hcontext Eparent).
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ewait Hrest]]]].
    assert (Ho:sequential_participant_progress (collective_settings state) prefix initial loops stride P thread).
    { apply (proj1 (Forall_forall _ _) Howned);eapply nth_error_In;exact Et. }
    destruct Ho as [context [control [Ethread Hrest_thread]]];subst thread;discriminate.
Qed.

Theorem sequential_collective_progress_reachable : forall prefix initial loops stride P base start state,
  sequential_collective_progress_conditions (collective_settings start) prefix initial loops stride P ->
  mapped_collective_admitted base start -> sequential_collective_progress prefix initial loops stride P start ->
  reachable_collective start state -> sequential_collective_progress prefix initial loops stride P state.
Proof.
  intros prefix initial loops stride P base start state Hconditions Hadmitted Howned Hreach.
  assert (Hboth:sequential_collective_progress prefix initial loops stride P state /\
    sequential_collective_progress_conditions (collective_settings state) prefix initial loops stride P).
  { induction Hreach as [|before next action events Hreachable IH Eaction].
    - split;assumption.
    - destruct IH as [Hprevious Hcurrent];split.
      + eapply sequential_collective_progress_step_preserves;
          [exact Hcurrent|eapply mapped_collective_reachable;[exact Hadmitted|exact Hreachable]|exact Hprevious|exact Eaction].
      + rewrite (traced_action_settings _ _ _ _ Eaction);exact Hcurrent. }
  exact (proj1 Hboth).
Qed.
