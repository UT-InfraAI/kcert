(** * ReLU has no arithmetic result choices in the floating execution relation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingOps StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Interleaving Barrier Trace Progress FloatingExecution SingleThread.
From Kcert.Policies.kernelbench_relu Require Import Program Model Control Collective.
Import ListNotations.

Lemma relu_numerical_action_exact : forall program storage raw state action next events,
  relu_state_invariant program storage raw state -> numerical_action action state next events ->
  traced_action action state=Returned (next,events).
Proof.
  intros program storage raw state action next events Hstate Hnumerical.
  destruct Hnumerical as [action state next events E|
    state index id operation operands env args reference actual next Hactive Harithmetic Hargs Heval Houtcome E Hinstalled];
    [exact E|].
  destruct Hstate as [Hsettings [Hcaps [Hpubs [Hmemory Hthreads]]]].
  destruct Hactive as [thread [expected [types [following [continuation [Et [Hw Ec]]]]]]].
  destruct (proj1 (Forall_forall _ _) Hthreads _ (nth_error_In _ _ Et)) as
    [block [lane [stage [Hb [Ht [Hs Ethread]]]]]];subst thread.
  cbn [single_thread collective_thread thread_state] in Ec.
  pose proof (relu_stage_control_nonarithmetic _ _ _ _ _ _ _ _ _ _ _ _ _ Ec) as Hnon.
  congruence.
Qed.
Theorem relu_numerical_execution_exact : forall program storage raw state final events,
  relu_storage_header_valid storage -> relu_raw_input_valid raw ->
  reachable_collective (relu_initial program storage raw) state -> numerical_execution state final events ->
  exists schedule,run_trace schedule state=Returned (final,events).
Proof.
  intros program storage raw state final events Hv Hr Hreachable Hrun;revert Hreachable.
  induction Hrun;intros Hreachable.
  - exists [];reflexivity.
  - pose proof (relu_numerical_action_exact _ _ _ _ _ _ _
      (relu_reachable_invariant _ _ _ _ Hv Hr Hreachable) H) as E.
    destruct (IHHrun (ReachAction _ _ _ _ _ Hreachable E)) as [schedule Erun].
    exists (action::schedule);cbn [run_trace];rewrite E;cbn [bind_execution];rewrite Erun;reflexivity.
Qed.
Theorem relu_numerical_maximal_reference : forall program storage raw final events,
  relu_storage_header_valid storage -> relu_raw_input_valid raw ->
  numerical_maximal (relu_initial program storage raw) final events ->
  exists schedule,maximal_finite_execution (relu_initial program storage raw) schedule final events.
Proof.
  intros program storage raw final events Hv Hr [Hrun Hmax].
  destruct (relu_numerical_execution_exact _ _ _ _ _ _ Hv Hr (ReachInitial _) Hrun) as [schedule Erun].
  exists schedule;split;[exact Erun|].
  intros [action [next [trace E]]];apply Hmax.
  exists action,next,trace;apply NumericalReference;exact E.
Qed.
