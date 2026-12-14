(** * Arithmetic result choices on the existing collective transition machine. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding FloatingOps ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadRank Interleaving Barrier
  Trace Progress CollectiveRank.
Import ListNotations.
Open Scope Z_scope.
Definition replace_runtime_result (env:runtime_environment) id value : runtime_environment :=
  fun other=>if Nat.eqb other id then Some value else env other.
Definition replace_control_result id value control := match control with
  | ThreadRunning expected types region env continuation=>
      ThreadRunning expected types region (replace_runtime_result env id value) continuation
  | ThreadFinished=>ThreadFinished end.
Definition replace_thread_result id value thread : barrier_thread :=
  {|collective_thread:={|thread_context:=thread_context (collective_thread thread);
      thread_state:=replace_control_result id value (thread_state (collective_thread thread))|};
    collective_generation:=collective_generation thread;collective_wait:=collective_wait thread|}.
Definition replace_state_result index id value state := match nth_error (collective_threads state) index with
  | Some thread=>with_collective state (replace_collective index (replace_thread_result id value thread) (collective_threads state))
      (collective_memory state) (collective_publications state)
  | None=>state end.
Definition floating_active_instruction state index id operation operands env : Prop := exists thread expected types following continuation,
  nth_error (collective_threads state) index=Some thread /\ collective_wait thread=None /\
  thread_state (collective_thread thread)=ThreadRunning expected types
    (RegionDo (FloatingInstruction id operation operands) following) env continuation.
Definition floating_result_installed state index id result : Prop := exists thread expected types following env continuation,
  nth_error (collective_threads state) index=Some thread /\
  thread_state (collective_thread thread)=ThreadRunning expected types following env continuation /\ env id=Some result.
Inductive numerical_action : barrier_action->barrier_state->barrier_state->list machine_event->Prop :=
  | NumericalReference : forall action state next events,
      traced_action action state=Returned (next,events) -> numerical_action action state next events
  | NumericalArithmetic : forall state index id operation operands env args reference actual next,
      floating_active_instruction state index id operation operands env ->
      floating_operation_arithmetic operation=true -> lookup_bindings env operands=Returned args ->
      eval_floating_in (config_hardware (settings_memory (collective_settings state))) (launch_index_width (settings_limits (collective_settings state))) operation args=Returned reference ->
      floating_operation_outcome_in (config_hardware (settings_memory (collective_settings state))) (launch_index_width (settings_limits (collective_settings state))) operation args actual ->
      traced_action (AdvanceThread index) state=Returned (next,[]) ->
      floating_result_installed next index id reference ->
      numerical_action (AdvanceThread index) state (replace_state_result index id actual next) [].
Theorem replace_runtime_result_lookup : forall env id value,replace_runtime_result env id value id=Some value.
Proof. intros;unfold replace_runtime_result;rewrite Nat.eqb_refl;reflexivity. Qed.
Theorem replace_runtime_result_frame : forall env id value other,
  other<>id -> replace_runtime_result env id value other=env other.
Proof. intros;unfold replace_runtime_result;apply Nat.eqb_neq in H;rewrite H;reflexivity. Qed.
Theorem replace_control_result_weight : forall iw id value control,
  control_weight iw (replace_control_result id value control)=control_weight iw control.
Proof. destruct control;reflexivity. Qed.
Theorem replace_control_result_positive : forall id value control,
  control_positive (replace_control_result id value control) <-> control_positive control.
Proof. destruct control;reflexivity. Qed.
Theorem replace_thread_result_weight : forall iw id value thread,
  barrier_thread_weight iw (replace_thread_result id value thread)=barrier_thread_weight iw thread.
Proof.
  intros;unfold barrier_thread_weight;cbn -[replace_control_result];destruct (collective_wait thread);[reflexivity|apply replace_control_result_weight].
Qed.
Theorem replace_thread_result_positive : forall id value thread,
  barrier_thread_positive (replace_thread_result id value thread) <-> barrier_thread_positive thread.
Proof.
  intros;unfold barrier_thread_positive;cbn -[replace_control_result];destruct (collective_wait thread);[reflexivity|apply replace_control_result_positive].
Qed.
Lemma replace_collective_weight_equal : forall iw threads index old next,
  nth_error threads index=Some old -> barrier_thread_weight iw next=barrier_thread_weight iw old ->
  pool_weight iw (replace_collective index next threads)=pool_weight iw threads.
Proof.
  intros iw threads;induction threads as [|thread rest IH];intros [|index] old next E Hw;cbn in E;try discriminate.
  - inversion E;subst;cbn;rewrite Hw;reflexivity.
  - cbn;rewrite (IH index old next E Hw);reflexivity.
Qed.
Theorem replace_state_result_weight : forall index id value state,
  collective_weight (replace_state_result index id value state)=collective_weight state.
Proof.
  intros;unfold replace_state_result;destruct (nth_error _ _) as [thread|] eqn:E;[|reflexivity].
  unfold collective_weight;cbn;eapply replace_collective_weight_equal;[exact E|apply replace_thread_result_weight].
Qed.
Theorem replace_state_result_positive : forall index id value state,
  collective_positive state -> collective_positive (replace_state_result index id value state).
Proof.
  intros index id value state Hp;unfold replace_state_result;destruct (nth_error _ _) as [thread|] eqn:E;[|exact Hp].
  unfold collective_positive in *;cbn;apply replace_collective_positive;[exact Hp|apply replace_thread_result_positive].
  rewrite Forall_forall in Hp;apply Hp;eapply nth_error_In;exact E.
Qed.
Theorem numerical_action_rank : forall action state next events,
  collective_positive state -> numerical_action action state next events ->
  collective_positive next /\ collective_weight next<collective_weight state.
Proof.
  intros action state next events Hp H;destruct H.
  - eapply traced_action_rank;eassumption.
  - destruct (traced_action_rank _ _ _ _ Hp H4) as [Hnext Hlt].
    split;[apply replace_state_result_positive;exact Hnext|rewrite replace_state_result_weight;exact Hlt].
Qed.
Theorem numerical_action_variant_decreases : forall action state next events,
  collective_positive state -> numerical_action action state next events ->
  (collective_variant next<collective_variant state)%nat.
Proof.
  intros;destruct (numerical_action_rank _ _ _ _ H H0) as [Hp Hlt].
  unfold collective_variant;apply Z2Nat.inj_lt;[apply pool_weight_nonnegative|apply pool_weight_nonnegative|exact Hlt].
Qed.
Inductive numerical_execution : barrier_state->barrier_state->list machine_event->Prop :=
  | NumericalExecutionRefl : forall state,numerical_execution state state []
  | NumericalExecutionStep : forall state middle final action first later,
      numerical_action action state middle first -> numerical_execution middle final later ->
      numerical_execution state final (first++later).
Inductive numerical_reachable initial : barrier_state->Prop :=
  | NumericalInitial : numerical_reachable initial initial
  | NumericalReachStep : forall state next action events,numerical_reachable initial state ->
      numerical_action action state next events -> numerical_reachable initial next.
Definition numerical_enabled state := exists action next events,numerical_action action state next events.
Definition numerical_maximal initial final events := numerical_execution initial final events /\ ~numerical_enabled final.
Theorem numerical_reachable_positive : forall initial state,
  collective_positive initial -> numerical_reachable initial state -> collective_positive state.
Proof. intros initial state Hp Hr;induction Hr;[exact Hp|exact (proj1 (numerical_action_rank _ _ _ _ IHHr H))]. Qed.
Theorem numerical_execution_reachable : forall initial state final events,
  numerical_reachable initial state -> numerical_execution state final events -> numerical_reachable initial final.
Proof.
  intros initial state final events Hr H;induction H;[exact Hr|].
  apply IHnumerical_execution;eapply NumericalReachStep;eassumption.
Qed.
Theorem reference_execution_numerical : forall schedule initial final events,
  run_trace schedule initial=Returned (final,events) -> numerical_execution initial final events.
Proof.
  induction schedule as [|action rest IH];intros initial final events H;cbn [run_trace] in H.
  - inversion H;subst;constructor.
  - destruct (traced_action _ _) as [[middle first]|r| |r|r] eqn:E;cbn [bind_execution] in H;try discriminate.
    destruct (run_trace rest middle) as [[next later]|r| |r|r] eqn:Er;cbn [bind_execution] in H;try discriminate.
    inversion H;subst;eapply NumericalExecutionStep;[apply NumericalReference;exact E|apply IH;exact Er].
Qed.
Theorem finished_no_numerical_action : forall state,collective_finished state -> ~numerical_enabled state.
Proof.
  intros state Hf [action [next [events H]]];destruct H.
  - eapply collective_finished_no_action;[exact Hf|eexists;eexists;eexists;exact H].
  - eapply collective_finished_no_action;[exact Hf|eexists;eexists;eexists;exact H4].
Qed.
Definition numerical_local_safety initial := forall state,numerical_reachable initial state -> ~collective_finished state -> numerical_enabled state.
Theorem numerical_maximal_finishes : forall initial final events,
  numerical_local_safety initial -> numerical_maximal initial final events -> collective_finished final.
Proof.
  intros initial final events Hsafe [Hrun Hmax];destruct (collective_finishedb final) eqn:E;[apply collective_finishedb_spec;exact E|].
  exfalso;apply Hmax;apply Hsafe;[eapply numerical_execution_reachable;[constructor|exact Hrun]|].
  intros Hf;apply collective_finishedb_spec in Hf;congruence.
Qed.

Definition numerical_infinite initial (states:nat->barrier_state) (actions:nat->barrier_action) (events:nat->list machine_event) :=
  states O=initial /\ forall n,numerical_action (actions n) (states n) (states (S n)) (events n).
Theorem numerical_infinite_reachable : forall initial states actions events,
  numerical_infinite initial states actions events -> forall n,numerical_reachable initial (states n).
Proof.
  intros initial states actions events [Ei Hstep] n;induction n;[rewrite Ei;constructor|eapply NumericalReachStep;[exact IHn|apply Hstep]].
Qed.
Theorem numerical_positive_no_infinite_execution : forall initial states actions events,
  collective_positive initial -> ~numerical_infinite initial states actions events.
Proof.
  intros initial states actions events Hp Hrun.
  assert (Hbound : forall n,(collective_variant (states n)+n<=collective_variant initial)%nat).
  { intros n;induction n;[rewrite (proj1 Hrun);lia|].
    pose proof (numerical_reachable_positive initial (states n) Hp (numerical_infinite_reachable _ _ _ _ Hrun n)) as Hpositive.
    pose proof (numerical_action_variant_decreases _ _ _ _ Hpositive ((proj2 Hrun) n)) as Hd;lia. }
  specialize (Hbound (S (collective_variant initial)));lia.
Qed.
Theorem replace_state_result_memory : forall index id value state,
  collective_memory (replace_state_result index id value state)=collective_memory state.
Proof. intros;unfold replace_state_result;destruct (nth_error _ _);reflexivity. Qed.
Theorem replace_state_result_settings : forall index id value state,
  collective_settings (replace_state_result index id value state)=collective_settings state.
Proof. intros;unfold replace_state_result;destruct (nth_error _ _);reflexivity. Qed.
Theorem numerical_action_settings : forall action state next events,
  numerical_action action state next events -> collective_settings next=collective_settings state.
Proof.
  intros action state next events H;destruct H;[eapply traced_action_settings;exact H|].
  rewrite replace_state_result_settings;eapply traced_action_settings;exact H4.
Qed.
Theorem numerical_action_reference_memory : forall action state next events,
  numerical_action action state next events ->
  reference_trace (launch_index_width (settings_limits (collective_settings state))) (settings_memory (collective_settings state))
    (collective_memory state) events (collective_memory next).
Proof.
  intros action state next events H;destruct H;[eapply traced_action_reference_memory;exact H|].
  rewrite replace_state_result_memory;eapply traced_action_reference_memory;exact H4.
Qed.
Theorem numerical_execution_reference_memory : forall initial final events,
  numerical_execution initial final events ->
  reference_trace (launch_index_width (settings_limits (collective_settings initial))) (settings_memory (collective_settings initial))
    (collective_memory initial) events (collective_memory final).
Proof.
  intros initial final events H;induction H;[constructor|].
  rewrite (numerical_action_settings _ _ _ _ H) in IHnumerical_execution.
  eapply reference_trace_append;[eapply numerical_action_reference_memory;exact H|exact IHnumerical_execution].
Qed.
