(** * Universal numerical coupling for the scalar FMA-and-store kernel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR FloatingMode FloatingOps FloatingResult.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep ThreadRank Interleaving Barrier Trace Ordering OperationalCommutation Progress FloatingExecution SingleThread.
From Kcert.Spec.problem Require Import FloatingObservation FloatingSource.
From Kcert.Policies.fma_scalar Require Import Model.
Import ListNotations.
Open Scope list_scope.
Definition fma_canonical_env format x y z := fma_updated (fma_environment format x y z) format (fma_reference format x y z).
Definition fma_pending format env := fma_state (ThreadRunning ReturnExit [] fma_store env FinishThread) (fma_memory format).
Definition fma_stored format env raw := fma_state (ThreadRunning ReturnExit [] fma_end env FinishThread) (fma_output format raw).
Definition fma_finished format raw := fma_state ThreadFinished (fma_output format raw).
Definition fma_result_env format env raw :=
  env 0%nat=Some (FloatingMemrefBinding format (fma_view format)) /\
  env 4%nat=Some (ScalarBinding (Bits Index 0)) /\ env 5%nat=Some (FloatingBinding (FloatBits format raw)).
Inductive fma_related format x y z : barrier_state->barrier_state->Prop :=
  | FmaInitial : fma_related format x y z (fma_initial format x y z) (fma_initial format x y z)
  | FmaPending : forall env raw,fma_result_env format env raw -> floating_result_equiv format (fma_reference format x y z) raw ->
      fma_related format x y z (fma_pending format (fma_canonical_env format x y z)) (fma_pending format env)
  | FmaStored : forall env raw,floating_result_equiv format (fma_reference format x y z) raw ->
      fma_related format x y z (fma_stored format (fma_canonical_env format x y z) (fma_reference format x y z)) (fma_stored format env raw)
  | FmaFinished : forall raw,floating_result_equiv format (fma_reference format x y z) raw ->
      fma_related format x y z (fma_finished format (fma_reference format x y z)) (fma_finished format raw).
Lemma fma_canonical_result_env : forall format x y z,
  fma_result_env format (fma_canonical_env format x y z) (fma_reference format x y z).
Proof. intros;repeat split;reflexivity. Qed.
Lemma fma_action_index : forall control memory action next events,
  traced_action action (fma_state control memory)=Returned (next,events) -> action=AdvanceThread 0.
Proof.
  intros control memory [index|index] next events E.
  - destruct (traced_advance_origin _ _ _ _ E) as [thread [after [bytes [access [Et rest]]]]].
    destruct index as [|index];[reflexivity|];cbn [fma_state single_thread_state collective_threads] in Et;destruct index;discriminate.
  - unfold traced_action,collective_action,release_block in E;cbn [fma_state single_thread_state collective_threads] in E.
    destruct index as [|index];[discriminate|destruct index;discriminate].
Qed.
Lemma fma_active_control : forall control memory index id operation operands env,
  floating_active_instruction (fma_state control memory) index id operation operands env ->
  index=0%nat /\ exists expected types following continuation,
    control=ThreadRunning expected types (RegionDo (FloatingInstruction id operation operands) following) env continuation.
Proof.
  intros control memory index id operation operands env [thread [expected [types [following [continuation [Et [Hw Ec]]]]]]].
  destruct index as [|index];cbn [fma_state single_thread_state collective_threads] in Et;[|destruct index;discriminate].
  inversion Et;subst thread;split;[reflexivity|]. exists expected,types,following,continuation;exact Ec.
Qed.
Lemma fma_running_unfinished : forall region env memory,
  ~collective_finished (fma_state (ThreadRunning ReturnExit [] region env FinishThread) memory).
Proof. intros;intros H;apply collective_finishedb_spec in H;discriminate. Qed.
Lemma fma_finished_done : forall format raw,collective_finished (fma_finished format raw).
Proof. intros;apply collective_finishedb_spec;reflexivity. Qed.
Lemma fma_related_finished : forall format x y z reference actual,
  fma_related format x y z reference actual -> (collective_finished reference <-> collective_finished actual).
Proof.
  intros format x y z reference actual Hr;destruct Hr;split;intros Hf;
    try (exfalso;eapply fma_running_unfinished;exact Hf);apply fma_finished_done.
Qed.
Lemma fma_related_output : forall format x y z reference actual,
  fma_related format x y z reference actual -> collective_finished reference ->
  floating_memory_observation LittleEndian (fma_slots format) (collective_memory reference) (collective_memory actual).
Proof.
  intros format x y z reference actual Hr Hf;destruct Hr;
    try (exfalso;eapply fma_running_unfinished;exact Hf).
  apply floating_writes_observation;exact H.
Qed.
Lemma fma_related_enabled : forall format x y z reference actual,
  fma_input_valid format x y z -> fma_related format x y z reference actual ->
  enabled_action reference -> numerical_enabled actual.
Proof.
  intros format x y z reference actual Hi Hr He;destruct Hr.
  - eexists;eexists;eexists;apply NumericalReference;apply fma_traced_compute;exact Hi.
  - destruct H as [E0 [E4 E5]].
    destruct (fma_traced_step _ _ _ _ (fma_store_step format raw env E0 E4 E5 (proj1 (proj2 H0)))) as [events E].
    eexists;eexists;eexists;apply NumericalReference;exact E.
  - destruct (fma_traced_step _ _ _ _ (fma_return_step env (fma_output format raw))) as [events E].
    eexists;eexists;eexists;apply NumericalReference;exact E.
  - exfalso;eapply collective_finished_no_action;[apply fma_finished_done|exact He].
Qed.
Lemma fma_reference_coupled_step : forall format x y z reference actual action next events,
  fma_input_valid format x y z -> fma_related format x y z reference actual ->
  traced_action action actual=Returned (next,events) ->
  exists after reference_events,traced_action action reference=Returned (after,reference_events) /\ fma_related format x y z after next.
Proof.
  intros format x y z reference actual action next events Hi Hr E;destruct Hr.
  - pose proof (fma_action_index _ _ _ _ _ E) as ->;rewrite fma_traced_compute in E by exact Hi.
    inversion E;subst next events;eexists;eexists;split;[apply fma_traced_compute;exact Hi|].
    apply FmaPending with (fma_reference format x y z);[apply fma_canonical_result_env|apply floating_result_equiv_refl;apply fma_reference_valid].
  - destruct H as [E0 [E4 E5]];pose proof (fma_action_index _ _ _ _ _ E) as ->.
    destruct (fma_traced_step _ _ _ _ (fma_store_step format raw env E0 E4 E5 (proj1 (proj2 H0)))) as [actual_events Ea].
    unfold fma_pending,fma_stored in E;rewrite Ea in E;inversion E;subst next events.
    destruct (fma_canonical_result_env format x y z) as [R0 [R4 R5]].
    destruct (fma_traced_step _ _ _ _ (fma_store_step format (fma_reference format x y z) (fma_canonical_env format x y z)
      R0 R4 R5 (fma_reference_valid format x y z))) as [reference_events Er].
    eexists;eexists;split;[exact Er|apply FmaStored;exact H0].
  - pose proof (fma_action_index _ _ _ _ _ E) as ->.
    destruct (fma_traced_step _ _ _ _ (fma_return_step env (fma_output format raw))) as [actual_events Ea].
    unfold fma_pending,fma_stored in E;rewrite Ea in E;inversion E;subst next events.
    destruct (fma_traced_step _ _ _ _ (fma_return_step (fma_canonical_env format x y z) (fma_output format (fma_reference format x y z)))) as [reference_events Er].
    eexists;eexists;split;[exact Er|apply FmaFinished;exact H].
  - exfalso;eapply collective_finished_no_action;[apply fma_finished_done|eexists;eexists;eexists;exact E].
Qed.
Lemma fma_numerical_coupled_step : forall format x y z reference actual action next events,
  fma_input_valid format x y z -> fma_related format x y z reference actual -> numerical_action action actual next events ->
  exists after reference_events,traced_action action reference=Returned (after,reference_events) /\ fma_related format x y z after next.
Proof.
  intros format x y z reference actual action next events Hv Hr Hstep.
  destruct Hstep as [action state next events E|state index id operation operands local args value actual next Ha Har Ea Ev Ho Et Hi].
  - eapply fma_reference_coupled_step;eassumption.
  - destruct Hr as [|env raw Henv Hraw|env raw Hraw|raw Hraw].
    + destruct (fma_active_control _ _ _ _ _ _ _ Ha) as [Eindex [expected [types [following [continuation Ec]]]]].
      inversion Ec;subst index id operation operands local expected types following continuation.
      change (Returned [FloatingBinding (FloatBits format x);FloatingBinding (FloatBits format y);FloatingBinding (FloatBits format z)]=Returned args) in Ea;inversion Ea;subst args.
      change (eval_floating Index64 (FloatFMA format NearestEven)
        [FloatingBinding (FloatBits format x);FloatingBinding (FloatBits format y);FloatingBinding (FloatBits format z)]=Returned value) in Ev.
      pose proof (fma_eval format x y z Hv) as Ef.
      rewrite Ef in Ev;inversion Ev;subst value.
      destruct Ho as [canonical [Ecanonical Hchoice]].
      change (eval_floating Index64 (FloatFMA format NearestEven)
        [FloatingBinding (FloatBits format x);FloatingBinding (FloatBits format y);FloatingBinding (FloatBits format z)]=Returned canonical) in Ecanonical.
      rewrite Ef in Ecanonical;inversion Ecanonical;subst canonical.
      destruct actual as [scalar|view|[actual_format actual_raw|actual_format]|actual_format view];
        cbn [floating_operation_arithmetic floating_binding_result] in Hchoice;try discriminate.
      destruct Hchoice as [Eformat Hraw];subst actual_format.
      rewrite fma_traced_compute in Et by exact Hv;inversion Et;subst next.
      eexists;eexists;split;[apply fma_traced_compute;exact Hv|].
      apply FmaPending with actual_raw;[repeat split;reflexivity|exact Hraw].
    + destruct (fma_active_control _ _ _ _ _ _ _ Ha) as [_ [expected [types [following [continuation Ec]]]]];discriminate.
    + destruct (fma_active_control _ _ _ _ _ _ _ Ha) as [_ [expected [types [following [continuation Ec]]]]];discriminate.
    + destruct (fma_active_control _ _ _ _ _ _ _ Ha) as [_ [expected [types [following [continuation Ec]]]]];discriminate.
Qed.
Definition fma_source_coupling format x y z (Hv:fma_input_valid format x y z)
  : numerical_source_coupling (fma_initial format x y z) LittleEndian (fma_slots format) collective_memory (fma_related format x y z) :=
  {|numerical_coupling_initial:=FmaInitial format x y z;
    numerical_coupling_step:=fun reference actual action next events Hr Hstep=>
      fma_numerical_coupled_step format x y z reference actual action next events Hv Hr Hstep;
    numerical_coupling_finished:=fma_related_finished format x y z;
    numerical_coupling_enabled:=fun reference actual Hr He=>fma_related_enabled format x y z reference actual Hv Hr He;
    numerical_coupling_output:=fma_related_output format x y z|}.
From Kcert.Spec.machine Require Import OperationalConfluence PhaseAdmission.
Theorem fma_all_numerical_results : forall format x y z final events,
  fma_input_valid format x y z -> numerical_maximal (fma_initial format x y z) final events ->
  collective_finished final /\ floating_memory_observation LittleEndian (fma_slots format)
    (fma_output format (fma_reference format x y z)) (collective_memory final).
Proof.
  intros format x y z final events Hv Hmax.
  pose (coupling:=fma_source_coupling format x y z Hv).
  pose (certificate:=fma_source_certificate format x y z Hv).
  pose proof (numerical_maximal_finishes _ _ _ (numerical_coupling_local_safety _ _ _ _ _ coupling
    (operational_progress_certificate _ (phase_operational _ certificate))) Hmax) as Hfinished.
  split;[exact Hfinished|].
  destruct (numerical_reachable_simulation _ _ _ _ _ coupling final
    (numerical_execution_reachable _ _ _ _ (NumericalInitial _) (proj1 Hmax))) as [reference [Hreference Hrelated]].
  destruct Hrelated;try (exfalso;eapply fma_running_unfinished;exact Hfinished).
  apply floating_writes_observation;exact H.
Qed.
Theorem fma_numerical_no_infinite : forall format x y z states actions events,
  ~numerical_infinite (fma_initial format x y z) states actions events.
Proof.
  intros;apply numerical_positive_no_infinite_execution;constructor;[apply initial_thread_positive|constructor].
Qed.
Definition fma_chosen_env format x y z raw := replace_runtime_result (fma_canonical_env format x y z) 5 (FloatingBinding (FloatBits format raw)).
Theorem fma_allowed_first_result : forall format x y z raw,
  fma_input_valid format x y z -> floating_result_equiv format (fma_reference format x y z) raw ->
  numerical_action (AdvanceThread 0) (fma_initial format x y z) (fma_pending format (fma_chosen_env format x y z raw)) [].
Proof.
  intros format x y z raw Hv Hr.
  eapply NumericalArithmetic with (state:=fma_initial format x y z) (index:=0%nat) (id:=5%nat)
    (actual:=FloatingBinding (FloatBits format raw)) (next:=fma_pending format (fma_canonical_env format x y z))
    (operation:=FloatFMA format NearestEven) (operands:=[1%nat;2%nat;3%nat])
    (env:=fma_environment format x y z)
    (args:=[FloatingBinding (FloatBits format x);FloatingBinding (FloatBits format y);FloatingBinding (FloatBits format z)])
    (reference:=FloatingBinding (FloatBits format (fma_reference format x y z))).
  - eexists;eexists;eexists;eexists;eexists;repeat split;reflexivity.
  - reflexivity.
  - reflexivity.
  - apply fma_eval;exact Hv.
  - exists (FloatingBinding (FloatBits format (fma_reference format x y z)));split;[apply fma_eval;exact Hv|].
    split;[reflexivity|exact Hr].
  - apply fma_traced_compute;exact Hv.
  - eexists;eexists;eexists;eexists;eexists;eexists;repeat split;reflexivity.
Qed.
Theorem fma_permitted_result_execution : forall format x y z raw,
  fma_input_valid format x y z -> floating_result_equiv format (fma_reference format x y z) raw ->
  exists events,numerical_maximal (fma_initial format x y z) (fma_finished format raw) events.
Proof.
  intros format x y z raw Hv Hr.
  destruct (fma_traced_step _ _ _ _ (fma_store_step format raw (fma_chosen_env format x y z raw)
    eq_refl eq_refl eq_refl (proj1 (proj2 Hr)))) as [stored Es].
  destruct (fma_traced_step _ _ _ _ (fma_return_step (fma_chosen_env format x y z raw) (fma_output format raw))) as [returned Er].
  exists (stored++returned);split.
  - eapply NumericalExecutionStep with (first:=[]);[apply fma_allowed_first_result;[exact Hv|exact Hr]|].
    eapply NumericalExecutionStep;[apply NumericalReference;exact Es|].
    replace returned with (returned++[]) by (rewrite app_nil_r;reflexivity).
    eapply NumericalExecutionStep;[apply NumericalReference;exact Er|constructor].
  - apply finished_no_numerical_action;apply fma_finished_done.
Qed.
Lemma fma_single_owner_action : forall control memory action next events,
  traced_action action (fma_state control memory)=Returned (next,events) ->
  single_owner_trace (physical_access_context fma_context) events.
Proof.
  intros control memory action next events E;pose proof (fma_action_index _ _ _ _ _ E) as ->.
  destruct (traced_advance_origin _ _ _ _ E) as [thread [after [after_memory [observation [Et [Es [Eo [En Ee]]]]]]]].
  cbn [fma_state single_thread_state collective_threads] in Et;inversion Et;subst thread.
  rewrite Ee;destruct observation as [access|];constructor;[|constructor].
  exact (proj2 (thread_access_valid _ _ _ _ _ _ Eo)).
Qed.
Lemma fma_numerical_single_owner : forall format x y z reference actual action next events,
  fma_related format x y z reference actual -> numerical_action action actual next events ->
  single_owner_trace (physical_access_context fma_context) events.
Proof.
  intros format x y z reference actual action next events Hr Hstep;destruct Hstep.
  - destruct Hr;eapply fma_single_owner_action;exact H.
  - constructor.
Qed.
Lemma fma_execution_single_owner : forall format x y z reference actual final events,
  fma_input_valid format x y z -> fma_related format x y z reference actual -> numerical_execution actual final events ->
  single_owner_trace (physical_access_context fma_context) events.
Proof.
  intros format x y z reference actual final events Hv Hr Hrun;revert reference Hr;induction Hrun;intros reference Hr;[constructor|].
  destruct (fma_numerical_coupled_step _ _ _ _ _ _ _ _ _ Hv Hr H) as [after [reference_events [Er Hafter]]].
  apply Forall_app;split.
  - exact (fma_numerical_single_owner format x y z reference state action middle first Hr H).
  - apply IHHrun with after;exact Hafter.
Qed.
Theorem fma_numerical_trace_order : forall format x y z final events,
  fma_input_valid format x y z -> numerical_execution (fma_initial format x y z) final events -> phase_ordered_trace events.
Proof.
  intros;apply single_owner_phase_order with (physical_access_context fma_context).
  eapply fma_execution_single_owner;[exact H|apply FmaInitial|exact H0].
Qed.
