(** * Actual unit-step loop execution determines dot-product coverage.
    The source trace retains every iteration index in order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured ExecutionOutcome FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution.
Import ListNotations.
Open Scope Z_scope.

Fixpoint half_dot_iteration_indices lower count : list Z :=
  match count with
  | O=>[]
  | S following=>lower::half_dot_iteration_indices (lower+1) following
  end.

Lemma half_dot_iteration_indices_length : forall count lower,
  length (half_dot_iteration_indices lower count)=count.
Proof. induction count;intros;cbn;[reflexivity|rewrite IHcount;reflexivity]. Qed.

Lemma half_dot_iteration_indices_bounds : forall count lower index,
  In index (half_dot_iteration_indices lower count) ->
  lower<=index<lower+Z.of_nat count.
Proof.
  induction count as [|count IH];intros lower index H;cbn in H;[contradiction|].
  rewrite Nat2Z.inj_succ.
  destruct H as [->|H];[lia|].
  specialize (IH (lower+1) index H);lia.
Qed.

Lemma half_dot_iteration_indices_unique : forall count lower,
  NoDup (half_dot_iteration_indices lower count).
Proof.
  induction count as [|count IH];intros lower;cbn;constructor.
  - intro H;pose proof (half_dot_iteration_indices_bounds count (lower+1) lower H);lia.
  - apply IH.
Qed.

Lemma half_dot_active_count : forall lower upper,
  lower<upper ->
  Z.to_nat (upper-lower)=S (Z.to_nat (upper-(lower+1))).
Proof.
  intros lower upper H.
  replace (upper-lower) with (Z.succ (upper-(lower+1))) by lia.
  apply Z2Nat.inj_succ;lia.
Qed.

Lemma half_dot_inactive_count : forall lower upper,
  upper<=lower -> Z.to_nat (upper-lower)=0%nat.
Proof. intros lower upper H;destruct (upper-lower) eqn:E;try reflexivity;lia. Qed.

Theorem run_runtime_for_half_dot_coverage : forall fuel iw tail body lower upper initial memory values final,
  (forall index seed result state next,
    body index [seed] state=Returned ([result],next) ->
    next=state /\ exists lhs rhs,half_dot_scalar_trace iw tail lhs rhs seed result) ->
  run_runtime_for fuel iw [FloatingType Binary32] body lower upper 1 [initial] memory=Returned (values,final) ->
  exists samples result,values=[result] /\ final=memory /\
    half_dot_fold_trace iw tail initial samples result /\
    map fst samples=half_dot_iteration_indices lower (Z.to_nat (upper-lower)).
Proof.
  induction fuel as [|fuel IH];intros iw tail body lower upper initial memory values final Hbody E;
    unfold run_runtime_for in E;cbn [run_typed_for] in E;destruct (lower<?upper) eqn:Hactive.
  - discriminate.
  - apply Z.ltb_ge in Hactive.
    rewrite (half_dot_inactive_count lower upper Hactive).
    inversion E;exists [],initial;repeat split;try reflexivity;constructor.
  - destruct (signed_index_rangeb iw (lower+1));[|discriminate].
    destruct (check_typed_region_result (runtime_arguments_check iw [FloatingType Binary32]) (body lower [initial] memory))
      as [[carried state]|reason| |reason|reason] eqn:Ebody;cbn [bind_execution] in E;try discriminate.
    destruct (checked_fp32_single_result _ _ _ _ Ebody) as [next [Ecarried Ereturned]];subst carried.
    destruct (Hbody _ _ _ _ _ Ereturned) as [Estate [lhs [rhs Hstep]]];subst state.
    destruct (IH _ _ _ _ _ _ _ _ _ Hbody E) as [samples [result [Ev [Em [Htrace Hindices]]]]].
    exists ((lower,(lhs,rhs))::samples),result;split;[exact Ev|];split;[exact Em|];split.
    + econstructor;eassumption.
    + apply Z.ltb_lt in Hactive.
      rewrite (half_dot_active_count lower upper Hactive);cbn;rewrite Hindices;reflexivity.
  - apply Z.ltb_ge in Hactive.
    rewrite (half_dot_inactive_count lower upper Hactive).
    inversion E;exists [],initial;repeat split;try reflexivity;constructor.
Qed.

Theorem source_ordered_half_dot_coverage : forall body carry form loop_fuel body_fuel iw cfg context parent induction lower upper initial memory values final,
  describe_half_dot_body carry body=Some form ->
  run_runtime_for loop_fuel iw [FloatingType Binary32]
    (half_dot_source_loop_body body_fuel iw cfg context parent induction carry body)
    lower upper 1 [initial] memory=Returned (values,final) ->
  exists samples result,values=[result] /\ final=memory /\
    half_dot_fold_trace iw (half_dot_suffix form) initial samples result /\
    map fst samples=half_dot_iteration_indices lower (Z.to_nat (upper-lower)).
Proof.
  intros body carry form loop_fuel body_fuel iw cfg context parent induction lower upper initial memory values final Hform E.
  eapply run_runtime_for_half_dot_coverage;[|exact E].
  intros;eapply half_dot_source_body_trace;eassumption.
Qed.

Theorem half_dot_coverage_count : forall (samples:list (Z*(runtime_binding*runtime_binding))) lower upper,
  map fst samples=half_dot_iteration_indices lower (Z.to_nat (upper-lower)) ->
  length samples=Z.to_nat (upper-lower).
Proof.
  intros samples lower upper H.
  pose proof (f_equal (@length Z) H) as Hlength.
  rewrite length_map,half_dot_iteration_indices_length in Hlength;exact Hlength.
Qed.
