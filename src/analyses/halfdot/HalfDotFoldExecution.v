(** * Actual ordered loop executions supply the shared dot trace.
    The trace includes source iteration indices and source-computed bindings.
    Numerical guards and error bounds are separate consumers of this trace. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured ExecutionOutcome FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution.
Import ListNotations.
Open Scope Z_scope.

Definition half_dot_source_loop_body fuel iw cfg context parent induction carry body :=
  fun iv carried memory=>bind_execution
    (bind_runtime_values parent [induction;carry] (ScalarBinding (make_bits iw Index iv)::carried))
    (fun local=>eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] body local memory).
Theorem half_dot_source_body_trace : forall body carry form fuel iw cfg context parent induction iv initial result memory final,
  describe_half_dot_body carry body=Some form ->
  half_dot_source_loop_body fuel iw cfg context parent induction carry body iv [initial] memory=Returned ([result],final) ->
  final=memory /\ exists lhs rhs,half_dot_scalar_trace iw (half_dot_suffix form) lhs rhs initial result.
Proof.
  intros body carry form fuel iw cfg context parent induction iv initial result memory final Hform E.
  unfold half_dot_source_loop_body in E;cbn [bind_runtime_values] in E.
  destruct (bind_fresh parent induction (ScalarBinding (make_bits iw Index iv))) as [first|reason| |reason|reason] eqn:Efirst;
    cbn [bind_execution] in E;try discriminate.
  destruct (bind_fresh first carry initial) as [local|reason| |reason|reason] eqn:Ecarry;
    cbn [bind_execution bind_runtime_values] in E;try discriminate.
  destruct (described_half_dot_iteration _ _ _ _ _ _ _ _ _ _ _ _ Hform (bind_fresh_lookup _ _ _ _ Ecarry) E)
    as [remaining [operands [lhs [rhs [value [Ep [Hl [Hr [Htrace [Ev Em]]]]]]]]]].
  inversion Ev;subst value;split;[exact Em|exists lhs,rhs;exact Htrace].
Qed.

Inductive half_dot_fold_trace iw tail : runtime_binding -> list (Z * (runtime_binding * runtime_binding)) -> runtime_binding -> Prop :=
  | HalfDotFoldEnd : forall initial,half_dot_fold_trace iw tail initial [] initial
  | HalfDotFoldStep : forall initial index lhs rhs next following result,
      half_dot_scalar_trace iw tail lhs rhs initial next ->
      half_dot_fold_trace iw tail next following result ->
      half_dot_fold_trace iw tail initial ((index,(lhs,rhs))::following) result.

Lemma checked_fp32_single_result : forall iw outcome values memory,
  check_runtime_region_result iw [FloatingType Binary32] outcome=Returned (values,memory) ->
  exists value,values=[value] /\ outcome=Returned ([value],memory).
Proof.
  intros iw outcome values memory H;destruct outcome as [[bindings state]|reason| |reason|reason];
    unfold check_runtime_region_result,check_typed_region_result in H;cbn [bind_execution] in H;try discriminate.
  destruct (runtime_arguments_check iw [FloatingType Binary32] bindings) eqn:Ht;[|discriminate].
  inversion H;subst values memory.
  pose proof (runtime_arguments_length _ _ _ Ht) as Hlength.
  destruct bindings as [|value [|extra rest]];cbn in Hlength;try discriminate.
  exists value;auto.
Qed.
Theorem run_runtime_for_half_dot_trace : forall fuel iw tail body iv upper step initial memory values final,
  (forall index seed result state next,
    body index [seed] state=Returned ([result],next) ->
    next=state /\ exists lhs rhs,half_dot_scalar_trace iw tail lhs rhs seed result) ->
  run_runtime_for fuel iw [FloatingType Binary32] body iv upper step [initial] memory=Returned (values,final) ->
  exists samples result,values=[result] /\ final=memory /\ half_dot_fold_trace iw tail initial samples result.
Proof.
  induction fuel as [|fuel IH];intros iw tail body iv upper step initial memory values final Hbody E;
    unfold run_runtime_for in E;cbn [run_typed_for] in E;destruct (iv<?upper) eqn:Hactive.
  - discriminate.
  - inversion E;exists [],initial;split;[reflexivity|];split;[reflexivity|constructor].
  - destruct (signed_index_rangeb iw (iv+step));[|discriminate].
    destruct (check_typed_region_result (runtime_arguments_check iw [FloatingType Binary32]) (body iv [initial] memory))
      as [[carried state]|reason| |reason|reason] eqn:Ebody;cbn [bind_execution] in E;try discriminate.
    destruct (checked_fp32_single_result _ _ _ _ Ebody) as [next [Ecarried Ereturned]];subst carried.
    destruct (Hbody _ _ _ _ _ Ereturned) as [Estate [lhs [rhs Hstep]]];subst state.
    destruct (IH _ _ _ _ _ _ _ _ _ _ Hbody E) as [samples [result [Ev [Em Htrace]]]].
    exists ((iv,(lhs,rhs))::samples),result;split;[exact Ev|];split;[exact Em|].
    econstructor;eassumption.
  - inversion E;exists [],initial;split;[reflexivity|];split;[reflexivity|constructor].
Qed.
Theorem source_ordered_half_dot_trace : forall body carry form loop_fuel body_fuel iw cfg context parent induction lower upper step initial memory values final,
  describe_half_dot_body carry body=Some form ->
  run_runtime_for loop_fuel iw [FloatingType Binary32]
    (half_dot_source_loop_body body_fuel iw cfg context parent induction carry body)
    lower upper step [initial] memory=Returned (values,final) ->
  exists samples result,values=[result] /\ final=memory /\
    half_dot_fold_trace iw (half_dot_suffix form) initial samples result.
Proof.
  intros body carry form loop_fuel body_fuel iw cfg context parent induction lower upper step initial memory values final Hform E.
  eapply run_runtime_for_half_dot_trace;[|exact E].
  intros;eapply half_dot_source_body_trace;eassumption.
Qed.
