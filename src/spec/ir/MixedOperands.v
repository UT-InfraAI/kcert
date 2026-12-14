(** * Static attributes and dynamic index SSA operands for ranked subviews *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding.
From Kcert.Spec.machine Require Import Memref.
Import ListNotations.
Open Scope string_scope.
Inductive index_operand := StaticIndex (value : Z) | DynamicIndex (identity : nat).
Definition resolve_index_operand iw (env : runtime_environment) operand : execution_outcome Z :=
  match operand with
  | StaticIndex value => Returned value
  | DynamicIndex identity => match env identity with
    | Some (ScalarBinding (Bits Index value)) =>
      if value_wfb iw (Bits Index value) then Returned value else Unsupported "noncanonical dynamic index operand"
    | _ => Unsupported "missing, poison, or nonindex dynamic operand" end end.
Fixpoint resolve_index_operands iw env operands : execution_outcome (list Z) :=
  match operands with [] => Returned [] | operand::rest =>
    bind_execution (resolve_index_operand iw env operand) (fun value =>
      bind_execution (resolve_index_operands iw env rest) (fun values => Returned (value::values))) end.
Theorem resolve_index_operands_length : forall iw env operands values,
  resolve_index_operands iw env operands=Returned values -> length values=length operands.
Proof.
  intros iw env operands. induction operands as [|operand rest IH];intros values H;cbn in H.
  - inversion H;reflexivity.
  - destruct (resolve_index_operand _ _ _) as [value|r| |r|r];cbn in H;try discriminate.
    destruct (resolve_index_operands _ _ _) as [tail|r| |r|r] eqn:E;cbn in H;try discriminate.
    inversion H;subst. cbn. rewrite (IH tail eq_refl). reflexivity.
Qed.
Theorem resolve_static_index_operands : forall iw env values,
  resolve_index_operands iw env (map StaticIndex values)=Returned values.
Proof. intros iw env values. induction values;cbn;[reflexivity|rewrite IHvalues;reflexivity]. Qed.
Theorem resolve_dynamic_index_operand : forall iw env id value,
  resolve_index_operand iw env (DynamicIndex id)=Returned value ->
  env id=Some (ScalarBinding (Bits Index value)) /\ value_well_formed iw (Bits Index value).
Proof.
  intros. cbn in H. destruct (env id) as [[binding|descriptor|floating|format floating_view]|] eqn:E;try discriminate.
  destruct binding as [ty bits|ty];try discriminate. destruct ty;try discriminate.
  change ((if value_wfb iw (Bits Index bits) then Returned bits else Unsupported "noncanonical dynamic index operand")=Returned value) in H.
  destruct (value_wfb iw (Bits Index bits)) eqn:Ev;[|discriminate]. inversion H;subst. split;[reflexivity|apply value_wfb_spec;exact Ev].
Qed.
