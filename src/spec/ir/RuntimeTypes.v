(** * Shared runtime type checks for integer, floating-point, and ranked memref carried bindings *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding.
From Kcert.Spec.machine Require Import Memref TypedStorage TypedMemref.
Import ListNotations.
Definition runtime_binding_check iw ty binding := match ty,binding with
  | ScalarType scalar,ScalarBinding value => scalar_type_eqb (value_type value) scalar && value_wfb iw value
  | MemrefType constraints,MemrefBinding descriptor =>
    match eval_memref_cast iw descriptor constraints with Returned _ => true | _ => false end
  | FloatingType format,FloatingBinding value =>
      floating_format_eqb (floating_value_format value) format && floating_value_validb value
  | FloatingMemrefType format constraints,FloatingMemrefBinding actual descriptor =>
      floating_format_eqb actual format && typed_view_check
        {|typed_view_kind:=FloatingStorage format;typed_view_layout:=descriptor|} &&
      match eval_memref_cast iw descriptor constraints with Returned _=>true | _=>false end
  | _,_ => false end.
Fixpoint runtime_arguments_check iw types bindings := match types,bindings with
  | [],[] => true | ty::rest,binding::values => runtime_binding_check iw ty binding && runtime_arguments_check iw rest values
  | _,_ => false end.
Definition runtime_arguments_valid iw types bindings := Forall2 (fun ty binding => runtime_binding_check iw ty binding=true) types bindings.
Theorem runtime_arguments_check_spec : forall iw types bindings,
  runtime_arguments_check iw types bindings=true <-> runtime_arguments_valid iw types bindings.
Proof.
  intros iw types. induction types as [|ty rest IH];intros [|binding values];cbn;unfold runtime_arguments_valid in *.
  - split;[constructor|reflexivity].
  - split;[discriminate|intros H;inversion H].
  - split;[discriminate|intros H;inversion H].
  - rewrite Bool.andb_true_iff,IH. split;[intros [Hb Hrest];constructor;assumption|intros H;inversion H;subst;auto].
Qed.

Theorem runtime_floating_binding_spec : forall iw format value,
  runtime_binding_check iw (FloatingType format) (FloatingBinding value) = true <->
  floating_value_format value = format /\ floating_value_valid value.
Proof.
  intros; cbn. rewrite Bool.andb_true_iff, floating_format_eqb_spec, floating_value_validb_spec. tauto.
Qed.
Theorem runtime_floating_integer_distinct : forall iw format value ty integer,
  runtime_binding_check iw (ScalarType ty) (FloatingBinding value) = false /\
  runtime_binding_check iw (FloatingType format) (ScalarBinding integer) = false.
Proof. intros; split; reflexivity. Qed.
Theorem runtime_arguments_length : forall iw types bindings,
  runtime_arguments_check iw types bindings=true -> length types=length bindings.
Proof. intros. apply runtime_arguments_check_spec in H. eapply Forall2_length;exact H. Qed.
Theorem scalar_runtime_arguments_compatibility : forall iw types values,
  runtime_arguments_check iw (map ScalarType types) (map ScalarBinding values)=scalar_arguments_check iw types values.
Proof.
  intros iw types. induction types as [|ty rest IH];intros [|value values];cbn;try reflexivity.
  rewrite IH. reflexivity.
Qed.
Theorem runtime_memref_type_keeps_descriptor : forall iw constraints descriptor,
  runtime_binding_check iw (MemrefType constraints) (MemrefBinding descriptor)=true ->
  eval_memref_cast iw descriptor constraints=Returned descriptor.
Proof.
  intros. cbn in H. destruct (eval_memref_cast _ _ _) as [next|r| |r|r] eqn:E;try discriminate.
  pose proof (memref_cast_keeps_descriptor _ _ _ _ E) as Eq. subst next. reflexivity.
Qed.
Theorem runtime_floating_memref_binding_spec : forall iw format constraints actual descriptor,
  runtime_binding_check iw (FloatingMemrefType format constraints) (FloatingMemrefBinding actual descriptor)=true <->
  actual=format /\ typed_view_valid {|typed_view_kind:=FloatingStorage actual;typed_view_layout:=descriptor|} /\
  eval_memref_cast iw descriptor constraints=Returned descriptor.
Proof.
  intros;cbn [runtime_binding_check];rewrite !Bool.andb_true_iff,floating_format_eqb_spec,typed_view_check_spec.
  destruct (eval_memref_cast _ _ _) as [result|r| |r|r] eqn:E;cbn;
    try (split;[intros [[_ _] H];discriminate|intros [_ [_ H]];discriminate]).
  pose proof (memref_cast_keeps_descriptor _ _ _ _ E) as ->.
  split.
  - intros [[-> Hv] _];auto.
  - intros [-> [Hv _]];auto.
Qed.
