(** * Total exact floating-point transport instructions.
    This admission fragment excludes arithmetic and conversions. Comparison
    returns a defined predicate; selection preserves the selected raw bits. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingOps FloatingConversions FloatingBitcast.
Import ListNotations.
Open Scope Z_scope.

Definition defined_runtime_value iw ty binding : Prop := match ty,binding with
  | ScalarType scalar,ScalarBinding (Bits actual bits)=>actual=scalar /\ value_well_formed iw (Bits actual bits)
  | FloatingType format,FloatingBinding (FloatBits actual raw)=>actual=format /\ floating_raw_valid actual raw
  | _,_=>False end.
Lemma defined_runtime_value_checked : forall iw ty binding,
  defined_runtime_value iw ty binding -> runtime_binding_check iw ty binding=true.
Proof.
  intros iw [scalar|view|format|format view] [value|descriptor|floating|actual descriptor] H;
    try destruct value;try destruct floating;cbn in H;try contradiction;
    destruct H as [-> H];cbn [runtime_binding_check value_type floating_value_format floating_value_validb];
    apply Bool.andb_true_iff;split.
  - apply scalar_type_eqb_spec;reflexivity.
  - apply value_wfb_spec;exact H.
  - apply floating_format_eqb_spec;reflexivity.
  - apply floating_raw_validb_spec;exact H.
Qed.
Lemma defined_runtime_arguments_checked : forall iw types values,
  Forall2 (defined_runtime_value iw) types values -> runtime_arguments_check iw types values=true.
Proof. intros iw types values H;induction H;cbn;[reflexivity|rewrite (defined_runtime_value_checked _ _ _ H),IHForall2;reflexivity]. Qed.
Definition floating_transport_total_check operation := match operation with
  | FloatConstant format raw=>floating_raw_validb format raw
  | FloatCompare _ _ | FloatSelect _ | FloatBitcast _ _=>true
  | _=>false end.
Theorem floating_transport_total : forall iw operation args,
  floating_transport_total_check operation=true ->
  Forall2 (defined_runtime_value iw) (floating_operation_operands operation) args ->
  exists value,eval_floating iw operation args=Returned value /\
    defined_runtime_value iw (floating_operation_result operation) value.
Proof.
  intros iw operation args Hcheck Hargs.
  pose proof (defined_runtime_arguments_checked _ _ _ Hargs) as Hchecked.
  assert (Hop:floating_operation_check operation=true).
  { destruct operation;cbn in Hcheck|-*;try discriminate;assumption || reflexivity. }
  destruct operation;cbn in Hcheck;try discriminate.
  - inversion Hargs;subst args.
    exists (FloatingBinding (FloatBits format raw));split.
    + apply eval_floating_checked_payload;try assumption;try reflexivity.
      apply defined_runtime_value_checked;split;[reflexivity|apply floating_raw_validb_spec;exact Hcheck].
    + split;[reflexivity|apply floating_raw_validb_spec;exact Hcheck].
  - inversion Hargs as [|? first ? rest Hfirst Hrest];subst.
    inversion Hrest as [|? second ? tail Hsecond Htail];subst;inversion Htail;subst.
    destruct first as [integer|view|[actual x|actual]|actual view];cbn in Hfirst;try contradiction.
    destruct second as [integer|view|[other y|other]|other view];cbn in Hsecond;try contradiction.
    destruct Hfirst as [-> Hx],Hsecond as [-> Hy].
    destruct (floating_compute_compare_total format predicate x y Hx Hy) as [result Ecompare].
    exists (ScalarBinding (make_bits iw (Integer W1) (if result then 1 else 0)));split.
    + apply eval_floating_checked_payload;try assumption.
      * cbn [eval_floating_payload];rewrite Ecompare;reflexivity.
      * apply defined_runtime_value_checked;split;[reflexivity|apply make_bits_well_formed].
    + split;[reflexivity|apply make_bits_well_formed].
  - inversion Hargs as [|? condition ? rest Hcondition Hrest];subst.
    inversion Hrest as [|? yes ? tail Hyes Htail];subst.
    inversion Htail as [|? no ? empty Hno Hempty];subst;inversion Hempty;subst.
    destruct condition as [[actual bits|actual]|view|floating|actual view];cbn in Hcondition;try contradiction.
    destruct Hcondition as [-> Hbits].
    exists (if bits=?0 then no else yes);split.
    + apply eval_floating_checked_payload;try assumption;[reflexivity|].
      apply defined_runtime_value_checked;destruct (bits=?0);assumption.
    + destruct (bits=?0);assumption.
  - destruct to_floating.
    + inversion Hargs as [|? first ? rest Hfirst Hrest];subst;inversion Hrest;subst.
      destruct first as [[actual raw|actual]|view|floating|actual view];cbn in Hfirst;try contradiction.
      destruct Hfirst as [-> Raw].
      exists (floating_bitcast_from_integer format raw);split.
      * apply eval_floating_checked_payload;try reflexivity;try exact Hchecked.
        apply floating_bitcast_from_integer_checked;assumption.
      * unfold floating_bitcast_from_integer;split;[reflexivity|].
        change (0<=raw<scalar_modulus iw (Integer (floating_bitcast_width format)))%Z in Raw.
        rewrite floating_bitcast_capacity in Raw;exact Raw.
    + inversion Hargs as [|? first ? rest Hfirst Hrest];subst;inversion Hrest;subst.
      destruct first as [integer|view|[actual raw|actual]|actual view];cbn in Hfirst;try contradiction.
      destruct Hfirst as [-> Raw].
      exists (floating_bitcast_to_integer format raw);split.
      * apply eval_floating_checked_payload;try reflexivity;try exact Hchecked.
        apply floating_bitcast_to_integer_checked;assumption.
      * unfold floating_bitcast_to_integer;split;[reflexivity|].
        change (0<=raw<scalar_modulus iw (Integer (floating_bitcast_width format)))%Z.
        rewrite floating_bitcast_capacity;exact Raw.
Qed.
