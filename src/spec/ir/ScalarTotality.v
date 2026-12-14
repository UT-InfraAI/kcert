(** * One-time totality rules for the initial integer admission fragment.
    These checks concern operations, not a kernel family or sampled values.
    Arithmetic has the existing modular, signless integer semantics. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome.
Import ListNotations.

Definition nonpoison_scalar (value:scalar_value) : Prop :=
  exists ty bits,value=Bits ty bits.
Definition total_scalar_opcode (opcode:scalar_opcode) : bool :=
  match opcode with
  | Constant _ | Binary Add | Binary Sub | Binary Mul
  | Binary And | Binary Or | Binary Xor | Compare _ | Cast _ | Select=>true
  | _=>false end.
Definition scalar_total_check iw operation :=
  validate_scalar_operation iw operation && total_scalar_opcode (scalar_instruction operation).

Lemma nonpoison_payload : forall value,
  nonpoison_scalar value -> exists bits,payload_of value=PayloadBits bits.
Proof. intros value [ty [bits E]];subst;exists bits;reflexivity. Qed.

Theorem total_scalar_payload : forall iw operation args,
  scalar_shape (scalar_instruction operation) (scalar_operands operation) (scalar_result operation) ->
  total_scalar_opcode (scalar_instruction operation)=true ->
  scalar_arguments_well_formed iw (scalar_operands operation) args ->
  Forall nonpoison_scalar args ->
  exists bits,eval_scalar_payload iw operation args=Returned (PayloadBits bits).
Proof.
  intros iw [opcode inputs result properties] args Hshape Htotal Hargs Hnon;
    cbn in Hshape,Htotal,Hargs |- *.
  destruct opcode as [literal|binary|predicate|cast| |name];
    cbn [scalar_shape total_scalar_opcode] in Hshape,Htotal;try discriminate.
  - subst inputs;inversion Hargs;subst;exists literal;reflexivity.
  - destruct Hshape as [ty [Einputs Eresult]];subst inputs result.
    inversion Hargs as [|t a ts rest Ha Hr];subst.
    inversion Hr as [|t2 b ts2 rest2 Hb Hnil];subst;inversion Hnil;subst.
    inversion Hnon as [|? ? Hna Hnb];subst;inversion Hnb as [|? ? Hnb' _];subst.
    destruct (nonpoison_payload _ Hna) as [x Ex],(nonpoison_payload _ Hnb') as [y Ey].
    cbn [eval_scalar_payload scalar_instruction scalar_result];rewrite Ex,Ey.
    destruct binary;cbn in Htotal;try discriminate;cbn [eval_binary_payload];eexists;reflexivity.
  - destruct Hshape as [ty [Einputs Eresult]];subst inputs result.
    inversion Hargs as [|t a ts rest Ha Hr];subst.
    inversion Hr as [|t2 b ts2 rest2 Hb Hnil];subst;inversion Hnil;subst.
    inversion Hnon as [|? ? Hna Hnb];subst;inversion Hnb as [|? ? Hnb' _];subst.
    destruct (nonpoison_payload _ Hna) as [x Ex],(nonpoison_payload _ Hnb') as [y Ey].
    cbn [eval_scalar_payload scalar_instruction scalar_result];rewrite Ex,Ey;cbn [eval_compare_payload];eexists;reflexivity.
  - destruct Hshape as [ty [Einputs Hcast]];subst inputs.
    inversion Hargs as [|t a ts rest Ha Hnil];subst;inversion Hnil;subst.
    inversion Hnon as [|? ? Hna _];subst.
    destruct (nonpoison_payload _ Hna) as [x Ex].
    cbn [eval_scalar_payload scalar_instruction scalar_result];rewrite Ex;cbn [eval_cast_payload];eexists;reflexivity.
  - subst inputs.
    inversion Hargs as [|t p ts rest Hp Hr];subst.
    inversion Hr as [|t2 a ts2 rest2 Ha Hr'];subst.
    inversion Hr' as [|t3 b ts3 rest3 Hb Hnil];subst;inversion Hnil;subst.
    inversion Hnon as [|? ? Hnp Hna];subst;inversion Hna as [|? ? Hna' Hnb];subst;
      inversion Hnb as [|? ? Hnb' _];subst.
    destruct (nonpoison_payload _ Hnp) as [x Ex],(nonpoison_payload _ Hna') as [y Ey],
      (nonpoison_payload _ Hnb') as [z Ez].
    cbn [eval_scalar_payload scalar_instruction scalar_result];rewrite Ex,Ey,Ez;cbn [eval_select_payload].
    destruct (Z.eqb x 0);eexists;reflexivity.
Qed.

Theorem scalar_total_check_sound : forall iw operation args,
  scalar_total_check iw operation=true ->
  scalar_arguments_check iw (scalar_operands operation) args=true ->
  Forall nonpoison_scalar args ->
  exists bits,eval_scalar iw operation args=Returned (make_bits iw (scalar_result operation) bits).
Proof.
  intros iw operation args Hcheck Hargs Hnon.
  unfold scalar_total_check in Hcheck;apply Bool.andb_true_iff in Hcheck as [Hop Htotal].
  destruct (validate_scalar_operation_sound _ _ Hop) as [Hshape _].
  destruct (total_scalar_payload _ _ _ Hshape Htotal (scalar_arguments_check_sound _ _ _ Hargs) Hnon)
    as [bits E];exists bits;unfold eval_scalar;rewrite Hop,Hargs,E;reflexivity.
Qed.
