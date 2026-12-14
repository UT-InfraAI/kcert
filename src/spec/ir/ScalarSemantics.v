(** * Scalar operation semantics
    These operations consume checked scalar declarations and canonical values.
    This is not a decoder or a whole-program interpreter. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Inductive scalar_payload := PayloadBits (bits : Z) | PayloadPoison.

Definition payload_of (v : scalar_value) : scalar_payload :=
  match v with Bits _ z => PayloadBits z | Poison _ => PayloadPoison end.

Definition pack_scalar (iw : index_width) (t : scalar_type)
    (v : scalar_payload) : scalar_value :=
  match v with
  | PayloadBits z => make_bits iw t z
  | PayloadPoison => Poison t
  end.

Lemma pack_scalar_well_formed : forall iw t v,
  value_type (pack_scalar iw t v) = t /\ value_well_formed iw (pack_scalar iw t v).
Proof.
  intros iw t [z|]; split; try reflexivity; try exact I.
  apply make_bits_well_formed.
Qed.

Definition compare_bits (iw : index_width) (t : scalar_type)
    (p : integer_predicate) (a b : Z) : bool :=
  let sa := signed_bits iw t a in
  let sb := signed_bits iw t b in
  match p with
  | Eq => a =? b | Ne => negb (a =? b)
  | SLt => sa <? sb | SLe => sa <=? sb | SGt => sb <? sa | SGe => sb <=? sa
  | ULt => a <? b | ULe => a <=? b | UGt => b <? a | UGe => b <=? a
  end.

Definition eval_binary_payload (iw : index_width) (t : scalar_type)
    (opcode : binary_opcode) (a b : scalar_payload) : execution_outcome scalar_payload :=
  match b with
  | PayloadPoison => Returned PayloadPoison
  | PayloadBits y =>
      if match opcode with DivS | DivU | RemS | RemU => y =? 0 | _ => false end then
        Undefined "division or remainder by zero"
      else
        match a with
        | PayloadPoison => Returned PayloadPoison
        | PayloadBits x =>
            let sx := signed_bits iw t x in
            let sy := signed_bits iw t y in
            match opcode with
            | Add => Returned (PayloadBits (x + y))
            | Sub => Returned (PayloadBits (x - y))
            | Mul => Returned (PayloadBits (x * y))
            | DivS =>
                if (sx =? - scalar_half iw t) && (sy =? -1) then
                  Undefined "signed division overflow"
                else Returned (PayloadBits (Z.quot sx sy))
            | DivU => Returned (PayloadBits (Z.div x y))
            | RemS => Returned (PayloadBits (Z.rem sx sy))
            | RemU => Returned (PayloadBits (Z.modulo x y))
            | And => Returned (PayloadBits (Z.land x y))
            | Or => Returned (PayloadBits (Z.lor x y))
            | Xor => Returned (PayloadBits (Z.lxor x y))
            | ShiftLeft =>
                if y <? Z.of_nat (scalar_bits iw t) then
                  Returned (PayloadBits (Z.shiftl x y))
                else Returned PayloadPoison
            | ShiftRightS =>
                if y <? Z.of_nat (scalar_bits iw t) then
                  Returned (PayloadBits (Z.shiftr sx y))
                else Returned PayloadPoison
            | ShiftRightU =>
                if y <? Z.of_nat (scalar_bits iw t) then
                  Returned (PayloadBits (Z.shiftr x y))
                else Returned PayloadPoison
            end
        end
  end.

Definition eval_compare_payload (iw : index_width) (t : scalar_type)
    (p : integer_predicate) (a b : scalar_payload) : execution_outcome scalar_payload :=
  match a, b with
  | PayloadBits x, PayloadBits y =>
      Returned (PayloadBits (if compare_bits iw t p x y then 1 else 0))
  | _, _ => Returned PayloadPoison
  end.

Definition eval_cast_payload (iw : index_width) (src : scalar_type)
    (c : cast_opcode) (v : scalar_payload) : execution_outcome scalar_payload :=
  match v with
  | PayloadBits z => Returned (PayloadBits
      (match c with ExtendS | IndexCastS => signed_bits iw src z | _ => z end))
  | PayloadPoison => Returned PayloadPoison
  end.

Definition eval_select_payload (p a b : scalar_payload) : execution_outcome scalar_payload :=
  match p with
  | PayloadPoison => Returned PayloadPoison
  | PayloadBits z => Returned (if z =? 0 then b else a)
  end.

Definition eval_scalar_payload (iw : index_width) (o : scalar_operation)
    (args : list scalar_value) : execution_outcome scalar_payload :=
  match scalar_instruction o, args with
  | Constant z, [] => Returned (PayloadBits z)
  | Binary code, [a; b] =>
      eval_binary_payload iw (scalar_result o) code (payload_of a) (payload_of b)
  | Compare p, [a; b] =>
      eval_compare_payload iw (value_type a) p (payload_of a) (payload_of b)
  | Cast c, [a] => eval_cast_payload iw (value_type a) c (payload_of a)
  | Select, [p; a; b] => eval_select_payload (payload_of p) (payload_of a) (payload_of b)
  | _, _ => Unsupported "scalar opcode or arity"
  end.

Fixpoint scalar_arguments_check (iw : index_width) (types : list scalar_type)
    (args : list scalar_value) : bool :=
  match types, args with
  | [], [] => true
  | t :: ts, a :: rest =>
      scalar_type_eqb (value_type a) t && value_wfb iw a &&
        scalar_arguments_check iw ts rest
  | _, _ => false
  end.

Definition scalar_arguments_well_formed (iw : index_width)
    (types : list scalar_type) (args : list scalar_value) : Prop :=
  Forall2 (fun t a => value_type a = t /\ value_well_formed iw a) types args.

Theorem scalar_arguments_check_sound : forall iw types args,
  scalar_arguments_check iw types args = true -> scalar_arguments_well_formed iw types args.
Proof.
  intros iw types. induction types as [|t ts IH]; intros [|a rest] H;
    cbn in H; try discriminate; constructor.
  - repeat rewrite Bool.andb_true_iff in H.
    destruct H as [[Ht Hv] Hr]. split.
    + apply scalar_type_eqb_spec. exact Ht.
    + apply value_wfb_spec. exact Hv.
  - apply IH. repeat rewrite Bool.andb_true_iff in H. tauto.
Qed.

Definition eval_scalar (iw : index_width) (o : scalar_operation)
    (args : list scalar_value) : execution_outcome scalar_value :=
  if validate_scalar_operation iw o then
    if scalar_arguments_check iw (scalar_operands o) args then
      bind_execution (eval_scalar_payload iw o args)
        (fun p => Returned (pack_scalar iw (scalar_result o) p))
    else Unsupported "scalar operand binding"
  else Unsupported "scalar operation schema".

Theorem eval_scalar_return_typed : forall iw o args v,
  eval_scalar iw o args = Returned v ->
  value_type v = scalar_result o /\ value_well_formed iw v.
Proof.
  intros iw o args v H. unfold eval_scalar in H.
  destruct (validate_scalar_operation iw o); [|discriminate].
  destruct (scalar_arguments_check iw (scalar_operands o) args); [|discriminate].
  destruct (eval_scalar_payload iw o args); cbn in H; try discriminate.
  inversion H; subst. apply pack_scalar_well_formed.
Qed.

Theorem eval_scalar_requires_checked_inputs : forall iw o args v,
  eval_scalar iw o args = Returned v ->
  scalar_operation_well_formed iw o /\
  scalar_arguments_well_formed iw (scalar_operands o) args.
Proof.
  intros iw o args v H. unfold eval_scalar in H.
  destruct (validate_scalar_operation iw o) eqn:Ho; [|discriminate].
  destruct (scalar_arguments_check iw (scalar_operands o) args) eqn:Ha; [|discriminate].
  split.
  - apply validate_scalar_operation_sound. exact Ho.
  - apply scalar_arguments_check_sound. exact Ha.
Qed.

(** Initial admission has an extra remainder restriction until backend compatibility exists. *)
Definition conservative_remainder_check (iw : index_width) (o : scalar_operation)
    (args : list scalar_value) : bool :=
  match scalar_instruction o, args with
  | Binary RemS, [Bits t x; Bits _ y] =>
      negb ((signed_bits iw t x =? - scalar_half iw t) && (signed_bits iw t y =? -1))
  | _, _ => true
  end.

Definition scalar_defined_check (iw : index_width) (o : scalar_operation)
    (args : list scalar_value) : bool :=
  match eval_scalar iw o args with
  | Returned (Bits _ _) => conservative_remainder_check iw o args
  | _ => false
  end.

Theorem scalar_defined_check_sound : forall iw o args,
  scalar_defined_check iw o args = true ->
  exists t z, eval_scalar iw o args = Returned (Bits t z) /\
    scalar_operation_well_formed iw o /\
    scalar_arguments_well_formed iw (scalar_operands o) args /\
    value_well_formed iw (Bits t z).
Proof.
  intros iw o args H. unfold scalar_defined_check in H.
  destruct (eval_scalar iw o args) as [[t z|t]| | | |] eqn:He; try discriminate.
  exists t, z. split; [reflexivity|].
  pose proof (eval_scalar_requires_checked_inputs iw o args (Bits t z) He) as [Ho Ha].
  pose proof (eval_scalar_return_typed iw o args (Bits t z) He) as [_ Hv].
  auto.
Qed.

Theorem eval_add_payload_commutative : forall iw t a b,
  eval_binary_payload iw t Add a b = eval_binary_payload iw t Add b a.
Proof.
  intros iw t [a|] [b|]; cbn; try reflexivity.
  rewrite Z.add_comm. reflexivity.
Qed.

Theorem eval_mul_payload_commutative : forall iw t a b,
  eval_binary_payload iw t Mul a b = eval_binary_payload iw t Mul b a.
Proof.
  intros iw t [a|] [b|]; cbn; try reflexivity.
  rewrite Z.mul_comm. reflexivity.
Qed.
