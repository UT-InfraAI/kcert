(** * Shared integer operand commutation.
    The law uses the checked scalar interpreter and preserves poison outcomes.
    It supplies semantic evidence for AST passes across kernels. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
Import ListNotations.
Open Scope Z_scope.

Definition commutative_integer_opcode code := match code with
  | Add | Mul | And | Or | Xor=>true | _=>false end.
Theorem integer_binary_payload_commutes : forall iw ty code left right,
  commutative_integer_opcode code=true ->
  eval_binary_payload iw ty code left right=eval_binary_payload iw ty code right left.
Proof.
  intros iw ty code [left|] [right|] H;destruct code;cbn in H;try discriminate;
    cbn [eval_binary_payload];try reflexivity;f_equal;f_equal;
    first [apply Z.add_comm|apply Z.mul_comm|apply Z.land_comm|apply Z.lor_comm|apply Z.lxor_comm].
Qed.
Lemma scalar_pair_arguments_commute : forall iw ty left right,
  scalar_arguments_check iw [ty;ty] [left;right]=scalar_arguments_check iw [ty;ty] [right;left].
Proof.
  intros;cbn [scalar_arguments_check].
  destruct (scalar_type_eqb (value_type left) ty),(value_wfb iw left),
    (scalar_type_eqb (value_type right) ty),(value_wfb iw right);reflexivity.
Qed.
Theorem integer_scalar_operands_commute : forall iw operation code ty left right,
  scalar_instruction operation=Binary code -> scalar_operands operation=[ty;ty] ->
  commutative_integer_opcode code=true ->
  eval_scalar iw operation [left;right]=eval_scalar iw operation [right;left].
Proof.
  intros iw operation code ty left right Ecode Etypes Hcode.
  unfold eval_scalar;destruct (validate_scalar_operation iw operation);[|reflexivity].
  rewrite Etypes,(scalar_pair_arguments_commute iw ty left right).
  destruct (scalar_arguments_check iw [ty;ty] [right;left]);[|reflexivity].
  unfold eval_scalar_payload;rewrite Ecode.
  rewrite (integer_binary_payload_commutes iw (scalar_result operation) code (payload_of left) (payload_of right) Hcode).
  reflexivity.
Qed.
Theorem integer_instruction_operands_commute : forall iw cfg context fuel run result operation code ty left right env memory,
  scalar_instruction operation=Binary code -> scalar_operands operation=[ty;ty] ->
  commutative_integer_opcode code=true ->
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction result operation [left;right]) env memory=
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction result operation [right;left]) env memory.
Proof.
  intros iw cfg context fuel run result operation code ty left right env memory Ecode Etypes Hcode.
  unfold eval_instruction_in_context;destruct (check_execution_context iw context) as [[]|reason| |reason|reason];
    cbn [bind_execution];try reflexivity.
  cbn [lookup_scalars].
  destruct (env left) as [leftbinding|],(env right) as [rightbinding|];try reflexivity;
    try (destruct leftbinding;try reflexivity);
    try (destruct rightbinding;try reflexivity);
    cbn [bind_execution];try reflexivity.
  rewrite (integer_scalar_operands_commute iw operation code ty value value0 Ecode Etypes Hcode);reflexivity.
Qed.
