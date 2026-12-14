(** Existing scalar operations preserve exact boolean flags in word scratch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding ExecutionOutcome.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
Import ListNotations.
Open Scope Z_scope.
Definition leader_flag_word(flag:bool) := Bits(Integer W32)(if flag then 1 else 0).
Definition leader_flag_binding flag := ScalarBinding(leader_flag_word flag).
Definition leader_flag_extend_operation : scalar_operation :=
 {|scalar_instruction:=Cast ExtendU;scalar_operands:=[Integer W1];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition leader_flag_and_operation : scalar_operation :=
 {|scalar_instruction:=Binary And;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition leader_flag_test_operation : scalar_operation :=
 {|scalar_instruction:=Compare Eq;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W1;scalar_properties:=[]|}.
Theorem leader_flag_extend_exact : forall iw flag,
 eval_scalar iw leader_flag_extend_operation[guarded_dot_flag_value flag]=Returned(leader_flag_word flag).
Proof. intros [] [];vm_compute;reflexivity. Qed.
Theorem leader_flag_and_exact : forall iw first second,
 eval_scalar iw leader_flag_and_operation[leader_flag_word first;leader_flag_word second]=Returned(leader_flag_word(first&&second)).
Proof. intros [] [] [];vm_compute;reflexivity. Qed.
Theorem leader_flag_test_exact : forall iw flag,
 eval_scalar iw leader_flag_test_operation[leader_flag_word flag;leader_flag_word true]=Returned(guarded_dot_flag_value flag).
Proof. intros [] [];vm_compute;reflexivity. Qed.
Theorem leader_flag_and_invert : forall iw first second result,
 eval_scalar iw leader_flag_and_operation[leader_flag_word first;leader_flag_word second]=Returned(leader_flag_word result) ->
 result=first&&second.
Proof. intros iw first second result Execute;rewrite leader_flag_and_exact in Execute;destruct first,second,result;discriminate||reflexivity. Qed.
Inductive leader_flag_fold iw : bool->list bool->bool->Prop :=
| LeaderFlagEnd : forall initial,leader_flag_fold iw initial[]initial
| LeaderFlagStep : forall initial flag next rest result,
 eval_scalar iw leader_flag_and_operation[leader_flag_word initial;leader_flag_word flag]=Returned(leader_flag_word next) ->
 leader_flag_fold iw next rest result ->leader_flag_fold iw initial(flag::rest)result.
Theorem leader_flag_fold_conjunction : forall iw initial flags result,
 leader_flag_fold iw initial flags result ->result=initial&&forallb(fun flag=>flag)flags.
Proof.
 intros iw initial flags result Trace;induction Trace;cbn.
 - destruct initial;reflexivity.
 - apply leader_flag_and_invert in H;rewrite IHTrace,H,Bool.andb_assoc;reflexivity.
Qed.
Theorem leader_flag_fold_true_all : forall iw initial flags,
 leader_flag_fold iw initial flags true ->initial=true /\Forall(fun flag=>flag=true)flags.
Proof.
 intros iw initial flags Trace;pose proof(leader_flag_fold_conjunction _ _ _ _ Trace)as Result.
 symmetry in Result;apply Bool.andb_true_iff in Result as[Initial All];split;[exact Initial|].
 rewrite forallb_forall in All;apply Forall_forall;intros flag Member;apply All;exact Member.
Qed.
Theorem leader_flag_false_persistent : forall iw flags result,
 leader_flag_fold iw false flags result ->result=false.
Proof. intros;rewrite(leader_flag_fold_conjunction _ _ _ _ H);reflexivity. Qed.
