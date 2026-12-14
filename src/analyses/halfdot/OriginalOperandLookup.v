(** The immutable source collector defines each operand pair by its original
    ordered iteration. Bounded lookup never substitutes a default value. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace.
Import ListNotations.
Open Scope Z_scope.
Definition original_operand_lookup(samples:list(Z*(runtime_binding*runtime_binding)))index:=
 snd(nth index samples(0,(source_half_dot_zero,source_half_dot_zero))).
Theorem original_operand_collector_length:forall count form fuel iw cfg context parent induction carry lower memory samples,
 collect_original_half_dot_operand_prefixes count form fuel iw cfg context parent induction carry lower memory=Returned samples->
 length samples=count.
Proof.
 induction count as[|count IH];intros form fuel iw cfg context parent induction carry lower memory samples Collected.
 - cbn[collect_original_half_dot_operand_prefixes]in Collected;inversion Collected;reflexivity.
 - cbn[collect_original_half_dot_operand_prefixes]in Collected.
   destruct(observe_original_half_dot_operands form fuel iw cfg context parent induction carry lower memory)
   as[pair|reason| |reason|reason];cbn[bind_execution]in Collected;try discriminate.
   destruct(collect_original_half_dot_operand_prefixes count form fuel iw cfg context parent induction carry(lower+1)memory)
   as[following|reason| |reason|reason]eqn:Rest;cbn[bind_execution]in Collected;try discriminate.
   inversion Collected;subst;cbn[length];f_equal;eapply IH;exact Rest.
Qed.
Theorem original_operand_collector_lookup:forall count form fuel iw cfg context parent induction carry lower memory samples index,
 collect_original_half_dot_operand_prefixes count form fuel iw cfg context parent induction carry lower memory=Returned samples->
 (index<count)%nat->
 observe_original_half_dot_operands form fuel iw cfg context parent induction carry(lower+Z.of_nat index)memory=
 Returned(original_operand_lookup samples index).
Proof.
 induction count as[|count IH];intros form fuel iw cfg context parent induction carry lower memory samples index Collected Bound;[lia|].
 cbn[collect_original_half_dot_operand_prefixes]in Collected.
 destruct(observe_original_half_dot_operands form fuel iw cfg context parent induction carry lower memory)
 as[pair|reason| |reason|reason]eqn:Pair;cbn[bind_execution]in Collected;try discriminate.
 destruct(collect_original_half_dot_operand_prefixes count form fuel iw cfg context parent induction carry(lower+1)memory)
 as[following|reason| |reason|reason]eqn:Rest;cbn[bind_execution]in Collected;try discriminate.
 inversion Collected;subst samples;destruct index as[|index].
 - cbn[original_operand_lookup nth snd Nat2Z.inj_0];rewrite Z.add_0_r;exact Pair.
 - unfold original_operand_lookup;cbn[nth].
   rewrite Nat2Z.inj_succ;replace(lower+Z.succ(Z.of_nat index))with(lower+1+Z.of_nat index)by lia.
   apply IH;[exact Rest|lia].
Qed.
Theorem original_zero_based_operand_lookup:forall count form fuel iw cfg context parent induction carry memory samples index,
 collect_original_half_dot_operand_prefixes count form fuel iw cfg context parent induction carry 0 memory=Returned samples->
 (index<count)%nat->
 observe_original_half_dot_operands form fuel iw cfg context parent induction carry(Z.of_nat index)memory=
 Returned(original_operand_lookup samples index).
Proof. intros;replace(Z.of_nat index)with(0+Z.of_nat index)by lia;eapply original_operand_collector_lookup;eassumption. Qed.
