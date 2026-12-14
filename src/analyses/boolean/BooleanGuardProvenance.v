(** Actual i1 conjunction and index equality establish a selected leader. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome.
From Kcert.Spec.ir Require Import StructuredIR RuntimeBinding.
From Kcert.Analyses Require Import prefix.PrefixExecution.
From Kcert.Analyses Require Import prefix.ScalarPrefixProvenance.
Import ListNotations.
Open Scope Z_scope.
Definition boolean_guard_and_operation:scalar_operation:=
 {|scalar_instruction:=Binary And;scalar_operands:=[Integer W1;Integer W1];scalar_result:=Integer W1;scalar_properties:=[]|}.
Definition index_guard_equal_operation:scalar_operation:=
 {|scalar_instruction:=Compare Eq;scalar_operands:=[Index;Index];scalar_result:=Integer W1;scalar_properties:=[]|}.
Theorem actual_boolean_and_true_operands :forall iw args raw,
 eval_scalar iw boolean_guard_and_operation args=Returned(Bits(Integer W1)raw)->raw<>0 ->
 args=[Bits(Integer W1)1;Bits(Integer W1)1].
Proof.
 intros iw args raw Execute Nonzero.
 pose proof(eval_scalar_requires_checked_inputs _ _ _ _ Execute)as[_ Inputs].
 unfold eval_scalar in Execute;destruct(validate_scalar_operation iw boolean_guard_and_operation);[|discriminate].
 destruct(scalar_arguments_check iw(scalar_operands boolean_guard_and_operation)args);[|discriminate].
 unfold scalar_arguments_well_formed,boolean_guard_and_operation in Inputs;cbn[scalar_operands]in Inputs.
 inversion Inputs as[|t first types tail First Rest];subst;inversion Rest as[|t2 second types2 tail2 Second Empty];subst;inversion Empty;subst.
 destruct First as[FirstType FirstValid],Second as[SecondType SecondValid].
 destruct first as[firsttype first|firsttype],second as[secondtype second|secondtype];cbn[value_type]in FirstType,SecondType;subst firsttype secondtype.
 all:cbn[boolean_guard_and_operation bind_execution eval_scalar_payload eval_binary_payload payload_of pack_scalar]in Execute;try discriminate.
 change(0<=first<2)in FirstValid;change(0<=second<2)in SecondValid.
 assert(FirstCases:first=0 \/first=1)by lia;assert(SecondCases:second=0 \/second=1)by lia.
 destruct FirstCases as[FirstZero|FirstOne],SecondCases as[SecondZero|SecondOne];subst first second;vm_compute in Execute;inversion Execute;subst;try contradiction;reflexivity.
Qed.
Theorem actual_index_zero_equality_true :forall iw lane,
 eval_scalar iw index_guard_equal_operation[Bits Index lane;Bits Index 0]=Returned(Bits(Integer W1)1)->lane=0.
Proof.
 intros iw lane Execute;unfold eval_scalar in Execute.
 destruct(validate_scalar_operation iw index_guard_equal_operation);[|discriminate].
 destruct(scalar_arguments_check iw(scalar_operands index_guard_equal_operation)[Bits Index lane;Bits Index 0]);[|discriminate].
 cbn[eval_scalar_payload index_guard_equal_operation scalar_instruction eval_compare_payload payload_of value_type compare_bits]in Execute.
 destruct(lane=?0)eqn:Equal;[apply Z.eqb_eq;exact Equal|].
 destruct iw;vm_compute in Execute;discriminate.
Qed.
Theorem actual_conjoined_index_zero_guard_selects_leader :forall instructions condition middle lane_equal batch_valid column_valid tid_id zero_id fuel iw cfg context env memory remaining local final lane flag,
 In(ScalarInstruction condition boolean_guard_and_operation[middle;column_valid])instructions ->
 In(ScalarInstruction middle boolean_guard_and_operation[lane_equal;batch_valid])instructions ->
 In(ScalarInstruction lane_equal index_guard_equal_operation[tid_id;zero_id])instructions ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->
 env tid_id=Some(ScalarBinding(Bits Index lane))->env zero_id=Some(ScalarBinding(Bits Index 0))->
 lookup_scalar local condition=Returned(Bits(Integer W1)flag)->flag<>0 ->lane=0.
Proof.
 intros instructions condition middle lane_equal batch_valid column_valid tid_id zero_id fuel iw cfg context env memory remaining local final lane flag LastAnd FirstAnd Equality Execute Tid Zero Selected Nonzero.
 apply lookup_scalar_actual_binding in Selected.
 destruct(actual_scalar_prefix_observed_result instructions condition boolean_guard_and_operation[middle;column_valid]fuel iw cfg context env memory remaining local final(Bits(Integer W1)flag)LastAnd Execute Selected)as(args&Args&Eval).
 pose proof(actual_boolean_and_true_operands _ _ _ Eval Nonzero)as Values;subst args.
 destruct(lookup_scalars_pair_actual_bindings _ _ _ _ Args)as(left&right&Pair&Left&Right);injection Pair as SameFirst SameSecond;subst left right.
 destruct(actual_scalar_prefix_observed_result instructions middle boolean_guard_and_operation[lane_equal;batch_valid]fuel iw cfg context env memory remaining local final(Bits(Integer W1)1)FirstAnd Execute Left)as(args&Args2&Eval2).
 pose proof(actual_boolean_and_true_operands _ _ _ Eval2 ltac:(discriminate))as Values;subst args.
 destruct(lookup_scalars_pair_actual_bindings _ _ _ _ Args2)as(first&second&Pair&First&Second);injection Pair as SameFirst SameSecond;subst first second.
 destruct(actual_scalar_prefix_observed_result instructions lane_equal index_guard_equal_operation[tid_id;zero_id]fuel iw cfg context env memory remaining local final(Bits(Integer W1)1)Equality Execute First)as(args&Args3&Eval3).
 assert(ActualTid:local tid_id=Some(ScalarBinding(Bits Index lane)))by(eapply instruction_prefix_preserves_existing;[exact Execute|exact Tid]).
 assert(ActualZero:local zero_id=Some(ScalarBinding(Bits Index 0)))by(eapply instruction_prefix_preserves_existing;[exact Execute|exact Zero]).
 cbn[lookup_scalars]in Args3;rewrite ActualTid,ActualZero in Args3;injection Args3 as Values;subst args.
 eapply actual_index_zero_equality_true;exact Eval3.
Qed.
