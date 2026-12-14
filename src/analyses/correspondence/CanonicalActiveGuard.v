(** Actual execution of the canonical guard selects the lane-zero writer
    whenever its row and column are inside the actual source bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import StructuredBindingFrame.
From Kcert.Analyses.prefix Require Import ScalarPrefixProvenance.
From Kcert.Analyses.correspondence Require Import CanonicalPostSyntax.
From Kcert.Analyses.boolean Require Import BooleanGuardProvenance.
From Kcert.Analyses.memory Require Import RankOneAccess.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_prefix_scalar_pair_value:forall instructions result operation left right fuel iw cfg context first memory remaining local final a b value,
 In(ScalarInstruction result operation[left;right])instructions->
 eval_instruction_prefix fuel iw cfg context instructions first memory=Returned(remaining,(local,final))->
 local left=Some(ScalarBinding a)->local right=Some(ScalarBinding b)->
 eval_scalar iw operation[a;b]=Returned value->local result=Some(ScalarBinding value).
Proof.
 intros instructions result operation left right fuel iw cfg context first memory remaining local final a b value Member Run Left Right Eval.
 destruct(actual_scalar_prefix_provenance _ _ _ _ Member _ _ _ _ _ _ _ _ _ Run)as(args&actual&Args&Compute&Known).
 cbn[lookup_scalars]in Args;rewrite Left,Right in Args;cbn[bind_execution]in Args;injection Args as <-.
 rewrite Eval in Compute;injection Compute as <-;exact Known.
Qed.
Lemma canonical_unsigned_less_true:forall iw left right,
 0<=left<right->right<scalar_half iw Index->
 eval_scalar iw canonical_index_less_operation[Bits Index left;Bits Index right]=Returned(Bits(Integer W1)1).
Proof.
 intros iw left right Range Upper.
 assert(L:value_wfb iw(Bits Index left)=true)by(apply value_wfb_spec;unfold value_well_formed;pose proof(index_half_modulus iw);lia).
 assert(R:value_wfb iw(Bits Index right)=true)by(apply value_wfb_spec;unfold value_well_formed;pose proof(index_half_modulus iw);lia).
 assert(Less:Z.ltb left right=true)by(apply Z.ltb_lt;lia).
 assert(Validated:validate_scalar_operation iw canonical_index_less_operation=true)by(destruct iw;reflexivity).
 assert(Arguments:scalar_arguments_check iw[Index;Index][Bits Index left;Bits Index right]=true).
 { change((true&&value_wfb iw(Bits Index left))&&((true&&value_wfb iw(Bits Index right))&&true)=true).
   rewrite L,R;reflexivity. }
 unfold eval_scalar;rewrite Validated.
 change(scalar_operands canonical_index_less_operation)with[Index;Index].
 rewrite Arguments;cbn[bind_execution eval_scalar_payload canonical_index_less_operation scalar_instruction scalar_operands scalar_result eval_compare_payload payload_of compare_bits];
 rewrite Less;destruct iw;reflexivity.
Qed.
Theorem actual_canonical_active_guard:forall roles fuel iw cfg context first memory remaining local final row rows column columns,
 first(canonical_tid_id roles)=Some(ScalarBinding(Bits Index 0))->
 first(canonical_zero_id roles)=Some(ScalarBinding(Bits Index 0))->
 first(canonical_batch_id roles)=Some(ScalarBinding(Bits Index row))->
 first(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index rows))->
 first(canonical_column_id roles)=Some(ScalarBinding(Bits Index column))->
 first(canonical_column_upper_id roles)=Some(ScalarBinding(Bits Index columns))->
 0<=row<rows->rows<scalar_half iw Index->0<=column<columns->columns<scalar_half iw Index->
 eval_instruction_prefix fuel iw cfg context(canonical_guard_prefix roles)first memory=Returned(remaining,(local,final))->
 local(canonical_condition_id roles)=Some(ScalarBinding(Bits(Integer W1)1)).
Proof.
 intros roles fuel iw cfg context first memory remaining local final row rows column columns Tid Zero Row Rows Column Columns RowRange RowUpper ColumnRange ColumnUpper Run.
 assert(Frame:forall id value,first id=Some value->local id=Some value)by(intros;eapply instruction_prefix_preserves_existing;[exact Run|exact H]).
 assert(Lane:local(canonical_lane_equal_id roles)=Some(ScalarBinding(Bits(Integer W1)1))).
 { eapply(actual_prefix_scalar_pair_value(canonical_guard_prefix roles));[apply canonical_guard_lane_node|exact Run|apply Frame;exact Tid|apply Frame;exact Zero|].
   destruct iw;reflexivity. }
 assert(Batch:local(canonical_batch_valid_id roles)=Some(ScalarBinding(Bits(Integer W1)1))).
 { eapply(actual_prefix_scalar_pair_value(canonical_guard_prefix roles));[unfold canonical_guard_prefix;right;left;reflexivity|exact Run|apply Frame;exact Row|apply Frame;exact Rows|].
   apply canonical_unsigned_less_true;assumption. }
 assert(Col:local(canonical_column_valid_id roles)=Some(ScalarBinding(Bits(Integer W1)1))).
 { eapply(actual_prefix_scalar_pair_value(canonical_guard_prefix roles));[unfold canonical_guard_prefix;right;right;left;reflexivity|exact Run|apply Frame;exact Column|apply Frame;exact Columns|].
   apply canonical_unsigned_less_true;assumption. }
 assert(Middle:local(canonical_middle_id roles)=Some(ScalarBinding(Bits(Integer W1)1))).
 { eapply(actual_prefix_scalar_pair_value(canonical_guard_prefix roles));[apply canonical_guard_middle_node|exact Run|exact Lane|exact Batch|].
   destruct iw;reflexivity. }
 eapply(actual_prefix_scalar_pair_value(canonical_guard_prefix roles));[apply canonical_guard_condition_node|exact Run|exact Middle|exact Col|].
 destruct iw;reflexivity.
Qed.

Lemma canonical_unsigned_less_zero_not_one:forall iw row,
 0<=row->eval_scalar iw canonical_index_less_operation[Bits Index row;Bits Index 0]<>Returned(Bits(Integer W1)1).
Proof.
 intros iw row Nonnegative Eval;unfold eval_scalar in Eval.
 destruct(validate_scalar_operation iw canonical_index_less_operation);[|discriminate].
 destruct(scalar_arguments_check iw(scalar_operands canonical_index_less_operation)[Bits Index row;Bits Index 0]);[|discriminate].
 cbn[eval_scalar_payload canonical_index_less_operation scalar_instruction scalar_operands scalar_result eval_compare_payload payload_of compare_bits]in Eval.
 assert(Less:Z.ltb row 0=false)by(apply Z.ltb_ge;exact Nonnegative).
 rewrite Less in Eval;destruct iw;discriminate.
Qed.
Theorem actual_canonical_zero_row_guard:forall roles fuel iw cfg context first memory remaining local final row flag,
 first(canonical_batch_id roles)=Some(ScalarBinding(Bits Index row))->
 first(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index 0))->0<=row->
 eval_instruction_prefix fuel iw cfg context(canonical_guard_prefix roles)first memory=Returned(remaining,(local,final))->
 lookup_scalar local(canonical_condition_id roles)=Returned(Bits(Integer W1)flag)->flag=0.
Proof.
 intros roles fuel iw cfg context first memory remaining local final row flag Row Rows Nonnegative Run Condition.
 destruct(Z.eq_dec flag 0)as[Zero|Nonzero];[exact Zero|exfalso].
 apply lookup_scalar_actual_binding in Condition.
 destruct(actual_scalar_prefix_observed_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ (canonical_guard_condition_node roles)Run Condition)
   as(args&Args&Eval).
 pose proof(actual_boolean_and_true_operands _ _ _ Eval Nonzero)as Values;subst args.
 destruct(lookup_scalars_pair_actual_bindings _ _ _ _ Args)as(left&right&Pair&Middle&Column).
 injection Pair as Left Right;subst left right.
 destruct(actual_scalar_prefix_observed_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ (canonical_guard_middle_node roles)Run Middle)
   as(args&Args2&Eval2).
 pose proof(actual_boolean_and_true_operands _ _ _ Eval2 ltac:(discriminate))as Values;subst args.
 destruct(lookup_scalars_pair_actual_bindings _ _ _ _ Args2)as(left&right&Pair&Lane&Batch).
 injection Pair as Left Right;subst left right.
 assert(BatchNode:In(ScalarInstruction(canonical_batch_valid_id roles)canonical_index_less_operation
   [canonical_batch_id roles;canonical_batch_upper_id roles])(canonical_guard_prefix roles))by(unfold canonical_guard_prefix;right;left;reflexivity).
 destruct(actual_scalar_prefix_observed_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ BatchNode Run Batch)as(args&Args3&Eval3).
 assert(ActualRow:local(canonical_batch_id roles)=Some(ScalarBinding(Bits Index row)))by(eapply instruction_prefix_preserves_existing;[exact Run|exact Row]).
 assert(ActualRows:local(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index 0)))by(eapply instruction_prefix_preserves_existing;[exact Run|exact Rows]).
 cbn[lookup_scalars]in Args3;rewrite ActualRow,ActualRows in Args3;cbn[bind_execution]in Args3;injection Args3 as <-.
 eapply canonical_unsigned_less_zero_not_one;[exact Nonnegative|exact Eval3].
Qed.
