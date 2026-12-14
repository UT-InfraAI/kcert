(** Actual selected canonical guards establish active source coordinates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR RuntimeBinding.
From Kcert.Analyses Require Import prefix.PrefixExecution prefix.ScalarPrefixProvenance boolean.BooleanGuardProvenance.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_unsigned_index_less_one_bounds:forall iw value upper,
 eval_scalar iw canonical_index_less_operation[Bits Index value;Bits Index upper]=Returned(Bits(Integer W1)1)->
 0<=value<upper.
Proof.
 intros iw value upper Execute.
 pose proof(eval_scalar_requires_checked_inputs _ _ _ _ Execute)as[_ Inputs].
 unfold scalar_arguments_well_formed in Inputs;cbn[canonical_index_less_operation scalar_operands]in Inputs.
 inversion Inputs as[|t first types tail First Rest];subst.
 destruct First as[_ Valid];cbn[value_well_formed]in Valid.
 unfold eval_scalar in Execute.
 destruct(validate_scalar_operation iw canonical_index_less_operation);[|discriminate].
 destruct(scalar_arguments_check iw(scalar_operands canonical_index_less_operation)[Bits Index value;Bits Index upper]);[|discriminate].
 cbn[eval_scalar_payload canonical_index_less_operation scalar_instruction eval_compare_payload payload_of value_type compare_bits]in Execute.
 destruct(value<?upper)eqn:Less.
 - apply Z.ltb_lt in Less;lia.
 - destruct iw;vm_compute in Execute;discriminate.
Qed.
Theorem actual_scalar_prefix_index_less_one_bounds:forall instructions result left right fuel iw cfg context initial memory remaining local final value upper,
 In(ScalarInstruction result canonical_index_less_operation[left;right])instructions ->
 eval_instruction_prefix fuel iw cfg context instructions initial memory=Returned(remaining,(local,final))->
 initial left=Some(ScalarBinding(Bits Index value))->initial right=Some(ScalarBinding(Bits Index upper))->
 local result=Some(ScalarBinding(Bits(Integer W1)1))->0<=value<upper.
Proof.
 intros instructions result left right fuel iw cfg context initial memory remaining local final value upper Member Execute Left Right Selected.
 destruct(actual_scalar_prefix_observed_result instructions result canonical_index_less_operation[left;right]fuel iw cfg context initial memory remaining local final
 (Bits(Integer W1)1)Member Execute Selected)as(args&Args&Eval).
 assert(LocalLeft:local left=Some(ScalarBinding(Bits Index value)))by(eapply instruction_prefix_preserves_existing;[exact Execute|exact Left]).
 assert(LocalRight:local right=Some(ScalarBinding(Bits Index upper)))by(eapply instruction_prefix_preserves_existing;[exact Execute|exact Right]).
 cbn[lookup_scalars]in Args;rewrite LocalLeft,LocalRight in Args;injection Args as Values;subst args.
 eapply actual_unsigned_index_less_one_bounds;exact Eval.
Qed.
Theorem actual_canonical_conjoined_guard_selected_bounds:forall roles instructions fuel iw cfg context initial memory remaining local final batch batch_upper column column_upper flag,
 In(ScalarInstruction(canonical_condition_id roles)boolean_guard_and_operation[canonical_middle_id roles;canonical_column_valid_id roles])instructions ->
 In(ScalarInstruction(canonical_middle_id roles)boolean_guard_and_operation[canonical_lane_equal_id roles;canonical_batch_valid_id roles])instructions ->
 In(ScalarInstruction(canonical_batch_valid_id roles)canonical_index_less_operation[canonical_batch_id roles;canonical_batch_upper_id roles])instructions ->
 In(ScalarInstruction(canonical_column_valid_id roles)canonical_index_less_operation[canonical_column_id roles;canonical_column_upper_id roles])instructions ->
 eval_instruction_prefix fuel iw cfg context instructions initial memory=Returned(remaining,(local,final))->
 initial(canonical_batch_id roles)=Some(ScalarBinding(Bits Index batch))->
 initial(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index batch_upper))->
 initial(canonical_column_id roles)=Some(ScalarBinding(Bits Index column))->
 initial(canonical_column_upper_id roles)=Some(ScalarBinding(Bits Index column_upper))->
 lookup_scalar local(canonical_condition_id roles)=Returned(Bits(Integer W1)flag)->flag<>0 ->
 0<=batch<batch_upper /\0<=column<column_upper.
Proof.
 intros roles instructions fuel iw cfg context initial memory remaining local final batch batch_upper column column_upper flag
 LastAnd FirstAnd BatchCompare ColumnCompare Execute Batch BatchUpper Column ColumnUpper Selected Nonzero.
 apply lookup_scalar_actual_binding in Selected.
 destruct(actual_scalar_prefix_observed_result instructions(canonical_condition_id roles)boolean_guard_and_operation
 [canonical_middle_id roles;canonical_column_valid_id roles]fuel iw cfg context initial memory remaining local final
 (Bits(Integer W1)flag)LastAnd Execute Selected)as(args&Args&Eval).
 pose proof(actual_boolean_and_true_operands _ _ _ Eval Nonzero)as Values;subst args.
 destruct(lookup_scalars_pair_actual_bindings _ _ _ _ Args)as(left&right&Pair&Middle&ColumnValid).
 injection Pair as LeftValue RightValue;subst left right.
 destruct(actual_scalar_prefix_observed_result instructions(canonical_middle_id roles)boolean_guard_and_operation
 [canonical_lane_equal_id roles;canonical_batch_valid_id roles]fuel iw cfg context initial memory remaining local final
 (Bits(Integer W1)1)FirstAnd Execute Middle)as(args&Args2&Eval2).
 pose proof(actual_boolean_and_true_operands _ _ _ Eval2 ltac:(discriminate))as Values;subst args.
 destruct(lookup_scalars_pair_actual_bindings _ _ _ _ Args2)as(left&right&Pair&LaneValid&BatchValid).
 injection Pair as LeftValue RightValue;subst left right.
 split.
 - exact(actual_scalar_prefix_index_less_one_bounds instructions(canonical_batch_valid_id roles)(canonical_batch_id roles)(canonical_batch_upper_id roles)
   fuel iw cfg context initial memory remaining local final batch batch_upper BatchCompare Execute Batch BatchUpper BatchValid).
 - exact(actual_scalar_prefix_index_less_one_bounds instructions(canonical_column_valid_id roles)(canonical_column_id roles)(canonical_column_upper_id roles)
   fuel iw cfg context initial memory remaining local final column column_upper ColumnCompare Execute Column ColumnUpper ColumnValid).
Qed.
Theorem actual_canonical_guard_prefix_selected_bounds:forall roles fuel iw cfg context initial memory remaining local final batch batch_upper column column_upper flag,
 eval_instruction_prefix fuel iw cfg context(canonical_guard_prefix roles)initial memory=Returned(remaining,(local,final))->
 initial(canonical_batch_id roles)=Some(ScalarBinding(Bits Index batch))->
 initial(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index batch_upper))->
 initial(canonical_column_id roles)=Some(ScalarBinding(Bits Index column))->
 initial(canonical_column_upper_id roles)=Some(ScalarBinding(Bits Index column_upper))->
 lookup_scalar local(canonical_condition_id roles)=Returned(Bits(Integer W1)flag)->flag<>0 ->
 0<=batch<batch_upper /\0<=column<column_upper.
Proof.
 intros;eapply actual_canonical_conjoined_guard_selected_bounds;try eassumption.
 - apply canonical_guard_condition_node.
 - apply canonical_guard_middle_node.
 - cbn[canonical_guard_prefix];right;left;reflexivity.
 - cbn[canonical_guard_prefix];right;right;left;reflexivity.
Qed.
Theorem actual_selected_canonical_guard_excludes_empty_columns:forall roles fuel iw cfg context initial memory remaining local final batch batch_upper column flag,
 eval_instruction_prefix fuel iw cfg context(canonical_guard_prefix roles)initial memory=Returned(remaining,(local,final))->
 initial(canonical_batch_id roles)=Some(ScalarBinding(Bits Index batch))->
 initial(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index batch_upper))->
 initial(canonical_column_id roles)=Some(ScalarBinding(Bits Index column))->
 initial(canonical_column_upper_id roles)=Some(ScalarBinding(Bits Index 0))->
 lookup_scalar local(canonical_condition_id roles)=Returned(Bits(Integer W1)flag)->flag<>0 ->False.
Proof. intros;pose proof(actual_canonical_guard_prefix_selected_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H H0 H1 H2 H3 H4 H5)as[_ Impossible];lia. Qed.
