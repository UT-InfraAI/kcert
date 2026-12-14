(** Actual canonical scalar guards select every active lane-zero owner. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution prefix.ScalarPrefixProvenance boolean.BooleanGuardProvenance correspondence.CanonicalPostSyntax.
Import ListNotations.
Open Scope Z_scope.
Lemma actual_canonical_unsigned_less_success_is_true:forall iw value upper result,
 eval_scalar iw canonical_index_less_operation[Bits Index value;Bits Index upper]=Returned result->value<upper->result=Bits(Integer W1)1.
Proof.
 intros iw value upper result Eval Less;unfold eval_scalar in Eval.
 destruct(validate_scalar_operation iw canonical_index_less_operation);[|discriminate].
 destruct(scalar_arguments_check iw(scalar_operands canonical_index_less_operation)[Bits Index value;Bits Index upper]);[|discriminate].
 cbn[eval_scalar_payload canonical_index_less_operation scalar_instruction eval_compare_payload payload_of value_type compare_bits]in Eval.
 assert(True:(value<?upper)=true)by(apply Z.ltb_lt;exact Less);rewrite True in Eval.
 destruct iw;vm_compute in Eval;injection Eval;auto.
Qed.
Theorem actual_canonical_guard_prefix_selects_active_leader:forall roles fuel iw cfg context initial memory remaining local final batch batch_upper column column_upper,
 eval_instruction_prefix fuel iw cfg context(canonical_guard_prefix roles)initial memory=Returned(remaining,(local,final))->
 initial(canonical_tid_id roles)=Some(ScalarBinding(Bits Index 0))->initial(canonical_zero_id roles)=Some(ScalarBinding(Bits Index 0))->
 initial(canonical_batch_id roles)=Some(ScalarBinding(Bits Index batch))->initial(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index batch_upper))->
 initial(canonical_column_id roles)=Some(ScalarBinding(Bits Index column))->initial(canonical_column_upper_id roles)=Some(ScalarBinding(Bits Index column_upper))->
 batch<batch_upper->column<column_upper->lookup_scalar local(canonical_condition_id roles)=Returned(Bits(Integer W1)1).
Proof.
 intros roles fuel iw cfg context initial memory remaining local final batch batch_upper column column_upper Run Tid Zero Batch BatchUpper Column ColumnUpper BatchLess ColumnLess.
 assert(TidAt:local(canonical_tid_id roles)=Some(ScalarBinding(Bits Index 0)))by(eapply instruction_prefix_preserves_existing;[exact Run|exact Tid]).
 assert(ZeroAt:local(canonical_zero_id roles)=Some(ScalarBinding(Bits Index 0)))by(eapply instruction_prefix_preserves_existing;[exact Run|exact Zero]).
 assert(BatchAt:local(canonical_batch_id roles)=Some(ScalarBinding(Bits Index batch)))by(eapply instruction_prefix_preserves_existing;[exact Run|exact Batch]).
 assert(BatchUpperAt:local(canonical_batch_upper_id roles)=Some(ScalarBinding(Bits Index batch_upper)))by(eapply instruction_prefix_preserves_existing;[exact Run|exact BatchUpper]).
 assert(ColumnAt:local(canonical_column_id roles)=Some(ScalarBinding(Bits Index column)))by(eapply instruction_prefix_preserves_existing;[exact Run|exact Column]).
 assert(ColumnUpperAt:local(canonical_column_upper_id roles)=Some(ScalarBinding(Bits Index column_upper)))by(eapply instruction_prefix_preserves_existing;[exact Run|exact ColumnUpper]).
 destruct(actual_scalar_prefix_provenance _ _ _ _(canonical_guard_lane_node roles)_ _ _ _ _ _ _ _ _ Run)as(args&value&Args&Eval&Binding).
 cbn[lookup_scalars]in Args;rewrite TidAt,ZeroAt in Args;injection Args as Values;subst args.
 assert(Eq:eval_scalar iw index_guard_equal_operation[Bits Index 0;Bits Index 0]=Returned(Bits(Integer W1)1))by(destruct iw;vm_compute;reflexivity).
 rewrite Eq in Eval;injection Eval as Value;subst value;rename Binding into Lane.
 assert(BatchNode:In(ScalarInstruction(canonical_batch_valid_id roles)canonical_index_less_operation[canonical_batch_id roles;canonical_batch_upper_id roles])(canonical_guard_prefix roles))by(right;left;reflexivity).
 destruct(actual_scalar_prefix_provenance _ _ _ _ BatchNode _ _ _ _ _ _ _ _ _ Run)as(args&value&Args&Eval&Binding).
 cbn[lookup_scalars]in Args;rewrite BatchAt,BatchUpperAt in Args;injection Args as Values;subst args.
 pose proof(actual_canonical_unsigned_less_success_is_true _ _ _ _ Eval BatchLess)as Value;subst value;rename Binding into BatchTrue;clear Eval.
 assert(ColumnNode:In(ScalarInstruction(canonical_column_valid_id roles)canonical_index_less_operation[canonical_column_id roles;canonical_column_upper_id roles])(canonical_guard_prefix roles))by(right;right;left;reflexivity).
 destruct(actual_scalar_prefix_provenance _ _ _ _ ColumnNode _ _ _ _ _ _ _ _ _ Run)as(args&value&Args&Eval&Binding).
 cbn[lookup_scalars]in Args;rewrite ColumnAt,ColumnUpperAt in Args;injection Args as Values;subst args.
 pose proof(actual_canonical_unsigned_less_success_is_true _ _ _ _ Eval ColumnLess)as Value;subst value;rename Binding into ColumnTrue;clear Eval.
 destruct(actual_scalar_prefix_provenance _ _ _ _(canonical_guard_middle_node roles)_ _ _ _ _ _ _ _ _ Run)as(args&value&Args&Eval&Binding).
 cbn[lookup_scalars]in Args;rewrite Lane,BatchTrue in Args;injection Args as Values;subst args.
 assert(And:eval_scalar iw boolean_guard_and_operation[Bits(Integer W1)1;Bits(Integer W1)1]=Returned(Bits(Integer W1)1))by(destruct iw;vm_compute;reflexivity).
 rewrite And in Eval;injection Eval as Value;subst value;rename Binding into Middle.
 destruct(actual_scalar_prefix_provenance _ _ _ _(canonical_guard_condition_node roles)_ _ _ _ _ _ _ _ _ Run)as(args&value&Args&Eval&Binding).
 cbn[lookup_scalars]in Args;rewrite Middle,ColumnTrue in Args;injection Args as Values;subst args.
 rewrite And in Eval;injection Eval as Value;subst value;unfold lookup_scalar;rewrite Binding;reflexivity.
Qed.
