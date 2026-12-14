(** * Actual source dot environments agree after guarded member selection.
    Source row setup runs before the source K binding. The candidate binds K
    first, then runs the same setup in a private member scope. Setup may not
    read or define either delayed source K/carry identity. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment scheduling.ScopedIdentityAgreement
 staging.SourceMemberEnvironment staging.DenseMemberCallback readonly.ReadonlySetup execution.StructuredBindingFrame
 execution.StructuredBodyCorrespondence execution.StructuredFuelTransport.
Import ListNotations.
Definition source_dot_scope bound inner carry id:=(id<bound)%nat/\~In id[inner;carry].
Theorem actual_source_and_member_dot_environments : forall bound row_id column_id inner_id carry_id row_argument setup iw cfg context
 source_root target_root source_row target_row source_setup target_setup source_column source_dot target_dot
 row column inner value memory,
 environments_agree_in_scope(source_dot_scope bound inner_id carry_id)source_root target_root->
 (bound<=row_argument)%nat->
 Forall(scoped_structured_instruction(source_dot_scope bound inner_id carry_id))setup->
 forallb readonly_setup_instructionb setup=true->
 target_root inner_id=Some(ScalarBinding(make_bits iw Index inner))->
 bind_runtime_values source_root[row_id][ScalarBinding(make_bits iw Index row)]=Returned source_row->
 bind_runtime_values target_root[row_id;row_argument][ScalarBinding(make_bits iw Index row);value]=Returned target_row->
 eval_readonly_setup iw cfg context setup source_row memory=Returned(source_setup,memory)->
 eval_readonly_setup iw cfg context setup target_row memory=Returned(target_setup,memory)->
 bind_runtime_values source_setup[column_id][ScalarBinding(make_bits iw Index column)]=Returned source_column->
 bind_runtime_values target_setup[column_id;carry_id][ScalarBinding(make_bits iw Index column);value]=Returned target_dot->
 bind_runtime_values source_column[inner_id;carry_id][ScalarBinding(make_bits iw Index inner);value]=Returned source_dot->
 environments_agree_below bound source_dot target_dot.
Proof.
 intros bound row_id column_id inner_id carry_id row_argument setup iw cfg context
 source_root target_root source_row target_row source_setup target_setup source_column source_dot target_dot
 row column inner value memory Agree Argument Scoped Readonly Inner SourceRow TargetRow SourceSetup TargetSetup SourceColumn TargetColumn SourceDot.
 assert(RowAgree:environments_agree_in_scope(source_dot_scope bound inner_id carry_id)source_row target_row).
 { eapply same_head_binding_preserves_scope with(first_ids:=[])(second_ids:=[row_argument])
    (first_values:=[])(second_values:=[value]);try eassumption.
   intros id[Below Missing]Member;cbn in Member;destruct Member as[Same|Impossible];[subst;lia|contradiction]. }
 destruct(scoped_source_setup_complete _ _ _ _ _ _ _ _ _ _ Scoped RowAgree SourceSetup)as[mapped[Mapped SetupAgree]].
 rewrite TargetSetup in Mapped;injection Mapped as <-.
 assert(ColumnAgree:environments_agree_in_scope(source_dot_scope bound inner_id carry_id)source_column target_dot).
 { eapply same_head_binding_preserves_scope with(first_ids:=[])(second_ids:=[carry_id])
    (first_values:=[])(second_values:=[value]);try eassumption.
   intros id[Below Missing]Member;cbn in Member;destruct Member as[Same|Impossible];[subst;apply Missing;cbn;auto|contradiction]. }
 assert(TargetInner:target_dot inner_id=Some(ScalarBinding(make_bits iw Index inner))).
 { eapply bind_runtime_values_preserves_existing;[exact TargetColumn|].
   eapply readonly_setup_preserves_existing;[exact Readonly|exact TargetSetup|].
   eapply bind_runtime_values_preserves_existing;[exact TargetRow|exact Inner]. }
 assert(TargetCarry:target_dot carry_id=Some value)by(eapply bind_two_values_second;exact TargetColumn).
 eapply finish_delayed_source_bindings;[exact ColumnAgree|exact SourceDot|].
 cbn[lookup_bindings];rewrite TargetInner,TargetCarry;reflexivity.
Qed.
Theorem actual_source_and_member_dot_same_results : forall bound row_id column_id inner_id carry_id row_argument setup body
 source_fuel target_fuel iw cfg context source_root target_root source_row target_row source_setup target_setup source_column source_dot target_dot
 row column inner value memory source_outputs target_outputs source_final target_final types,
 check_execution_context iw context=Returned tt->
 environments_agree_in_scope(source_dot_scope bound inner_id carry_id)source_root target_root->
 (bound<=row_argument)%nat->
 Forall(scoped_structured_instruction(source_dot_scope bound inner_id carry_id))setup->
 forallb readonly_setup_instructionb setup=true->bounded_structured_regionb bound body=true->
 target_root inner_id=Some(ScalarBinding(make_bits iw Index inner))->
 bind_runtime_values source_root[row_id][ScalarBinding(make_bits iw Index row)]=Returned source_row->
 bind_runtime_values target_root[row_id;row_argument][ScalarBinding(make_bits iw Index row);value]=Returned target_row->
 eval_readonly_setup iw cfg context setup source_row memory=Returned(source_setup,memory)->
 eval_readonly_setup iw cfg context setup target_row memory=Returned(target_setup,memory)->
 bind_runtime_values source_setup[column_id][ScalarBinding(make_bits iw Index column)]=Returned source_column->
 bind_runtime_values target_setup[column_id;carry_id][ScalarBinding(make_bits iw Index column);value]=Returned target_dot->
 bind_runtime_values source_column[inner_id;carry_id][ScalarBinding(make_bits iw Index inner);value]=Returned source_dot->
 eval_region_in_context source_fuel iw cfg context YieldExit types body source_dot memory=Returned(source_outputs,source_final)->
 eval_region_in_context target_fuel iw cfg context YieldExit types body target_dot memory=Returned(target_outputs,target_final)->
 source_outputs=target_outputs/\source_final=target_final.
Proof.
 intros bound row_id column_id inner_id carry_id row_argument setup body source_fuel target_fuel iw cfg context
 source_root target_root source_row target_row source_setup target_setup source_column source_dot target_dot row column inner value memory
 source_outputs target_outputs source_final target_final types Context Agree Argument Scoped Readonly Body Inner SourceRow TargetRow
 SourceSetup TargetSetup SourceColumn TargetColumn SourceDot SourceRun TargetRun.
 eapply bounded_structured_region_joint_completion with(bound:=bound);[exact Context| |exact Body|exact SourceRun|exact TargetRun].
 eapply actual_source_and_member_dot_environments;try eassumption.
Qed.
