(** Actual publication cast, final flag test, and lazy branch dispatch. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotTailExecution halfdot.HalfDotExecution prefix.PrefixExecution execution.StructuredBindingFrame.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
Import ListNotations.
Lemma leader_checked_branch_result : forall iw types outcome values memory,
 check_runtime_region_result iw types outcome=Returned(values,memory)->outcome=Returned(values,memory).
Proof.
 intros iw types outcome values memory Checked;destruct outcome as[[bindings state]|reason| |reason|reason];
 unfold check_runtime_region_result,check_typed_region_result in Checked;cbn[bind_execution]in Checked;try discriminate.
 destruct(runtime_arguments_check iw types bindings);[|discriminate];inversion Checked;reflexivity.
Qed.
Theorem actual_leader_publication_unsigned_cast : forall iw cfg context fuel run env memory result_id flag_id flag local final,
 env flag_id=Some(guarded_dot_flag_binding flag)->
 eval_instruction_in_context iw cfg context fuel run
 (ScalarInstruction result_id leader_flag_extend_operation[flag_id])env memory=Returned(local,final)->
 local result_id=Some(leader_flag_binding flag) /\final=memory.
Proof.
 intros iw cfg context fuel run env memory result_id flag_id flag local final Known Execute.
 destruct(scalar_instruction_execution_result _ _ _ _ _ _ _ _ _ _ _ _ Execute)as[Memory[args[value[Lookup[Eval Bind]]]]].
 cbn[lookup_scalars]in Lookup;rewrite Known in Lookup;cbn[bind_execution]in Lookup;inversion Lookup;subst args.
 rewrite leader_flag_extend_exact in Eval;inversion Eval;subst value;split;[eapply bind_fresh_lookup;exact Bind|exact Memory].
Qed.
Theorem actual_leader_collective_flag_test : forall iw cfg context fuel run env memory result_id flag_id one_id flag local final,
 env flag_id=Some(leader_flag_binding flag)->env one_id=Some(leader_flag_binding true)->
 eval_instruction_in_context iw cfg context fuel run
 (ScalarInstruction result_id leader_flag_test_operation[flag_id;one_id])env memory=Returned(local,final)->
 local result_id=Some(guarded_dot_flag_binding flag) /\final=memory.
Proof.
 intros iw cfg context fuel run env memory result_id flag_id one_id flag local final Known One Execute.
 destruct(scalar_instruction_execution_result _ _ _ _ _ _ _ _ _ _ _ _ Execute)as[Memory[args[value[Lookup[Eval Bind]]]]].
 unfold leader_flag_binding in Known,One.
 pose proof(lookup_two_scalars_known _ _ _ _ _ _ Known One Lookup)as Args;subst args.
 rewrite leader_flag_test_exact in Eval;inversion Eval;subst value;split;[eapply bind_fresh_lookup;exact Bind|exact Memory].
Qed.
Definition leader_selected_branch(flag:bool)(yes no:structured_region) := if flag then yes else no.
Theorem actual_leader_guarded_if_dispatch : forall iw cfg context fuel env memory condition result_ids types yes no flag local final,
 env condition=Some(guarded_dot_flag_binding flag)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (IfInstruction condition result_ids types yes no)env memory=Returned(local,final)->
 exists values,
 eval_region_in_context fuel iw cfg context YieldExit types(leader_selected_branch flag yes no)env memory=Returned(values,final) /\
 bind_runtime_values env result_ids values=Returned local.
Proof.
 intros iw cfg context fuel env memory condition result_ids types yes no flag local final Known Execute.
 unfold eval_instruction_in_context in Execute.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 unfold lookup_scalar in Execute;rewrite Known in Execute;cbn[bind_execution guarded_dot_flag_binding]in Execute.
 unfold eval_runtime_if in Execute.
 destruct flag;[rewrite eval_typed_if_true in Execute|rewrite eval_typed_if_false in Execute].
 all:unfold bind_instruction_results in Execute.
 all:destruct(check_typed_region_result(runtime_arguments_check iw types)
 (eval_region_in_context fuel iw cfg context YieldExit types _ env memory))
 as[[values state]|reason| |reason|reason]eqn:Branch;cbn[bind_execution]in Execute;try discriminate.
 all:destruct(bind_runtime_values env result_ids values)as[bound|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Execute;try discriminate.
 all:inversion Execute;subst bound state;exists values;split.
 all:try exact Bind.
 all:eapply leader_checked_branch_result;exact Branch.
Qed.
Theorem actual_leader_test_then_lazy_dispatch : forall iw cfg context test_fuel branch_fuel env memory condition flag_id one_id result_ids types yes no flag
 after_test local final,
 env flag_id=Some(leader_flag_binding flag)->env one_id=Some(leader_flag_binding true)->
 eval_instruction_in_context iw cfg context test_fuel(eval_region_in_context test_fuel iw cfg context)
 (ScalarInstruction condition leader_flag_test_operation[flag_id;one_id])env memory=Returned(after_test,memory)->
 eval_instruction_in_context iw cfg context branch_fuel(eval_region_in_context branch_fuel iw cfg context)
 (IfInstruction condition result_ids types yes no)after_test memory=Returned(local,final)->
 exists values,
 eval_region_in_context branch_fuel iw cfg context YieldExit types(leader_selected_branch flag yes no)after_test memory=Returned(values,final) /\
 bind_runtime_values after_test result_ids values=Returned local.
Proof.
 intros iw cfg context test_fuel branch_fuel env memory condition flag_id one_id result_ids types yes no flag after_test local final Known One Test Branch.
 destruct(actual_leader_collective_flag_test _ _ _ _ _ _ _ _ _ _ _ _ _ Known One Test)as[Condition Memory].
 eapply actual_leader_guarded_if_dispatch;eassumption.
Qed.
