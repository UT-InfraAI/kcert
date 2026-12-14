(** Publication scopes replay original effects and retain the enclosing SSA
    environment. A private fused phase reaches the original continuation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedExecution execution.StructuredBodyCorrespondence execution.ScopedRegionApplication execution.ScopedRegionChecks rewrite.ScalarReplayFacts execution.StructuredFuelMonotonicity prefix.StructuredPrefixThreads.
From Kcert.Analyses Require Import execution.StructuredInstructionChain.
Import ListNotations.

Definition scoped_publication_checksb bound arguments(input_types:list runtime_type)body:=
 Nat.eqb(length arguments)(length input_types)&&replay_id_uniqueb arguments&&
 forallb(fun id=>Nat.ltb id bound)arguments&&bounded_structured_regionb bound body.
Record checked_scoped_publication bound arguments input_types body:={
 scoped_publication_checked:scoped_publication_checksb bound arguments input_types body=true}.
Definition certify_scoped_publication bound arguments input_types body:
 option(checked_scoped_publication bound arguments input_types body).
Proof.
 destruct(scoped_publication_checksb bound arguments input_types body)eqn:Check;
 [exact(Some{|scoped_publication_checked:=Check|})|exact None].
Defined.
Theorem scoped_publication_checks_sound:forall bound arguments input_types body,
 scoped_publication_checksb bound arguments input_types body=true->
 length arguments=length input_types/\NoDup arguments/\identities_below bound arguments/\
 bounded_structured_regionb bound body=true.
Proof.
 intros bound arguments input_types body Check;unfold scoped_publication_checksb in Check;
 repeat rewrite Bool.andb_true_iff in Check;destruct Check as[[[Arity Unique]Below]Body].
 split;[apply Nat.eqb_eq;exact Arity|];split;[apply replay_id_uniqueb_spec;exact Unique|];split;[|exact Body].
 apply Forall_forall;intros id Member;apply forallb_forall with(x:=id)in Below;[apply Nat.ltb_lt;exact Below|exact Member].
Qed.

Theorem checked_scoped_publication_actual:forall fuel bound iw cfg context condition arguments input_types operands body
 source_parent source_local candidate_parent memory values final,
 scoped_publication_checksb bound arguments input_types body=true->
 check_execution_context iw context=Returned tt->environments_agree_below bound source_parent candidate_parent->
 bind_runtime_values source_parent arguments values=Returned source_local->
 lookup_scalar candidate_parent condition=Returned(Bits(Integer W1)1%Z)->
 lookup_bindings candidate_parent operands=Returned values->runtime_arguments_check iw input_types values=true->
 eval_region_in_context fuel iw cfg context YieldExit[]body source_local memory=Returned([],final)->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)
 (scoped_region_application condition arguments input_types operands[][]body[])candidate_parent memory=Returned(candidate_parent,final).
Proof.
 intros fuel bound iw cfg context condition arguments input_types operands body source_parent source_local candidate_parent memory values final
 Checked Context Agree Bind Condition Lookup Types Execute.
 destruct(scoped_publication_checks_sound _ _ _ _ Checked)as[Arity[Unique[Below Body]]].
 eapply scoped_original_instruction_application;
 [exact Context|exact Agree|exact Below|exact Body|exact Bind|exact Condition|exact Lookup|exact Types|exact Execute|reflexivity].
Qed.

Theorem scoped_publication_preserves_all_parent_bindings:forall iw cfg context fuel run condition arguments input_types operands body env memory local final,
 eval_instruction_in_context iw cfg context fuel run
 (scoped_region_application condition arguments input_types operands[][]body[])env memory=Returned(local,final)->local=env.
Proof.
 intros iw cfg context fuel run condition arguments input_types operands body env memory local final Execute.
 unfold scoped_region_application,eval_instruction_in_context in Execute.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_scalar env condition)as[value|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 unfold bind_instruction_results in Execute.
 destruct(eval_runtime_if iw[]value _ _ memory)as[[values state]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct values;cbn[bind_runtime_values]in Execute;[injection Execute as Equal Memory;exact(eq_sym Equal)|discriminate].
Qed.

Theorem completed_joint_and_publications:forall fuel iw cfg context joint first second env memory local published final,
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)joint env memory=Returned(local,memory)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)first local memory=Returned(local,published)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)second local published=Returned(local,final)->
 completed_instruction_chain fuel iw cfg context[joint;first;second]env memory local final.
Proof. intros;repeat econstructor;eassumption. Qed.

Theorem private_fused_phase_actual:forall fuel iw cfg context condition joint first second env memory local published final,
 check_execution_context iw context=Returned tt->lookup_scalar env condition=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)joint env memory=Returned(local,memory)->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)first local memory=Returned(local,published)->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)second local published=Returned(local,final)->
 eval_instruction_in_context iw cfg context(S fuel+3)(eval_region_in_context(S fuel+3)iw cfg context)
 (private_void_scope condition(RegionDo joint(RegionDo first(RegionDo second(RegionEnd YieldExit[])))))env memory=Returned(env,final).
Proof.
 intros;eapply private_chain_scope_completed with(instructions:=[joint;first;second]);
 [exact H|exact H0|eapply completed_joint_and_publications;eassumption].
Qed.

Theorem private_fused_phase_reaches_original_cut:forall fuel iw cfg context condition joint first second env memory local published final expected types following rest,
 check_execution_context iw context=Returned tt->lookup_scalar env condition=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)joint env memory=Returned(local,memory)->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)first local memory=Returned(local,published)->
 eval_instruction_in_context iw cfg context(S fuel)(eval_region_in_context(S fuel)iw cfg context)second local published=Returned(local,final)->
 thread_execution iw cfg context
 (ThreadRunning expected types(RegionDo(private_void_scope condition
 (RegionDo joint(RegionDo first(RegionDo second(RegionEnd YieldExit[])))))following)env rest)memory
 (ThreadRunning expected types following env rest)final.
Proof.
 intros;eapply actual_instruction_thread_execution;[exact H|eapply private_fused_phase_actual;eassumption].
Qed.
