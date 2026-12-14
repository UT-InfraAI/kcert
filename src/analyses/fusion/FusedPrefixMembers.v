(** Read the truth binding and both members from the admitted source prefix. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedSourceCompletion fusion.FusedPhaseProgram fusion.FusedSetupFrames prefix.PurePrefix execution.StructuredInstructionChain execution.StructuredBindingFrame base.BoundedEnvironment execution.BoundedStructured base.BoundedBindingDomain.
Import ListNotations.
Lemma fusion_original_truth_facts : forall fuel iw cfg context truth env memory local final,
 check_execution_context iw context=Returned tt->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (fusion_source_truth truth)env memory=Returned(local,final)->
 final=memory /\ lookup_scalar local truth=Returned(Bits(Integer W1)1%Z).
Proof.
 intros fuel iw cfg context truth env memory local final Context Execute.
 rewrite(pure_instruction_memory_independent iw cfg context fuel(eval_region_in_context fuel iw cfg context)(fusion_source_truth truth)env memory eq_refl)in Execute.
 destruct(eval_pure_instruction iw context(fusion_source_truth truth)env)as[after|reason| |reason|reason]eqn:Pure;
 cbn[bind_execution]in Execute;try discriminate.
 injection Execute as <- <-;split;[reflexivity|].
 unfold eval_pure_instruction,fusion_source_truth in Pure;rewrite Context in Pure;cbn[bind_execution lookup_scalars]in Pure.
 change(bind_fresh env truth(ScalarBinding(Bits(Integer W1)1%Z))=Returned after)in Pure.
 unfold lookup_scalar;rewrite(bind_fresh_lookup _ _ _ _ Pure);reflexivity.
Qed.

Theorem completed_fusion_prefix_members : forall fuel bound phase iw cfg context env memory final,
 check_execution_context iw context=Returned tt->fusion_environment_bounded bound env->(fusion_phase_truth phase<bound)%nat->
 eval_region_in_context fuel iw cfg context ReturnExit[]
 (fold_right RegionDo(RegionEnd ReturnExit[])(fusion_source_truth(fusion_phase_truth phase)::fusion_phase_prefix phase))env memory=Returned([],final)->
 exists seed_fuel first_fuel second_fuel parent middle,
 eval_instruction_in_context iw cfg context seed_fuel(eval_region_in_context seed_fuel iw cfg context)
 (fusion_source_truth(fusion_phase_truth phase))env memory=Returned(parent,memory)/\
 lookup_scalar parent(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)/\fusion_environment_bounded bound parent/\
 eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)
 (fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase))parent memory=Returned(parent,middle)/\
 eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)
 (fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase))parent middle=Returned(parent,final).
Proof.
 intros fuel bound phase iw cfg context env memory final Context Bounded TruthBound Execute.
 cbn[fusion_phase_prefix fold_right]in Execute.
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context Execute)
 as[seed_fuel[parent[seed_memory[Seed Tail]]]].
 destruct(fusion_original_truth_facts _ _ _ _ _ _ _ _ _ Context Seed)as[Same Truth];subst seed_memory.
 assert(ParentBound:fusion_environment_bounded bound parent).
 { eapply bounded_instruction_absent_above;[|exact Bounded|exact Seed].
   unfold fusion_source_truth,bounded_structured_instruction,identities_below;cbn[structured_instruction_identities];constructor;[exact TruthBound|constructor]. }
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context Tail)
 as[first_fuel[first_env[middle[First Following]]]].
 destruct(completed_private_scope_source_body _ _ _ _ _ _ _ _ _ _ Context Truth First)as[Same FirstBody];subst first_env.
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context Following)
 as[second_fuel[second_env[after[Second End]]]].
 destruct(completed_private_scope_source_body _ _ _ _ _ _ _ _ _ _ Context Truth Second)as[Same SecondBody];subst second_env.
 assert(Same:after=final).
 { destruct second_fuel;cbn[eval_region_in_context]in End;rewrite Context in End;cbn[bind_execution]in End;try discriminate.
   cbn[lookup_bindings check_runtime_region_result check_typed_region_result runtime_arguments_check bind_execution]in End.
   injection End as Equal;exact Equal. }
 subst after;exists seed_fuel,first_fuel,second_fuel,parent,middle;repeat split;assumption.
Qed.
