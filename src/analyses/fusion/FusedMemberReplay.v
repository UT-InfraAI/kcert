(** Replay a source member under additional private bindings. The source suffix
    supplies the exact memory events for the fallback branch. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import fusion.FusedSourceDecode execution.StructuredInstructionChain base.BoundedEnvironment execution.BoundedStructured scheduling.ScopedIdentityAgreement scheduling.ScopedIdentityExecution scheduling.ScopedObservedPaths scheduling.WorkgroupScopedThread coalesce.CoalescedControlTransport scheduling.WorkgroupMemoryContext readonly.ReadonlyRegion prefix.InferredPrefixTrail scheduling.ThreadFragmentContext fusion.FusedSetupFrames.
From Kcert.Analyses Require Import fusion.FusedMemberObserved.
Import ListNotations.

Theorem fusion_scoped_chain_replay : forall fuel iw cfg context instructions parent memory local final bound,
 completed_instruction_chain fuel iw cfg context instructions parent memory local final->
 Forall(bounded_structured_instruction bound)instructions->forall candidate,
 environments_agree_below bound parent candidate->exists after,
 completed_instruction_chain fuel iw cfg context instructions candidate memory after final /\
 environments_agree_below bound local after.
Proof.
 intros fuel iw cfg context instructions parent memory local final bound Chain;induction Chain;
 intros Bounds candidate Agree.
 - exists candidate;split;[constructor|exact Agree].
 - inversion Bounds as[|? ? Head Tail];subst.
   destruct(scoped_instruction_complete(fun id=>(id<bound)%nat)iw cfg context fuel
   (eval_region_in_context fuel iw cfg context)(eval_region_in_context fuel iw cfg context)
   head env candidate memory local state Head Agree
   ltac:(unfold scoped_region_runners;intros;eapply scoped_region_complete;eassumption)H)as[mapped[Execute Related]].
   destruct(IHChain Tail mapped Related)as[after[Rest Final]].
   exists after;split;[econstructor;eassumption|exact Final].
Qed.

Theorem fusion_scoped_instruction_replay : forall fuel iw cfg context instruction parent memory local final bound candidate,
 bounded_structured_instruction bound instruction->environments_agree_below bound parent candidate->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction parent memory=Returned(local,final)->
 exists after,eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction candidate memory=Returned(after,final)/\
 environments_agree_below bound local after.
Proof. intros;eapply scoped_instruction_complete;[exact H|exact H0| |exact H1].
 unfold scoped_region_runners;intros;eapply scoped_region_complete;eassumption. Qed.

Theorem fusion_scoped_void_events_replay : forall bound iw cfg context body parent memory final events candidate,
 workgroup_scoped_checkb bound(seq 0 bound)body=true->
 check_execution_context iw context=Returned tt->memory_nonprivate_domains memory->
 environments_agree_below bound parent candidate->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[]body parent FinishThread)memory ThreadFinished final events->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[]body candidate FinishThread)memory ThreadFinished final events.
Proof.
 intros bound iw cfg context body parent memory final events candidate Scoped Context Domains Agree Path.
 assert(Related:workgroup_scoped_controls bound(seq 0 bound)
 (ThreadRunning YieldExit[]body parent FinishThread)(ThreadRunning YieldExit[]body candidate FinishThread)).
 { constructor;[apply workgroup_scoped_check_sound;exact Scoped| |constructor].
   intros id Member;apply Agree;apply in_seq in Member;lia. }
 destruct(scoped_observed_path_transport _ _ _ _ _ _ _ _ _ _ Path Context _ Domains Related)
 as[after[Run[Finished Safe]]].
 assert(End:after=ThreadFinished).
 { apply(proj1(workgroup_scoped_finished_equivalent _ _ _ _ Finished));reflexivity. }
 subst after;exact Run.
Qed.

Theorem completed_fusion_member_replay : forall outer_fuel inner_fuel loop_fuel iw cfg context truth member
 parent outer inner loop_env memory final suffix_events bound candidate,
 check_execution_context iw context=Returned tt->
 lookup_scalar parent truth=Returned(Bits(Integer W1)1%Z)->(truth<bound)%nat->
 environments_agree_below bound parent candidate->memory_nonprivate_domains memory->
 Forall(bounded_structured_instruction bound)(fusion_member_outer_setup member)->
 Forall(bounded_structured_instruction bound)(fusion_member_inner_setup member)->
 bounded_structured_instruction bound(fusion_member_loop member)->
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])(fusion_member_outer_setup member))=true->
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])(fusion_member_inner_setup member))=true->
 readonly_instructionb(fusion_member_loop member)=true->
 workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix member)=true->
 fragment_void_rootb YieldExit(fusion_member_suffix member)=true->
 completed_instruction_chain outer_fuel iw cfg context(fusion_member_outer_setup member)parent memory outer memory->
 completed_instruction_chain inner_fuel iw cfg context(fusion_member_inner_setup member)outer memory inner memory->
 eval_instruction_in_context iw cfg context loop_fuel(eval_region_in_context loop_fuel iw cfg context)
 (fusion_member_loop member)inner memory=Returned(loop_env,memory)->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[](fusion_member_suffix member)loop_env FinishThread)memory
 ThreadFinished final suffix_events->
 exists events,write_trail events=write_trail suffix_events /\ forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(fusion_member_instruction truth member)following)candidate rest)memory
 (ThreadRunning expected types following candidate rest)final events.
Proof.
 intros outer_fuel inner_fuel loop_fuel iw cfg context truth member parent outer inner loop_env memory final suffix_events bound candidate
 Context Truth TruthBound Agree Domains OuterBound InnerBound LoopBound OuterRead InnerRead LoopRead Scoped Void Outer Inner Loop Suffix.
 destruct(fusion_scoped_chain_replay _ _ _ _ _ _ _ _ _ _ Outer OuterBound candidate Agree)
 as[mapped_outer[MappedOuter OuterAgree]].
 destruct(fusion_scoped_chain_replay _ _ _ _ _ _ _ _ _ _ Inner InnerBound mapped_outer OuterAgree)
 as[mapped_inner[MappedInner InnerAgree]].
 destruct(fusion_scoped_instruction_replay _ _ _ _ _ _ _ _ _ _ _ LoopBound InnerAgree Loop)
 as[mapped_loop[MappedLoop LoopAgree]].
 pose proof(fusion_scoped_void_events_replay _ _ _ _ _ _ _ _ _ _ Scoped Context Domains LoopAgree Suffix)as MappedSuffix.
 eapply completed_fusion_member_observed;[exact Context| |exact OuterRead|exact InnerRead|exact LoopRead|exact Void|
 exact MappedOuter|exact MappedInner|exact MappedLoop|exact MappedSuffix].
 rewrite<-(bounded_lookup_scalar _ _ _ _ Agree TruthBound);exact Truth.
Qed.
