(** Construct both generated branches from the completed source members.
    Readonly input framing justifies moving the second reduction before stores. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedSourceCompletion fusion.FusedPhaseProgram fusion.FusedSetupLayout fusion.FusedGeneratedSetup fusion.FusedSetupFrames fusion.FusedSetupExports fusion.FusedJointSource fusion.FusedPublicationArguments fusion.FusedProgramObserved fusion.FusedControlTypes prefix.CompleteFusedPrefix execution.StructuredInstructionChain readonly.ReadonlyRegion prefix.PurePrefix base.BoundedEnvironment execution.BoundedStructured prefix.InferredPrefixTrail scheduling.ScopedObservedPaths scheduling.WorkgroupScopedThread scheduling.WorkgroupMemoryContext scheduling.ThreadFragmentContext readonly.ReadonlyFixedViews execution.RuntimeResultReadFrames execution.StructuredFuelMonotonicity execution.ScopedPairedRegion execution.StructuredBindingFrame tiling.TiledRuntimeCallbacks readonly.ReadonlyGuardTotality prefix.PendingPrefixInitialization.
From Kcert.Analyses Require Import fusion.FusedMemberObserved fusion.FusedMemberReplay fusion.FusedSourcePaths fusion.FusedSetupCompletion.
From Kcert.Analyses Require Import fusion.FusedCompleteSourcePrefix scheduling.GuardedObservedPaths.
Import ListNotations.

Definition fusion_prefix_with_joint bound phase joint:=private_void_scope(fusion_phase_truth phase)
 (fold_right RegionDo(RegionDo(IfInstruction(snd(fusion_phase_guard bound phase))[][]
 (RegionDo joint(fold_right RegionDo(RegionEnd YieldExit[])(fusion_phase_publications bound phase)))(fusion_phase_fallback phase))
 (RegionEnd YieldExit[]))(fusion_phase_setup bound phase)).
Theorem generated_fusion_with_joint_fast_observed:forall setup_fuel joint_fuel bound phase joint iw cfg context parent prepared local memory final trails,
 fusion_phase_program_checkb bound phase=true->readonly_instructionb joint=true->
 check_execution_context iw context=Returned tt->lookup_scalar parent(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)->
 completed_instruction_chain setup_fuel iw cfg context(fusion_phase_setup bound phase)parent memory prepared memory->
 lookup_scalar prepared(snd(fusion_phase_guard bound phase))=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context joint_fuel(eval_region_in_context joint_fuel iw cfg context)
 joint prepared memory=Returned(local,memory)->
 source_publication_sequence bound(fusion_phase_truth phase)iw cfg context local(fusion_phase_publications bound phase)memory final trails->
 exists events,write_trail events=initial_pending_publications trails/\forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(fusion_prefix_with_joint bound phase joint)following)parent rest)memory
 (ThreadRunning expected types following parent rest)final events.
Proof.
 intros setup_fuel joint_fuel bound phase joint iw cfg context parent prepared local memory final trails Program Read Context Truth Setup Guard Joint Publications.
 unfold fusion_prefix_with_joint.
 eapply completed_guarded_fused_prefix_events;[exact Context|exact Truth| |exact Setup|exact Guard|exact Read|exact Joint|exact Publications].
 apply checked_fusion_program_setup_readonly;exact Program.
Qed.
Theorem generated_fusion_with_joint_fallback_observed:forall fuel bound phase joint iw cfg context parent prepared memory final events,
 fusion_phase_program_checkb bound phase=true->
 check_execution_context iw context=Returned tt->lookup_scalar parent(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)->
 completed_instruction_chain fuel iw cfg context(fusion_phase_setup bound phase)parent memory prepared memory->
 lookup_scalar prepared(snd(fusion_phase_guard bound phase))=Returned(Bits(Integer W1)0%Z)->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[](fusion_phase_fallback phase)prepared FinishThread)memory ThreadFinished final events->
 exists actual,write_trail actual=write_trail events/\forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(fusion_prefix_with_joint bound phase joint)following)parent rest)memory
 (ThreadRunning expected types following parent rest)final actual.
Proof.
 intros fuel bound phase joint iw cfg context parent prepared memory final events Program Context Truth Setup Guard Fallback.
 unfold fusion_prefix_with_joint.
 eapply completed_guarded_fallback_events;[exact Context|exact Truth| |exact Setup|exact Guard| |exact Fallback].
 - apply checked_fusion_program_setup_readonly;exact Program.
 - unfold fusion_phase_fallback;apply fragment_void_root_fold;reflexivity.
Qed.
Theorem completed_fusion_source_prefix_with_joint : forall bound phase first_fuel second_fuel iw cfg context parent memory middle final views joint,
 readonly_instructionb joint=true->
 (forall setup_fuel old_fuel original prepared after state,
 fusion_environment_bounded bound original->
 completed_instruction_chain setup_fuel iw cfg context(fusion_phase_setup bound phase)original state prepared state->
 lookup_scalar prepared(fusion_ids_truth(fusion_phase_ids bound phase))=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context old_fuel(eval_region_in_context old_fuel iw cfg context)
 (fusion_joint_instruction bound phase)prepared state=Returned(after,state)->
 exists candidate_fuel,eval_instruction_in_context iw cfg context candidate_fuel(eval_region_in_context candidate_fuel iw cfg context)
 joint prepared state=Returned(after,state))->
 fusion_phase_program_checkb bound phase=true->fusion_setup_layout_facts bound phase->
 fusion_member_checkb bound(fusion_phase_first phase)=true->fusion_member_checkb bound(fusion_phase_second phase)=true->
 bounded_structured_instruction bound(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase))->
 bounded_structured_instruction bound(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase))->
 workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_first phase))=true->
 workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_second phase))=true->
 fixed_views_instructionb views(fusion_member_loop(fusion_phase_second phase))=true->
 result_ids_disjointb views(runtime_prefix_result_ids(fusion_member_setup(fusion_phase_second phase)))=true->
 fixed_views_memory_agree views parent middle memory->
 check_execution_context iw context=Returned tt->memory_nonprivate_domains memory->
 lookup_scalar parent(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)->
 fusion_environment_bounded bound parent->
 eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)
 (fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase))parent memory=Returned(parent,middle)->
 eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)
 (fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase))parent middle=Returned(parent,final)->
 exists source_events candidate_events,
 write_trail source_events=write_trail candidate_events /\
 (forall expected types following rest,observed_thread_path iw cfg context
 (ThreadRunning expected types(fold_right RegionDo following(fusion_phase_prefix phase))parent rest)memory
 (ThreadRunning expected types following parent rest)final source_events) /\
 (forall expected types following rest,observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(fusion_prefix_with_joint bound phase joint)following)parent rest)memory
 (ThreadRunning expected types following parent rest)final candidate_events).
Proof.
 intros bound phase first_fuel second_fuel iw cfg context parent memory middle final views joint ReadJoint JointLaw
 Program Layout FirstCheck SecondCheck FirstBound SecondBound FirstScoped SecondScoped Fixed Separate InputFrame
 Context Domains Truth Bounded First Second.
 pose proof Program as ProgramFacts;unfold fusion_phase_program_checkb in ProgramFacts;repeat rewrite Bool.andb_true_iff in ProgramFacts.
 destruct ProgramFacts as[[[[FirstPure SecondPure]JointCheck]FirstPubCheck]SecondPubCheck].
 pose(FirstChecked := ({|checked_fusion_member_source:=fusion_phase_first phase;checked_fusion_member_exact:=eq_refl;checked_fusion_member_checks:=FirstCheck|}:
 checked_fusion_member bound(fusion_phase_truth phase)(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase)))).
 pose(SecondChecked := ({|checked_fusion_member_source:=fusion_phase_second phase;checked_fusion_member_exact:=eq_refl;checked_fusion_member_checks:=SecondCheck|}:
 checked_fusion_member bound(fusion_phase_truth phase)(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase)))).
 destruct(checked_member_source_evaluations _ _ _ FirstChecked _ _ _ _ _ _ _ Context Truth First)
 as[of1[if1[lf1[outer1[inner1[loop1[Outer1[Inner1[Loop1 Suffix1]]]]]]]]].
 destruct(checked_member_source_evaluations _ _ _ SecondChecked _ _ _ _ _ _ _ Context Truth Second)
 as[of2[if2[lf2[outer2[inner2[loop2[Outer2[Inner2[Loop2 Suffix2]]]]]]]]].
 cbn[FirstChecked]in Outer1,Inner1,Loop1,Suffix1;cbn[SecondChecked]in Outer2,Inner2,Loop2,Suffix2.
 destruct(fusion_member_readonly_facts _ _ FirstCheck)as[OuterRead1[InnerRead1[LoopRead1 Void1]]].
 destruct(fusion_member_readonly_facts _ _ SecondCheck)as[OuterRead2[InnerRead2[LoopRead2 Void2]]].
 destruct(fusion_member_identity_bounds _ _ _ FirstBound)as[OuterBound1[InnerBound1 LoopBound1]].
 destruct(fusion_member_identity_bounds _ _ _ SecondBound)as[OuterBound2[InnerBound2 LoopBound2]].
 destruct(fusion_source_suffix_observed _ _ _ _ _ _ _ _ Suffix1)as[pub1 Pub1Path].
 destruct(fusion_source_suffix_observed _ _ _ _ _ _ _ _ Suffix2)as[pub2 Pub2Path].
 assert(MiddleDomains:memory_nonprivate_domains middle).
 { eapply fusion_void_path_domains;[exact FirstScoped|exact Context|exact Domains|exact Pub1Path]. }
 destruct(completed_fusion_member_observed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 Context Truth OuterRead1 InnerRead1 LoopRead1 Void1 Outer1 Inner1 Loop1 Pub1Path)as[events1[Writes1 Path1]].
 destruct(completed_fusion_member_observed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 Context Truth OuterRead2 InnerRead2 LoopRead2 Void2 Outer2 Inner2 Loop2 Pub2Path)as[events2[Writes2 Path2]].
 assert(Source:forall expected types following rest,observed_thread_path iw cfg context
 (ThreadRunning expected types(fold_right RegionDo following(fusion_phase_prefix phase))parent rest)memory
 (ThreadRunning expected types following parent rest)final(events1++events2)).
 { intros;cbn[fusion_phase_prefix fold_right];eapply observed_path_append;[apply Path1|apply Path2]. }
 destruct(fusion_combined_setup _ _ _ _ _ _ _ _ _ _ Outer1 Inner1)as[sf1 Setup1].
 destruct(fusion_combined_setup _ _ _ _ _ _ _ _ _ _ Outer2 Inner2)as[sf2 Setup2].
 pose proof(fusion_source_loop_controls _ _ _ _ _ _ _ _ _ Context Loop1)as Controls1.
 pose proof(fusion_source_loop_controls _ _ _ _ _ _ _ _ _ Context Loop2)as Controls2.
 destruct(completed_fusion_setup bound phase sf1 sf2 iw cfg context parent memory middle memory inner1 inner2 Context Truth Bounded Layout FirstPure SecondPure
 Setup1 Setup2 Controls1 Controls2)
 as[setup_fuel[prepared[static1[static2[selected[Setup[Bind1[Bind2[Typed1[Typed2[Lookup1[Lookup2[Agree[Fresh[NewTruth Guard]]]]]]]]]]]]]]].
 destruct selected.
 - assert(Loop2Frame:fixed_views_memory_agree views inner2 middle memory).
   { eapply fusion_fixed_views_chain;[exact Context|exact Setup2|exact Separate|exact InputFrame]. }
   destruct(fixed_views_instruction_transport _ _ _ _ _ _ _ _ _ _ _ _ Fixed Loop2Frame
   ltac:(intros;eapply checked_fixed_views_region_transport;eassumption)Loop2)as[_ MovedLoop2].
   set(loop_fuel:=Nat.max lf1 lf2).
   assert(Left:eval_instruction_in_context iw cfg context loop_fuel(eval_region_in_context loop_fuel iw cfg context)
   (fusion_member_loop(fusion_phase_first phase))inner1 memory=Returned(loop1,memory)).
   { eapply instruction_complete_more_fuel with(first_fuel:=lf1);[unfold loop_fuel;lia| |exact Loop1].
     unfold completed_region_runner_refinement;intros;eapply region_complete_more_fuel with(first_fuel:=lf1);[unfold loop_fuel;lia|eassumption]. }
   assert(Right:eval_instruction_in_context iw cfg context loop_fuel(eval_region_in_context loop_fuel iw cfg context)
   (fusion_member_loop(fusion_phase_second phase))inner2 memory=Returned(loop2,memory)).
   { eapply instruction_complete_more_fuel with(first_fuel:=lf2);[unfold loop_fuel;lia| |exact MovedLoop2].
     unfold completed_region_runner_refinement;intros;eapply region_complete_more_fuel with(first_fuel:=lf2);[unfold loop_fuel;lia|eassumption]. }
   assert(Common:Forall(ReadonlyControlGuard.equal_control_bindings prepared)(fusion_phase_control_pairs bound phase)).
   { eapply completed_fusion_guard_common;[exact Context|exact Setup|exact Guard]. }
   destruct(generated_joint_from_source_loops loop_fuel bound phase iw cfg context parent prepared inner1 inner2 static1 static2 memory loop1 loop2
   Program FirstCheck SecondCheck Context Agree NewTruth Bind1 Bind2 Typed1 Typed2 Lookup1 Lookup2 Common
   ltac:(intros id Member;apply Fresh;unfold fusion_reserved_ids;cbn;cbn in Member;repeat rewrite in_app_iff in *;tauto)
   ltac:(intros id Member;apply Fresh;unfold fusion_reserved_ids;cbn;cbn in Member;repeat rewrite in_app_iff in *;tauto)
   ltac:(intros id Member;apply Fresh;unfold fusion_reserved_ids;cbn;cbn in Member;repeat rewrite in_app_iff in *;tauto)
   Left Right)as[out1[out2[after[Results1[Results2[Results[OutTyped1[OutTyped2 Joint]]]]]]]].
   assert(Frame:IterationFootprints.existing_bindings_preserved prepared after).
   { eapply bind_runtime_values_preserves_existing;exact Results. }
   assert(AfterAgree:environments_agree_below bound parent after).
   { eapply environments_agree_below_trans;[exact Agree|].
     eapply fresh_runtime_values_preserve_below;[|exact Results].
     apply Forall_forall;intros id Member.
     pose proof(fsl_reserved_above _ _ Layout)as Above;apply Forall_forall with(x:=id)in Above;[exact Above|].
     unfold fusion_reserved_ids;cbn;cbn in Member;repeat rewrite in_app_iff in *;tauto. }
   assert(AfterTruth:lookup_scalar after(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)).
   { rewrite<-(bounded_lookup_scalar _ _ _ _ AfterAgree(fsl_old_truth _ _ Layout));exact Truth. }
   destruct(fusion_joint_publication_readback _ _ _ _ _ _ _ OutTyped1 Results)as[Read1 Read2].
   assert(AfterLookup1:lookup_bindings after(fusion_ids_first_exports(fusion_phase_ids bound phase))=Returned static1).
   { eapply runtime_lookup_existing_frame;[exact Frame|exact Lookup1]. }
   assert(AfterLookup2:lookup_bindings after(fusion_ids_second_exports(fusion_phase_ids bound phase))=Returned static2).
   { eapply runtime_lookup_existing_frame;[exact Frame|exact Lookup2]. }
   destruct(generated_member_publication_plan lf1 bound(fusion_phase_truth phase)(fusion_phase_first phase)
   (fusion_ids_first_exports(fusion_phase_ids bound phase))(fusion_ids_first_results(fusion_phase_ids bound phase))
   iw cfg context parent inner1 loop1 after static1 out1 memory middle
   FirstPubCheck FirstScoped Void1 Domains Context AfterAgree Bind1 Results1 Typed1 OutTyped1 AfterLookup1 Read1 AfterTruth Suffix1)
   as[actual_pub1[PubPlan1 ActualPub1]].
   destruct(generated_member_publication_plan lf2 bound(fusion_phase_truth phase)(fusion_phase_second phase)
   (fusion_ids_second_exports(fusion_phase_ids bound phase))(fusion_ids_second_results(fusion_phase_ids bound phase))
   iw cfg context parent inner2 loop2 after static2 out2 middle final
   SecondPubCheck SecondScoped Void2 MiddleDomains Context AfterAgree Bind2 Results2 Typed2 OutTyped2 AfterLookup2 Read2 AfterTruth Suffix2)
   as[actual_pub2[PubPlan2 ActualPub2]].
   (* Reuse the same source observations for the source member paths. *)
   destruct(completed_fusion_member_observed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   Context Truth OuterRead1 InnerRead1 LoopRead1 Void1 Outer1 Inner1 Loop1 ActualPub1)as[actual_events1[ActualWrites1 ActualPath1]].
   destruct(completed_fusion_member_observed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   Context Truth OuterRead2 InnerRead2 LoopRead2 Void2 Outer2 Inner2 Loop2 ActualPub2)as[actual_events2[ActualWrites2 ActualPath2]].
   assert(Publications:source_publication_sequence bound(fusion_phase_truth phase)iw cfg context after
   (fusion_phase_publications bound phase)memory final[actual_pub1;actual_pub2]).
   { unfold fusion_phase_publications;econstructor;[exact PubPlan1|];econstructor;[exact PubPlan2|constructor]. }
   destruct(JointLaw setup_fuel _ parent prepared after memory Bounded Setup NewTruth Joint)as[candidate_fuel CandidateJoint].
   destruct(generated_fusion_with_joint_fast_observed setup_fuel candidate_fuel bound phase joint iw cfg context parent prepared after memory final
   [actual_pub1;actual_pub2]Program ReadJoint Context Truth Setup Guard CandidateJoint Publications)
   as[candidate_events[CandidateWrites CandidatePath]].
   exists(actual_events1++actual_events2),candidate_events;split.
   + rewrite write_trail_append,ActualWrites1,ActualWrites2,CandidateWrites;cbn[initial_pending_publications map concat];rewrite app_nil_r;reflexivity.
   + split;[intros;cbn[fusion_phase_prefix fold_right];eapply observed_path_append;[apply ActualPath1|apply ActualPath2]|exact CandidatePath].
 - destruct(completed_fusion_member_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   Context Truth(fsl_old_truth _ _ Layout)Agree Domains OuterBound1 InnerBound1 LoopBound1
   OuterRead1 InnerRead1 LoopRead1 FirstScoped Void1 Outer1 Inner1 Loop1 Pub1Path)as[fallback1[FallbackWrites1 FallbackPath1]].
   destruct(completed_fusion_member_replay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   Context Truth(fsl_old_truth _ _ Layout)Agree MiddleDomains OuterBound2 InnerBound2 LoopBound2
   OuterRead2 InnerRead2 LoopRead2 SecondScoped Void2 Outer2 Inner2 Loop2 Pub2Path)as[fallback2[FallbackWrites2 FallbackPath2]].
   assert(Fallback:observed_thread_path iw cfg context(ThreadRunning YieldExit[](fusion_phase_fallback phase)prepared FinishThread)memory
   ThreadFinished final(fallback1++fallback2)).
   { unfold fusion_phase_fallback;cbn[fusion_phase_prefix fold_right].
     eapply observed_path_append;[apply FallbackPath1|].
     rewrite<-(app_nil_r fallback2);eapply observed_path_append;[apply FallbackPath2|].
     eapply ObservedThreadStep with(observation:=None)(events:=[]);[unfold step_thread;rewrite Context;reflexivity|reflexivity|constructor]. }
   destruct(generated_fusion_with_joint_fallback_observed setup_fuel bound phase joint iw cfg context parent prepared memory final
   (fallback1++fallback2)Program Context Truth Setup Guard Fallback)
   as[candidate_events[CandidateWrites CandidatePath]].
   exists(events1++events2),candidate_events;split.
   + rewrite CandidateWrites,!write_trail_append,Writes1,Writes2,FallbackWrites1,FallbackWrites2;reflexivity.
   + split;[exact Source|exact CandidatePath].
Qed.
(** The generated program uses the fused joint instruction itself. *)
Theorem completed_fusion_source_prefix : forall bound phase first_fuel second_fuel iw cfg context parent memory middle final views,
 fusion_phase_program_checkb bound phase=true->fusion_setup_layout_facts bound phase->
 fusion_member_checkb bound(fusion_phase_first phase)=true->fusion_member_checkb bound(fusion_phase_second phase)=true->
 bounded_structured_instruction bound(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase))->
 bounded_structured_instruction bound(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase))->
 workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_first phase))=true->
 workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_second phase))=true->
 fixed_views_instructionb views(fusion_member_loop(fusion_phase_second phase))=true->
 result_ids_disjointb views(runtime_prefix_result_ids(fusion_member_setup(fusion_phase_second phase)))=true->
 fixed_views_memory_agree views parent middle memory->
 check_execution_context iw context=Returned tt->memory_nonprivate_domains memory->
 lookup_scalar parent(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)->
 fusion_environment_bounded bound parent->
 eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)
 (fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase))parent memory=Returned(parent,middle)->
 eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)
 (fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase))parent middle=Returned(parent,final)->
 exists source_events candidate_events,
 write_trail source_events=write_trail candidate_events /\
 (forall expected types following rest,observed_thread_path iw cfg context
 (ThreadRunning expected types(fold_right RegionDo following(fusion_phase_prefix phase))parent rest)memory
 (ThreadRunning expected types following parent rest)final source_events) /\
 (forall expected types following rest,observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(fusion_phase_private_prefix bound phase)following)parent rest)memory
 (ThreadRunning expected types following parent rest)final candidate_events).
Proof.
 intros bound phase first_fuel second_fuel iw cfg context parent memory middle final views Program Layout FirstCheck SecondCheck.
 assert(Read:readonly_instructionb(fusion_joint_instruction bound phase)=true).
 { pose proof FirstCheck as FirstFacts;pose proof SecondCheck as SecondFacts.
   unfold fusion_member_checkb in FirstFacts,SecondFacts;repeat rewrite Bool.andb_true_iff in FirstFacts,SecondFacts.
   apply fusion_joint_instruction_readonly;tauto. }
 exact(completed_fusion_source_prefix_with_joint bound phase first_fuel second_fuel iw cfg context parent memory middle final views
 (fusion_joint_instruction bound phase)Read(fun _ old_fuel _ _ _ _ _ _ _ Joint=>ex_intro _ old_fuel Joint)Program Layout FirstCheck SecondCheck).
Qed.
