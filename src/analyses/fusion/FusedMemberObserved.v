(** A source member executes its readonly setup and loop before its publication.
    Private scopes restore the caller environment after the complete path. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import fusion.FusedSourceDecode execution.StructuredInstructionChain readonly.ReadonlyRegion readonly.ReadonlyObservedPaths scheduling.GuardedObservedPaths prefix.InferredPrefixTrail scheduling.ScopedObservedPaths scheduling.ThreadFragmentContext prefix.PurePrefix fusion.FusedProgramObserved execution.StructuredBindingFrame execution.IterationFootprints fusion.FusedSetupFrames.
Import ListNotations.

Lemma fusion_readonly_primitive_prefix : forall instructions,
 forallb readonly_primitiveb instructions=true->
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])instructions)=true.
Proof.
 intros instructions Read;apply fusion_readonly_fold;[|reflexivity].
 apply forallb_forall;intros instruction Member.
 apply forallb_forall with(x:=instruction)in Read;[|exact Member].
 destruct instruction;cbn[readonly_primitiveb]in Read;try discriminate;reflexivity.
Qed.

Theorem completed_fusion_member_observed : forall outer_fuel inner_fuel loop_fuel iw cfg context truth member
 parent outer inner loop_env memory final suffix_events,
 check_execution_context iw context=Returned tt->
 lookup_scalar parent truth=Returned(Bits(Integer W1)1%Z)->
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])(fusion_member_outer_setup member))=true->
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])(fusion_member_inner_setup member))=true->
 readonly_instructionb(fusion_member_loop member)=true->
 fragment_void_rootb YieldExit(fusion_member_suffix member)=true->
 completed_instruction_chain outer_fuel iw cfg context(fusion_member_outer_setup member)parent memory outer memory->
 completed_instruction_chain inner_fuel iw cfg context(fusion_member_inner_setup member)outer memory inner memory->
 eval_instruction_in_context iw cfg context loop_fuel(eval_region_in_context loop_fuel iw cfg context)
 (fusion_member_loop member)inner memory=Returned(loop_env,memory)->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[](fusion_member_suffix member)loop_env FinishThread)memory
 ThreadFinished final suffix_events->
 exists events,write_trail events=write_trail suffix_events /\ forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(fusion_member_instruction truth member)following)parent rest)memory
 (ThreadRunning expected types following parent rest)final events.
Proof.
 intros outer_fuel inner_fuel loop_fuel iw cfg context truth member parent outer inner loop_env memory final suffix_events
 Context Truth OuterRead InnerRead LoopRead SuffixVoid Outer Inner Loop Suffix.
 destruct(completed_readonly_prefix_events _ _ _ _ _ _ _ _ Context OuterRead Outer)as[outer_events[OuterWrites OuterPath]].
 destruct(completed_readonly_prefix_events _ _ _ _ _ _ _ _ Context InnerRead Inner)as[inner_events[InnerWrites InnerPath]].
 destruct(completed_readonly_instruction_events _ _ _ _ _ _ _ _ Context LoopRead Loop)as[loop_events[LoopWrites LoopPath]].
 assert(OuterTruth:lookup_scalar outer truth=Returned(Bits(Integer W1)1%Z)).
 { unfold lookup_scalar in Truth|-*.
   destruct(parent truth)as[binding|]eqn:Known;[|discriminate].
   rewrite(fusion_chain_existing _ _ _ _ _ _ _ _ _ Outer _ _ Known);exact Truth. }
 assert(InnerBody:observed_thread_path iw cfg context
 (ThreadRunning YieldExit[](fusion_member_inner_region member)outer FinishThread)memory
 ThreadFinished final(inner_events++loop_events++suffix_events)).
 { unfold fusion_member_inner_region.
   eapply observed_path_append;[apply InnerPath|].
   eapply observed_path_append;[apply LoopPath|exact Suffix]. }
 assert(InnerScope:forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(private_void_scope truth(fusion_member_inner_region member))following)outer rest)memory
 (ThreadRunning expected types following outer rest)final(inner_events++loop_events++suffix_events)).
 { intros;unfold private_void_scope;eapply observed_void_branch_complete with(selected:=true);
   [exact Context|exact OuterTruth| |exact InnerBody].
   unfold fusion_member_inner_region;apply fragment_void_root_fold;exact SuffixVoid. }
 assert(End:observed_thread_path iw cfg context(ThreadRunning YieldExit[](RegionEnd YieldExit[])outer FinishThread)final
 ThreadFinished final []).
 { eapply ObservedThreadStep with(observation:=None)(events:=[]);[unfold step_thread;rewrite Context;reflexivity|reflexivity|constructor]. }
 assert(OuterBody:observed_thread_path iw cfg context
 (ThreadRunning YieldExit[](fusion_member_outer_region truth member)parent FinishThread)memory
 ThreadFinished final(outer_events++inner_events++loop_events++suffix_events)).
 { unfold fusion_member_outer_region.
   eapply observed_path_append;[apply OuterPath|].
   rewrite<-(app_nil_r(inner_events++loop_events++suffix_events)).
   eapply observed_path_append;[apply InnerScope|exact End]. }
 exists(outer_events++inner_events++loop_events++suffix_events);split.
 - unfold write_trail in *;repeat rewrite filter_app;rewrite OuterWrites,InnerWrites,LoopWrites;reflexivity.
 - intros;unfold fusion_member_instruction,private_void_scope.
   eapply observed_void_branch_complete with(selected:=true);[exact Context|exact Truth| |exact OuterBody].
   unfold fusion_member_outer_region;apply fragment_void_root_fold;reflexivity.
Qed.
