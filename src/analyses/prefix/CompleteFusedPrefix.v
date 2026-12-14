(** A readonly joint loop and checked source publications form an actual prefix.
    The theorem covers any finite number of member publications. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail readonly.ReadonlyRegion base.BoundedEnvironment scheduling.ThreadFragmentContext scheduling.WorkgroupMemoryContext scheduling.WorkgroupScopedThread execution.ScopedRegionApplication publication.ScopedFusionPublication publication.ScopedPublicationEvents scheduling.ScopedObservedPaths execution.StructuredInstructionChain prefix.PendingPrefixInitialization.
From Kcert.Analyses Require Import readonly.ReadonlyObservedPaths scheduling.GuardedObservedPaths.
Import ListNotations.

Inductive source_publication_plan bound condition iw cfg context candidate memory final:
 structured_instruction->list byte_access_event->Prop:=
| SourcePublicationPlan:forall arguments input_types operands body source_parent source_local values events,
 scoped_publication_checksb bound arguments input_types body=true->
 workgroup_scoped_checkb bound(seq 0 bound)body=true->fragment_void_rootb YieldExit body=true->
 memory_nonprivate_domains memory->environments_agree_below bound source_parent candidate->
 bind_runtime_values source_parent arguments values=Returned source_local->
 lookup_scalar candidate condition=Returned(Bits(Integer W1)1%Z)->
 lookup_bindings candidate operands=Returned values->runtime_arguments_check iw input_types values=true->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[]body source_local FinishThread)memory ThreadFinished final events->
 source_publication_plan bound condition iw cfg context candidate memory final
 (scoped_region_application condition arguments input_types operands[][]body[])events.

Theorem source_publication_plan_actual:forall bound condition iw cfg context candidate memory final instruction events,
 source_publication_plan bound condition iw cfg context candidate memory final instruction events->
 check_execution_context iw context=Returned tt->forall expected types following rest,
 observed_thread_path iw cfg context(ThreadRunning expected types(RegionDo instruction following)candidate rest)memory
 (ThreadRunning expected types following candidate rest)final events.
Proof.
 intros bound condition iw cfg context candidate memory final instruction events Plan Context expected types following rest.
 destruct Plan;eapply checked_scoped_publication_events;eassumption.
Qed.

Inductive source_publication_sequence bound condition iw cfg context candidate:
 list structured_instruction->byte_memory->byte_memory->list(list byte_access_event)->Prop:=
| SourcePublicationSequenceEnd:forall memory,source_publication_sequence bound condition iw cfg context candidate[]memory memory[]
| SourcePublicationSequenceStep:forall instruction instructions memory middle final events trails,
 source_publication_plan bound condition iw cfg context candidate memory middle instruction events->
 source_publication_sequence bound condition iw cfg context candidate instructions middle final trails->
 source_publication_sequence bound condition iw cfg context candidate(instruction::instructions)memory final(events::trails).

Theorem source_publication_sequence_actual:forall bound condition iw cfg context candidate instructions memory final trails,
 source_publication_sequence bound condition iw cfg context candidate instructions memory final trails->
 check_execution_context iw context=Returned tt->forall expected types following rest,
 observed_thread_path iw cfg context(ThreadRunning expected types(fold_right RegionDo following instructions)candidate rest)memory
 (ThreadRunning expected types following candidate rest)final(concat trails).
Proof.
 intros bound condition iw cfg context candidate instructions memory final trails Plan;induction Plan;intros Context expected types following rest.
 - constructor.
 - cbn[fold_right concat];eapply observed_path_append;
   [eapply source_publication_plan_actual;[exact H|exact Context]|apply IHPlan;exact Context].
Qed.

Lemma write_trail_append:forall first second,write_trail(first++second)=write_trail first++write_trail second.
Proof. intros;apply filter_app. Qed.
Theorem write_trail_concat:forall trails,write_trail(concat trails)=initial_pending_publications trails.
Proof.
 induction trails;[reflexivity|cbn[concat initial_pending_publications map];rewrite write_trail_append,IHtrails;reflexivity].
Qed.
Theorem completed_fused_prefix_events:forall fuel bound condition iw cfg context joint publications parent local memory final trails,
 check_execution_context iw context=Returned tt->readonly_instructionb joint=true->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)joint parent memory=Returned(local,memory)->
 source_publication_sequence bound condition iw cfg context local publications memory final trails->
 exists events,write_trail events=initial_pending_publications trails/\
 observed_thread_path iw cfg context
 (ThreadRunning YieldExit[](RegionDo joint(fold_right RegionDo(RegionEnd YieldExit[])publications))parent FinishThread)memory
 ThreadFinished final events.
Proof.
 intros fuel bound condition iw cfg context joint publications parent local memory final trails Context Read Joint Publications.
 destruct(completed_readonly_instruction_events fuel iw cfg context joint parent memory local Context Read Joint)as[reads[NoWrites Reduction]].
 exists(reads++concat trails);split.
 - rewrite write_trail_append,NoWrites;apply write_trail_concat.
 - eapply observed_path_append;[apply Reduction|].
   rewrite<- (app_nil_r(concat trails));eapply observed_path_append.
   + eapply source_publication_sequence_actual;[exact Publications|exact Context].
   + eapply ObservedThreadStep with(observation:=None)(events:=[]);[unfold step_thread;rewrite Context;reflexivity|reflexivity|constructor].
Qed.

Theorem completed_guarded_fused_prefix_events:forall setup_fuel joint_fuel bound truth condition iw cfg context setup joint publications fallback
 parent prepared local memory final trails,
 check_execution_context iw context=Returned tt->lookup_scalar parent truth=Returned(Bits(Integer W1)1%Z)->
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])setup)=true->
 completed_instruction_chain setup_fuel iw cfg context setup parent memory prepared memory->
 lookup_scalar prepared condition=Returned(Bits(Integer W1)1%Z)->readonly_instructionb joint=true->
 eval_instruction_in_context iw cfg context joint_fuel(eval_region_in_context joint_fuel iw cfg context)joint prepared memory=Returned(local,memory)->
 source_publication_sequence bound truth iw cfg context local publications memory final trails->
 exists events,write_trail events=initial_pending_publications trails/\forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(private_void_scope truth
  (fold_right RegionDo(RegionDo(IfInstruction condition[][]
   (RegionDo joint(fold_right RegionDo(RegionEnd YieldExit[])publications))fallback)(RegionEnd YieldExit[]))setup))following)parent rest)memory
 (ThreadRunning expected types following parent rest)final events.
Proof.
 intros setup_fuel joint_fuel bound truth condition iw cfg context setup joint publications fallback parent prepared local memory final trails
 Context Truth SetupRead Setup Condition JointRead Joint Publications.
 destruct(completed_readonly_prefix_events setup_fuel iw cfg context setup parent memory prepared Context SetupRead Setup)as[setup_events[SetupWrites SetupPath]].
 destruct(completed_fused_prefix_events joint_fuel bound truth iw cfg context joint publications prepared local memory final trails
  Context JointRead Joint Publications)as[body_events[BodyWrites BodyPath]].
 assert(Choice:forall expected types following rest,observed_thread_path iw cfg context
  (ThreadRunning expected types(RegionDo(IfInstruction condition[][]
   (RegionDo joint(fold_right RegionDo(RegionEnd YieldExit[])publications))fallback)following)prepared rest)memory
  (ThreadRunning expected types following prepared rest)final body_events).
 { intros;eapply observed_void_branch_complete with(selected:=true);[exact Context|exact Condition| |exact BodyPath].
   cbn[fragment_void_rootb];apply fragment_void_root_prefix. }
 assert(Complete:observed_thread_path iw cfg context
  (ThreadRunning YieldExit[](fold_right RegionDo(RegionDo(IfInstruction condition[][]
    (RegionDo joint(fold_right RegionDo(RegionEnd YieldExit[])publications))fallback)(RegionEnd YieldExit[]))setup)parent FinishThread)memory
  ThreadFinished final(setup_events++body_events)).
 { eapply observed_path_append;[apply SetupPath|].
   rewrite<- (app_nil_r body_events);eapply observed_path_append;[apply Choice|].
   eapply ObservedThreadStep with(observation:=None)(events:=[]);[unfold step_thread;rewrite Context;reflexivity|reflexivity|constructor]. }
 exists(setup_events++body_events);split.
 - rewrite write_trail_append,SetupWrites;exact BodyWrites.
 - intros expected types following rest;unfold private_void_scope.
   eapply observed_void_branch_complete with(selected:=true);[exact Context|exact Truth| |exact Complete].
   apply fragment_void_root_fold;reflexivity.
Qed.

Theorem completed_guarded_fallback_events:forall fuel truth condition iw cfg context setup fast fallback
 parent prepared memory final events,
 check_execution_context iw context=Returned tt->lookup_scalar parent truth=Returned(Bits(Integer W1)1%Z)->
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])setup)=true->
 completed_instruction_chain fuel iw cfg context setup parent memory prepared memory->
 lookup_scalar prepared condition=Returned(Bits(Integer W1)0%Z)->fragment_void_rootb YieldExit fallback=true->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[]fallback prepared FinishThread)memory ThreadFinished final events->
 exists actual,write_trail actual=write_trail events/\forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(private_void_scope truth
  (fold_right RegionDo(RegionDo(IfInstruction condition[][]fast fallback)(RegionEnd YieldExit[]))setup))following)parent rest)memory
 (ThreadRunning expected types following parent rest)final actual.
Proof.
 intros fuel truth condition iw cfg context setup fast fallback parent prepared memory final events
 Context Truth Read Setup Condition Void Body.
 destruct(completed_readonly_prefix_events fuel iw cfg context setup parent memory prepared Context Read Setup)as[setup_events[NoWrites Prefix]].
 assert(Selected:observed_thread_path iw cfg context
  (ThreadRunning YieldExit[](RegionDo(IfInstruction condition[][]fast fallback)(RegionEnd YieldExit[]))prepared FinishThread)memory
  (ThreadRunning YieldExit[](RegionEnd YieldExit[])prepared FinishThread)final events).
 { eapply observed_void_branch_complete with(selected:=false);[exact Context|exact Condition|exact Void|exact Body]. }
 assert(Complete:observed_thread_path iw cfg context
  (ThreadRunning YieldExit[](fold_right RegionDo(RegionDo(IfInstruction condition[][]fast fallback)(RegionEnd YieldExit[]))setup)parent FinishThread)memory
  ThreadFinished final(setup_events++events)).
 { eapply observed_path_append;[apply Prefix|].
   rewrite<- (app_nil_r events);eapply observed_path_append;[exact Selected|].
   eapply ObservedThreadStep with(observation:=None)(events:=[]);[unfold step_thread;rewrite Context;reflexivity|reflexivity|constructor]. }
 exists(setup_events++events);split;[rewrite write_trail_append,NoWrites;reflexivity|].
 intros expected types following rest;unfold private_void_scope.
 eapply observed_void_branch_complete with(selected:=true);[exact Context|exact Truth| |exact Complete].
 apply fragment_void_root_fold;reflexivity.
Qed.
