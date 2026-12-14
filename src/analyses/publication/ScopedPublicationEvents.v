(** Original publication events occur exactly inside the generated scope. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedExecution execution.ScopedRegionApplication publication.ScopedFusionPublication scheduling.ThreadFragmentContext execution.VoidScopeControl scheduling.SilentThreadPath scheduling.WorkgroupScopedThread coalesce.CoalescedControlTransport scheduling.WorkgroupMemoryContext prefix.InferredPrefixTrail.
From Kcert.Analyses Require Import scheduling.ScopedObservedPaths execution.RootControlProperty.
Import ListNotations.

Theorem scoped_alias_entry_observed:forall iw cfg context expected types condition arguments input_types operands following parent local rest memory values,
 check_execution_context iw context=Returned tt->lookup_scalar parent condition=Returned(Bits(Integer W1)1%Z)->
 lookup_bindings parent operands=Returned values->runtime_arguments_check iw input_types values=true->
 bind_runtime_values parent arguments values=Returned local->
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(scoped_value_alias condition arguments input_types operands)following)parent rest)memory
 (ThreadRunning expected types following local rest)memory[].
Proof.
 intros iw cfg context expected types condition arguments input_types operands following parent local rest memory values Context Condition Lookup Types Bind.
 set(saved:={|resume_exit:=expected;resume_types:=types;resume_results:=arguments;resume_region:=following;resume_environment:=parent|}).
 eapply ObservedThreadStep with(observation:=None)(events:=[])
 (next:=ThreadRunning YieldExit input_types(RegionEnd YieldExit operands)parent(ResumeBranch saved rest))(after:=memory).
 - unfold scoped_value_alias,step_thread;rewrite Context;cbn[bind_execution];rewrite Condition;cbn[bind_execution].
   unfold begin_branch;rewrite scoped_true_scalar_check;reflexivity.
 - reflexivity.
 - eapply ObservedThreadStep with(observation:=None)(events:=[]);[|reflexivity|constructor].
   unfold step_thread;rewrite Context;cbn[bind_execution exit_eqb];rewrite Lookup;cbn[bind_execution];rewrite Types.
   cbn[bind_execution resume_continuation];unfold resume_parent;cbn[saved resume_environment resume_results resume_exit resume_types resume_region].
   rewrite Bind;reflexivity.
Qed.
Definition publication_observed_frame expected types following parent rest:thread_fragment_context:={|
 fragment_outer_exit:=YieldExit;fragment_outer_types:=[];fragment_outer_suffix:=RegionEnd YieldExit[];
 fragment_outer_continuation:=ResumeBranch(void_scope_parent expected types following parent)rest|}.
Theorem checked_scoped_publication_events:forall bound iw cfg context expected types condition arguments input_types operands body
 source_parent source_local candidate_parent memory values final events following rest,
 scoped_publication_checksb bound arguments input_types body=true->
 workgroup_scoped_checkb bound(seq 0 bound)body=true->fragment_void_rootb YieldExit body=true->
 check_execution_context iw context=Returned tt->memory_nonprivate_domains memory->
 environments_agree_below bound source_parent candidate_parent->
 bind_runtime_values source_parent arguments values=Returned source_local->
 lookup_scalar candidate_parent condition=Returned(Bits(Integer W1)1%Z)->
 lookup_bindings candidate_parent operands=Returned values->runtime_arguments_check iw input_types values=true->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[]body source_local FinishThread)memory ThreadFinished final events->
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(scoped_region_application condition arguments input_types operands[][]body[])following)candidate_parent rest)memory
 (ThreadRunning expected types following candidate_parent rest)final events.
Proof.
 intros bound iw cfg context expected types condition arguments input_types operands body source_parent source_local candidate_parent memory
 values final events following rest Check Scoped Void Context Domains Agree SourceBind Condition Lookup Types Source.
 destruct(scoped_publication_checks_sound _ _ _ _ Check)as[Arity[Unique[Below Body]]].
 destruct(bounded_bind_runtime_values _ _ _ _ _ _ Agree Below SourceBind)as[local[Bind LocalAgree]].
 assert(Related:workgroup_scoped_controls bound(seq 0 bound)
  (ThreadRunning YieldExit[]body source_local FinishThread)(ThreadRunning YieldExit[]body local FinishThread)).
 { constructor;[apply workgroup_scoped_check_sound;exact Scoped| |constructor].
   intros id Member;apply LocalAgree;apply in_seq in Member;lia. }
 destruct(scoped_observed_path_transport bound(seq 0 bound)iw cfg context _ _ _ _ _ Source Context _ Domains Related)
  as[terminal[Run[Finished Safe]]].
 assert(Terminal:terminal=ThreadFinished).
 { apply(proj1(workgroup_scoped_finished_equivalent _ _ _ _ Finished));reflexivity. }
 subst terminal.
 destruct(observed_void_completion_cut YieldExit iw cfg context _ _ _ _ Run
  ltac:(split;[reflexivity|split;[reflexivity|exact Void]])ltac:(discriminate))as[last Cut].
 set(frame:=publication_observed_frame expected types following candidate_parent rest).
 pose proof(observed_path_fragment _ _ _ _ _ _ _ _ Cut ltac:(discriminate)frame)as Embedded.
 assert(Start:fragment_control frame(ThreadRunning YieldExit[]body local FinishThread)=
  ThreadRunning YieldExit[]body local(ResumeBranch(void_scope_parent expected types following candidate_parent)rest)).
 { change(ThreadRunning YieldExit[](fragment_replace_end(RegionEnd YieldExit[])body)local
   (ResumeBranch(void_scope_parent expected types following candidate_parent)rest)=
   ThreadRunning YieldExit[]body local(ResumeBranch(void_scope_parent expected types following candidate_parent)rest)).
   rewrite(fragment_void_root_suffix _ _ Void);reflexivity. }
 assert(End:fragment_control frame(ThreadRunning YieldExit[](RegionEnd YieldExit[])last FinishThread)=
  ThreadRunning YieldExit[](RegionEnd YieldExit[])last(ResumeBranch(void_scope_parent expected types following candidate_parent)rest))by reflexivity.
 rewrite Start,End in Embedded.
 assert(Entry:observed_thread_path iw cfg context
  (ThreadRunning expected types(RegionDo(scoped_region_application condition arguments input_types operands[][]body[])following)candidate_parent rest)memory
  (ThreadRunning YieldExit[]body local(ResumeBranch(void_scope_parent expected types following candidate_parent)rest))memory[]).
 { eapply observed_path_append with(before:=[])(after:=[]).
   - apply silent_path_observed with(count:=1%nat);unfold scoped_region_application;apply void_scope_entry_path;assumption.
   - eapply scoped_alias_entry_observed;[exact Context|exact Condition|exact Lookup|exact Types|exact Bind]. }
 assert(Exit:observed_thread_path iw cfg context
  (ThreadRunning YieldExit[](RegionEnd YieldExit[])last(ResumeBranch(void_scope_parent expected types following candidate_parent)rest))final
  (ThreadRunning expected types following candidate_parent rest)final[]).
 { apply silent_path_observed with(count:=1%nat);apply void_scope_exit_path;exact Context. }
 pose proof(observed_path_append _ _ _ _ _ _ _ _ Entry _ _ _
  (observed_path_append _ _ _ _ _ _ _ _ Embedded _ _ _ Exit))as Complete.
 cbn[app]in Complete;rewrite app_nil_r in Complete;exact Complete.
Qed.
