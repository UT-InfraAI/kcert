(** Source-derived entry and phase boundaries for concrete member cursors.
    The source setup result is retained once. No completed body execution is
    required for startup, and every boundary step is an actual traced action. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace
 Progress OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import prefix.PurePrefix execution.StructuredBodyCorrespondence base.BoundedEnvironment base.BoundedBindingDomain execution.BoundedStructured execution.CheckedStructuredIdentities coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPrefixTransport coarsen.CoarsenedMemberCall coarsen.CoarsenedPhaseMemberExecution coarsen.CoarsenedMemberBoundary coarsen.CoarsenedMemberPath coarsen.CoarsenedPostEntry coalesce.CoalescedIdentityTransport scheduling.ThreadFragmentContext scheduling.SilentThreadPath execution.RootEnvironmentFrame scheduling.SmallStepRefocus scheduling.WorkgroupScopedThread scheduling.WorkgroupMemberCursor coalesce.CoalescedControlTransport scheduling.ScopedIdentityAgreement correspondence.SourceContinuationRefocus execution.RegionExitTransport collective.OrdinaryCollectiveReplay collective.OrdinaryBarrierArrival collective.CollectivePostReplay.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_pre_cursor_entry:forall bound limits factor original physical member source cfg source_root source_setup
 parent expected types following rest,
 checked_coarsened_launch limits factor original ->context_launch physical=coarsened_launch factor original ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->0<=member<factor ->
 environment_absent_above(bound+1)%nat parent ->environments_agree_below bound source_root parent ->
 lookup_scalar parent bound=Returned(Bits(Integer W1)1) ->
 forallb(coarsened_prefix_instruction_checkb bound)(coarsened_phase_setup source)=true ->
 bounded_structured_regionb bound(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))=true ->
 continuation_independent_of_prefixb(coarsened_phase_before source)(coarsened_phase_after source)=true ->
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 (coarsened_phase_setup source)source_root=Returned source_setup ->
 exists setup,
 workgroup_member_cursor bound
 (structured_region_identities(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source)))
 (source_region_identity_scope(coarsened_phase_after source))source_setup(launch_index_width limits)cfg(PhysicalContext limits physical)
 (coarsened_source_pre_frame source)(coarsened_member_body_frame expected types following parent setup rest)
 (coarsened_member_entry_steps(coarsened_phase_setup source))
 (fragment_control(coarsened_source_pre_frame source)
 (ThreadRunning YieldExit[](fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))source_setup FinishThread))
 (ThreadRunning expected types
 (RegionDo(coarsened_phase_member factor original bound member(coarsened_phase_setup source)
 (fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source)))following)parent rest).
Proof.
 intros bound limits factor original physical member source cfg source_root source_setup parent expected types following rest
 Checked Shape Context Member Absent Agree Truth Prefix Bounded Independent Source.
 destruct(coarsened_phase_member_setup _ _ _ _ _ _ _ Checked Shape Context Member Absent Truth)
 as[setup[Setup[SetupAgree[Virtual[Zero[LocalTruth Fresh]]]]]].
 assert(EntryAgree:environments_agree_below bound source_root setup).
 { intros id Below;rewrite<-(SetupAgree id Below);apply Agree;exact Below. }
 destruct(coarsened_prefix_transport(coarsened_phase_setup source)limits factor original physical member bound(bound+5)%nat(bound+6)%nat
 source_root setup source_setup Checked Shape Context Member ltac:(lia)ltac:(lia)EntryAgree Prefix Virtual Zero Source)
 as[current[Mapped[Related Frames]]].
 exists setup;econstructor.
 - constructor;[| |constructor].
   + split;[reflexivity|];split;[exact Bounded|].
     unfold scoped_structured_region,identities_in_scope;apply Forall_forall;auto.
   + intros id Inside;apply Related;exact(proj1(Forall_forall _ _)(checked_structured_identities _ _ Bounded)id Inside).
 - apply source_prefix_frame_initial;exact Independent.
 - eapply coarsened_member_entry_path;try eassumption;apply fragment_void_root_prefix.
Qed.

Theorem coarsened_post_cursor_entry:forall bound limits factor original physical member prefix post cfg source_root source_setup
 source_after parent expected types following rest,
 checked_coarsened_launch limits factor original ->context_launch physical=coarsened_launch factor original ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->0<=member<factor ->
 environment_absent_above(bound+1)%nat parent ->environments_agree_below bound source_root parent ->
 lookup_scalar parent bound=Returned(Bits(Integer W1)1) ->forallb(coarsened_prefix_instruction_checkb bound)prefix=true ->
 coarsened_phase_void_returnb post=true ->bounded_structured_regionb bound post=true ->
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 prefix source_root=Returned source_setup ->
 root_environment_control(source_region_identity_scope post)source_setup
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])source_after FinishThread) ->
 exists setup,
 workgroup_member_cursor bound(structured_region_identities post)(fun _=>False)source_after
 (launch_index_width limits)cfg(PhysicalContext limits physical)coarsened_source_post_frame
 (coarsened_member_body_frame expected types following parent setup rest)(coarsened_member_entry_steps prefix)
 (initial_thread_control post source_after)
 (ThreadRunning expected types(RegionDo(coarsened_phase_member factor original bound member prefix(region_with_exit YieldExit post))following)parent rest).
Proof.
 intros bound limits factor original physical member prefix post cfg source_root source_setup source_after parent expected types following rest
 Checked Shape Context Member Absent Agree Truth Prefix Void Bounded Source Frame.
 destruct(coarsened_post_member_entry bound limits factor original physical member prefix post cfg source_root source_setup
 source_after parent expected types following rest
 Checked Shape Context Member Absent Agree Truth Prefix Void Bounded Source Frame)as[setup[current[Related Path]]].
 exists setup;rewrite<-(coarsened_source_post_exact _ _ Void);econstructor;[exact Related| |exact Path].
 apply RootEnvironmentTop;[intros id Impossible;contradiction|intros id Impossible;contradiction].
Qed.

Lemma workgroup_scoped_void_boundary:forall bound observations env second,
 workgroup_scoped_controls bound observations(ThreadRunning YieldExit[](RegionEnd YieldExit[])env FinishThread)second ->
 exists actual,second=ThreadRunning YieldExit[](RegionEnd YieldExit[])actual FinishThread /\
 environments_agree_in_scope(fun id=>In id observations)env actual.
Proof.
 intros bound observations env second Related;inversion Related;subst.
 match goal with R:workgroup_scoped_regions _ _ _ _ |- _=>destruct R as[<- Facts] end.
 match goal with C:coalesced_continuation_related _ _ FinishThread _ |- _=>inversion C;subst end.
 eexists;split;[reflexivity|assumption].
Qed.

Theorem coarsened_pre_cursor_boundary:forall bound observations source_setup iw cfg context source
 expected types following parent setup rest source_control target_control,
 workgroup_member_cursor bound observations(source_region_identity_scope(coarsened_phase_after source))source_setup iw cfg context
 (coarsened_source_pre_frame source)(coarsened_member_body_frame expected types following parent setup rest)0 source_control target_control ->
 (exists env,source_control=ThreadRunning ReturnExit[]
 (RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])(coarsened_phase_after source))env FinishThread) ->
 check_execution_context iw context=Returned tt ->
 exists before,
 source_control=ThreadRunning ReturnExit[](RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])(coarsened_phase_after source))before FinishThread /\
 environments_agree_in_scope(source_region_identity_scope(coarsened_phase_after source))before source_setup /\
 silent_thread_path iw cfg context target_control 2(ThreadRunning expected types following parent rest).
Proof.
 intros bound observations source_setup iw cfg context source expected types following parent setup rest source_control target_control Cursor Boundary Context.
 destruct(workgroup_member_cursor_ready _ _ _ _ _ _ _ _ _ _ _ Cursor)as[first[second[First[Second[Related Frame]]]]].
 destruct Boundary as[env Boundary].
 (* The local root suffix is replaced by the source barrier. A structured
    instruction cannot become that suffix unless the local body has ended. *)
 destruct Related as[|local_expected local_types body mapped local actual continuation next Regions Agree Rest].
 - rewrite First in Boundary;discriminate.
 - destruct Regions as[<- [Bounded Scoped]].
   rewrite First in Boundary;destruct continuation;cbn[fragment_control]in Boundary.
   + inversion Rest;subst next;destruct body as[exit values|instruction tail].
     * exists local;split;[exact First|];split.
       -- eapply root_environment_at_boundary;exact Frame.
       -- rewrite Second;apply coarsened_member_close_path;exact Context.
     * cbn[fragment_replace_end coarsened_source_pre_frame]in Boundary.
       injection Boundary as Head Tail Environment;subst instruction.
       apply bounded_structured_region_head in Bounded as[Impossible More];discriminate.
   + cbn[fragment_continuation]in Boundary;discriminate.
   + cbn[fragment_continuation]in Boundary;discriminate.
Qed.

Theorem admitted_member_barrier_arrival:forall initial(certificate:operational_source_certificate initial)state index
 context generation operation following env,
 reachable_collective initial state ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation
 (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)env FinishThread)) ->
 let next:=with_collective state(replace_collective index
 (arrived_ordinary_thread context generation ReturnExit[]operation following env FinishThread)(collective_threads state))
 (collective_memory state)(collective_publications state)in
 traced_action(AdvanceThread index)state=Returned(next,[]) /\reachable_collective initial next.
Proof.
 intros initial certificate state index context generation operation following env Reach Selected next.
 destruct(source_local_safety initial certificate state Reach index
 (nonwaiting_thread context generation(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)env FinishThread))
 Selected eq_refl ltac:(discriminate))as[after[written Step]].
 assert(Exact:after=arrived_ordinary_thread context generation ReturnExit[]operation following env FinishThread /\written=collective_memory state).
 { unfold step_collective_thread in Step;cbn[nonwaiting_thread collective_thread thread_context collective_wait thread_state]in Step.
   destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
   destruct(barrier_capabilities_check _&&barrier_declaration_check _)eqn:Allowed;[|discriminate].
   injection Step as <- <-;split;reflexivity. }
 destruct Exact as[-> ->].
 assert(Advance:traced_action(AdvanceThread index)state=Returned(next,[])).
 { apply traced_advance_construct with(observation:=None)(thread:=nonwaiting_thread context generation
   (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)env FinishThread));
   [exact Selected|exact Step|reflexivity]. }
 split;[exact Advance|eapply ReachAction;[exact Reach|exact Advance]].
Qed.

Theorem coarsened_pre_cursor_close:forall bound observations source_setup limits cfg physical source
 expected types following parent setup rest source_control target_control initial(certificate:operational_source_certificate initial)
 state index generation,
 workgroup_member_cursor bound observations(source_region_identity_scope(coarsened_phase_after source))source_setup
 (launch_index_width limits)cfg(PhysicalContext limits physical)
 (coarsened_source_pre_frame source)(coarsened_member_body_frame expected types following parent setup rest)0 source_control target_control ->
 (exists env,source_control=ThreadRunning ReturnExit[]
 (RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])(coarsened_phase_after source))env FinishThread) ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->
 reachable_collective initial state ->forall original_context,
 nth_error(collective_threads state)index=Some(nonwaiting_thread original_context generation source_control) ->
 exists env,
 environments_agree_in_scope(source_region_identity_scope(coarsened_phase_after source))env source_setup /\
 let next:=with_collective state(replace_collective index(arrived_ordinary_thread original_context generation ReturnExit[]
 (coarsened_phase_barrier source)(coarsened_phase_after source)env FinishThread)(collective_threads state))
 (collective_memory state)(collective_publications state)in
 traced_action(AdvanceThread index)state=Returned(next,[]) /\reachable_collective initial next /\
 silent_thread_path(launch_index_width limits)cfg(PhysicalContext limits physical)target_control 2
 (ThreadRunning expected types following parent rest).
Proof.
 intros bound observations source_setup limits cfg physical source expected types following parent setup rest source_control target_control
 initial certificate state index generation Cursor Boundary Context Reach original_context Selected.
 destruct(coarsened_pre_cursor_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cursor Boundary Context)as[env[Control[Frame Path]]].
 rewrite Control in Selected.
 destruct(admitted_member_barrier_arrival initial certificate state index original_context generation
 (coarsened_phase_barrier source)(coarsened_phase_after source)env Reach Selected)as[Advance Ready].
 exists env;split;[exact Frame|];split;[exact Advance|];split;[exact Ready|exact Path].
Qed.

Theorem coarsened_post_cursor_boundary:forall bound observations source_setup iw cfg context
 expected types following parent setup rest source_control target_control,
 workgroup_member_cursor bound observations(fun _=>False)source_setup iw cfg context
 coarsened_source_post_frame(coarsened_member_body_frame expected types following parent setup rest)0 source_control target_control ->
 (exists env,source_control=ThreadRunning ReturnExit[](RegionEnd ReturnExit[])env FinishThread) ->
 check_execution_context iw context=Returned tt ->
 silent_thread_path iw cfg context target_control 2(ThreadRunning expected types following parent rest).
Proof.
 intros bound observations source_setup iw cfg context expected types following parent setup rest source_control target_control Cursor Boundary Context.
 destruct(workgroup_member_cursor_ready _ _ _ _ _ _ _ _ _ _ _ Cursor)as[first[second[First[Second[Related Frame]]]]].
 destruct Boundary as[env Boundary];destruct Related as[|local_expected local_types body mapped local actual continuation next Regions Agree Rest].
 - rewrite First in Boundary;discriminate.
 - destruct Regions as[<- [Bounded Scoped]].
   rewrite First in Boundary;destruct continuation;cbn[fragment_control]in Boundary.
   + inversion Rest;subst next;destruct body as[exit values|instruction tail].
     * rewrite Second;apply coarsened_member_close_path;exact Context.
     * cbn[fragment_replace_end coarsened_source_post_frame]in Boundary;discriminate.
   + cbn[fragment_continuation]in Boundary;discriminate.
   + cbn[fragment_continuation]in Boundary;discriminate.
Qed.

Theorem admitted_member_void_return:forall initial(certificate:operational_source_certificate initial)state index context generation env,
 reachable_collective initial state ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation
 (ThreadRunning ReturnExit[](RegionEnd ReturnExit[])env FinishThread)) ->
 let next:=nonwaiting_update state index context generation ThreadFinished(collective_memory state)in
 traced_action(AdvanceThread index)state=Returned(next,[]) /\reachable_collective initial next.
Proof.
 intros initial certificate state index context generation env Reach Selected next.
 destruct(source_local_safety initial certificate state Reach index
 (nonwaiting_thread context generation(ThreadRunning ReturnExit[](RegionEnd ReturnExit[])env FinishThread))
 Selected eq_refl ltac:(discriminate))as[after[written Step]].
 assert(Exact:after=nonwaiting_thread context generation ThreadFinished /\written=collective_memory state).
 { unfold step_collective_thread in Step;cbn[nonwaiting_thread collective_thread thread_context collective_wait thread_state]in Step.
   destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
   unfold step_thread in Step;destruct(check_execution_context _ _)as[[]|reason| |reason|reason];
   cbn[bind_execution]in Step;try discriminate;injection Step as <- <-;split;reflexivity. }
 destruct Exact as[-> ->].
 assert(Advance:traced_action(AdvanceThread index)state=Returned(next,[])).
 { apply traced_advance_construct with(observation:=None)(thread:=nonwaiting_thread context generation
   (ThreadRunning ReturnExit[](RegionEnd ReturnExit[])env FinishThread));[exact Selected|exact Step|reflexivity]. }
 split;[exact Advance|eapply ReachAction;[exact Reach|exact Advance]].
Qed.
