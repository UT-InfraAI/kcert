(** Source virtual segments execute as actual collective arrivals and resumed
    calls. The retained physical barrier remains a separate machine action. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain execution.StructuredBodyCorrespondence coarsen.CoarsenedLaunch coarsen.CoarsenedPrefixTransport coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseControl coarsen.CoarsenedPhaseMemberExecution coarsen.CoarsenedPhaseCallsExecution coalesce.CoalescedIdentityTransport execution.GroupedExecutionFold prefix.StructuredPrefixThreads scheduling.WorkgroupMemoryContext collective.CollectiveThreadExecution collective.CollectivePostReplay collective.OrdinaryCollectiveReplay collective.OrdinaryBarrierArrival coalesce.CoalescedSetup prefix.PurePrefix prefix.PrefixExecution correspondence.SourceContinuationRefocus execution.RegionExitTransport.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition coarsened_phase_truth_operation:scalar_operation:=
 {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}.

Lemma coarsened_phase_truth_exact : forall iw,
 eval_scalar iw coarsened_phase_truth_operation[]=Returned(Bits(Integer W1)1).
Proof. intros[];reflexivity. Qed.

Theorem coarsened_phase_entry_step : forall iw cfg context bound env memory following,
 check_execution_context iw context=Returned tt ->environment_absent_above bound env ->
 exists parent,
 step_thread iw cfg context
 (ThreadRunning ReturnExit[](RegionDo(ScalarInstruction bound coarsened_phase_truth_operation[])following)env FinishThread)memory=
 Returned(ThreadRunning ReturnExit[]following parent FinishThread,memory) /\
 environment_absent_above(bound+1)%nat parent /\environments_agree_below bound env parent /\
 lookup_scalar parent bound=Returned(Bits(Integer W1)1).
Proof.
 intros iw cfg context bound env memory following Context Absent.
 destruct(coalesced_bind_available env bound(ScalarBinding(Bits(Integer W1)1))(Absent bound ltac:(lia)))as[parent Bound].
 exists parent;split.
 - rewrite(step_thread_primitive_correspondence iw cfg context ReturnExit[]
   (ScalarInstruction bound coarsened_phase_truth_operation[])following env FinishThread memory 0 no_nested_runner eq_refl Context).
   unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution lookup_scalars].
   rewrite coarsened_phase_truth_exact;cbn[bind_execution];rewrite Bound;reflexivity.
 - split.
   + intros id Above;rewrite(bind_fresh_frame _ _ _ _ _ Bound)by lia;apply Absent;lia.
   + split.
     * intros id Below;symmetry;rewrite(bind_fresh_frame _ _ _ _ _ Bound)by lia;reflexivity.
     * unfold lookup_scalar;rewrite(bind_fresh_lookup _ _ _ _ Bound);reflexivity.
Qed.

Theorem coarsened_phase_prefix_and_arrival : forall source_fuel bound settings capabilities factor original physical source
 source_parent env memory final state index parameters,
 checked_coarsened_phase_plan(settings_limits settings)factor original bound parameters source ->
 settings_shape settings=coarsened_launch factor original ->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)physical=Returned tt ->
 barrier_capabilities_check capabilities=true ->environment_absent_above bound env ->
 (forall member,In member(seq 0(Z.to_nat factor))->environments_agree_below bound(source_parent member)env) ->
 memory_nonprivate_domains memory ->
 execute_participant_range
 (coarsened_virtual_segment_step source_fuel(settings_limits settings)factor original physical(settings_memory settings)
 (coarsened_phase_setup source)(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))source_parent)
 (Z.to_nat factor)0 memory=Returned final ->
 collective_settings state=settings ->collective_capabilities state=capabilities ->collective_memory state=memory ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread physical 0
 (ThreadRunning ReturnExit[](coarsened_phase_program factor original bound source)env FinishThread)) ->
 exists parent prefix events,
 environment_absent_above(bound+1)%nat parent /\environments_agree_below bound env parent /\
 lookup_scalar parent bound=Returned(Bits(Integer W1)1) /\memory_nonprivate_domains final /\
 run_trace(prefix++[AdvanceThread index])state=Returned
 (with_collective state(replace_collective index
 (arrived_ordinary_thread physical 0 ReturnExit[](coarsened_phase_barrier source)
 (coarsened_phase_following factor original bound source)parent FinishThread)(collective_threads state))
 final(collective_publications state),events).
Proof.
 intros source_fuel bound settings capabilities factor original physical source source_parent env memory final state index parameters
 Checked Shape Context Capabilities Absent Agree Domains Source Settings StateCapabilities Memory Selected.
 destruct(coarsened_phase_plan_facts _ _ _ _ _ _ Checked)as[Launch[Parameters[Setup[Before[After[Independent[Declaration Void]]]]]]].
 destruct(check_bound_launch_context_sound _ _ _ Context)as[PhysicalShape PhysicalValid].
 pose proof(coalesced_valid_context_checked _ _ PhysicalValid)as Physical.
 destruct(coarsened_phase_entry_step _ (settings_memory settings)(PhysicalContext(settings_limits settings)physical)bound env memory
 (fold_right RegionDo(RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])
 (coarsened_phase_following factor original bound source))
 (coarsened_phase_member_calls factor original bound source(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))))
 Physical Absent)as[parent[Entry[Fresh[ParentAgree Truth]]]].
 assert(MemberAgree:forall member,In member(seq 0(Z.to_nat factor))->environments_agree_below bound(source_parent member)parent).
 { intros member Member;eapply environments_agree_below_trans;[apply Agree;exact Member|exact ParentAgree]. }
 destruct(coarsened_phase_calls_thread_execution source_fuel bound(settings_limits settings)factor original physical source
 (fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))(settings_memory settings)source_parent parent memory final
 ReturnExit[](RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])
 (coarsened_phase_following factor original bound source))FinishThread
 Launch ltac:(rewrite PhysicalShape;exact Shape)Physical Fresh MemberAgree Truth Setup Before Domains Source)as[Calls FinalDomains].
 assert(Prefix:thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)physical)
 (ThreadRunning ReturnExit[](coarsened_phase_program factor original bound source)env FinishThread)memory
 (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])
 (coarsened_phase_following factor original bound source))parent FinishThread)final).
 { eapply thread_execution_step;[exact Entry|exact Calls]. }
 destruct(actual_ordinary_prefix_and_barrier_arrival settings capabilities physical 0
 (ThreadRunning ReturnExit[](coarsened_phase_program factor original bound source)env FinishThread)memory
 ReturnExit[](coarsened_phase_barrier source)(coarsened_phase_following factor original bound source)parent FinishThread
 final state index Context Capabilities Declaration Settings StateCapabilities Memory Selected Prefix)
 as[prefix[events[BeforeRun[Arrival Run]]]].
 exists parent,prefix,events;repeat split;assumption.
Qed.

Definition coarsened_virtual_post_step fuel limits factor original physical cfg source(source_after:nat->runtime_environment)member memory:=
 bind_execution(eval_region_in_context fuel(launch_index_width limits)cfg
 (PhysicalContext limits(coarsened_virtual_context factor original physical(Z.of_nat member)))
 ReturnExit[](coarsened_phase_after source)(source_after member)memory)
 (fun '(values,final)=>match values with[]=>Returned final|_=>Unsupported "nonvoid virtual post segment"end).

Theorem coarsened_phase_post_calls_execution : forall source_fuel pre_fuel bound limits factor original physical source cfg
 source_root source_setup source_after pre_memory pre_final remaining parent published final,
 checked_coarsened_launch limits factor original ->context_launch physical=coarsened_launch factor original ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->
 environment_absent_above(bound+1)%nat parent ->
 (forall member,In member(seq 0(Z.to_nat factor))->environments_agree_below bound(source_root member)parent) ->
 lookup_scalar parent bound=Returned(Bits(Integer W1)1) ->
 forallb(coarsened_prefix_instruction_checkb bound)(coarsened_phase_setup source)=true ->
 bounded_structured_regionb bound(coarsened_phase_after source)=true ->
 continuation_independent_of_prefixb(coarsened_phase_before source)(coarsened_phase_after source)=true ->
 (forall member,In member(seq 0(Z.to_nat factor))->
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical(Z.of_nat member)))
 (coarsened_phase_setup source)(source_root member)=Returned(source_setup member)) ->
 (forall member,In member(seq 0(Z.to_nat factor))->
 eval_instruction_prefix pre_fuel(launch_index_width limits)cfg
 (PhysicalContext limits(coarsened_virtual_context factor original physical(Z.of_nat member)))
 (coarsened_phase_before source)(source_setup member)(pre_memory member)=
 Returned(remaining member,(source_after member,pre_final member))) ->
 memory_nonprivate_domains published ->
 execute_participant_range(coarsened_virtual_post_step source_fuel limits factor original physical cfg source source_after)
 (Z.to_nat factor)0 published=Returned final ->
 thread_execution(launch_index_width limits)cfg(PhysicalContext limits physical)
 (ThreadRunning ReturnExit[](coarsened_phase_following factor original bound source)parent FinishThread)published
 ThreadFinished final /\memory_nonprivate_domains final.
Proof.
 intros source_fuel pre_fuel bound limits factor original physical source cfg source_root source_setup source_after pre_memory pre_final remaining
 parent published final Checked Shape Context Absent Agree Truth Setup Post Independent Setups Pres Domains Source.
 assert(Calls:thread_execution(launch_index_width limits)cfg(PhysicalContext limits physical)
 (ThreadRunning ReturnExit[](coarsened_phase_following factor original bound source)parent FinishThread)published
 (ThreadRunning ReturnExit[](RegionEnd ReturnExit[])parent FinishThread)final /\memory_nonprivate_domains final).
 { unfold coarsened_phase_following,coarsened_phase_member_calls.
   eapply(mapped_participant_calls_thread_execution(Z.to_nat factor)0 _ cfg(PhysicalContext limits physical)
   (fun member=>coarsened_phase_member factor original bound(Z.of_nat member)(coarsened_phase_setup source)
   (region_with_exit YieldExit(coarsened_phase_after source)))
   (coarsened_virtual_post_step source_fuel limits factor original physical cfg source source_after)
   memory_nonprivate_domains);[exact Context|exact Domains| |exact Source].
   intros member before after Member Before Run.
   assert(Range:0<=Z.of_nat member<factor).
   { apply in_seq in Member as[Lower Upper];destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor Rest]]].
     apply Nat2Z.inj_lt in Upper;rewrite Nat.add_0_l,Z2Nat.id in Upper by lia;lia. }
   unfold coarsened_virtual_post_step in Run.
   destruct(eval_region_in_context source_fuel _ _ _ _ _ _ _ _)
   as[[values state]|reason| |reason|reason]eqn:RunPost;cbn[bind_execution]in Run;try discriminate.
   destruct values;[|discriminate];injection Run as <-.
   eapply coarsened_phase_post_member_complete;
   [exact Checked|exact Shape|exact Context|exact Range|exact Absent|apply Agree;exact Member|
    exact Truth|exact Setup|exact Post|exact Independent|exact Before|apply Setups;exact Member|
    apply Pres;exact Member|exact RunPost]. }
 destruct Calls as[Calls Final];split;[|exact Final].
 eapply thread_execution_trans;[exact Calls|];apply thread_execution_once.
 unfold step_thread;rewrite Context;reflexivity.
Qed.

(** Release checks the complete physical workgroup, even when this block is
    only part of a larger pool. Every arrived member has the same occurrence. *)
Theorem coarsened_phase_complete_block_release : forall state index physical generation operation following parent,
 nth_error(collective_threads state)index=Some(arrived_ordinary_thread physical generation ReturnExit[]operation following parent FinishThread) ->
 barrier_capabilities_check(collective_capabilities state)=true ->
 block_completeb(settings_shape(collective_settings state))(context_block(physical_access_context physical))
 (collective_owners(collective_threads state))=true ->
 (forall peer,In peer(block_participants(context_block(physical_access_context physical))(collective_threads state))->
 exists context env,peer=arrived_ordinary_thread context generation ReturnExit[]operation following env FinishThread) ->
 traced_action(ReleaseBlock index)state=Returned
 (with_collective state(map(release_thread(context_block(physical_access_context physical)))(collective_threads state))
 (collective_memory state)
 ({|publication_block:=context_block(physical_access_context physical);
 publication_occurrence:={|occurrence_site:=barrier_site operation;occurrence_loops:=[];occurrence_generation:=generation|};
 publication_participants:=collective_owners(block_participants(context_block(physical_access_context physical))(collective_threads state))|}
 ::collective_publications state),
 [PublicationEvent{|publication_block:=context_block(physical_access_context physical);
 publication_occurrence:={|occurrence_site:=barrier_site operation;occurrence_loops:=[];occurrence_generation:=generation|};
 publication_participants:=collective_owners(block_participants(context_block(physical_access_context physical))(collective_threads state))|}]).
Proof.
 intros state index physical generation operation following parent Selected Capabilities Complete Arrived.
 assert(Ready:forallb(waiting_matches{|occurrence_site:=barrier_site operation;occurrence_loops:=[];occurrence_generation:=generation|})
 (block_participants(context_block(physical_access_context physical))(collective_threads state))=true).
 { apply forallb_forall;intros peer Member;destruct(Arrived peer Member)as[context[env Equal]];subst peer.
   unfold waiting_matches,occurrence_eqb;cbn[arrived_ordinary_thread collective_wait wait_occurrence collective_generation active_loop_indices];
   rewrite !N.eqb_refl;reflexivity. }
 assert(Release:release_block index state=Returned
 (with_collective state(map(release_thread(context_block(physical_access_context physical)))(collective_threads state))
 (collective_memory state)
 ({|publication_block:=context_block(physical_access_context physical);
 publication_occurrence:={|occurrence_site:=barrier_site operation;occurrence_loops:=[];occurrence_generation:=generation|};
 publication_participants:=collective_owners(block_participants(context_block(physical_access_context physical))(collective_threads state))|}
 ::collective_publications state))).
 { unfold release_block;rewrite Selected;cbn[arrived_ordinary_thread collective_wait wait_occurrence active_loop_indices].
   change(block_of_thread(arrived_ordinary_thread physical generation ReturnExit[]operation following parent FinishThread))
   with(context_block(physical_access_context physical)).
   rewrite Capabilities,Complete,Ready;reflexivity. }
 unfold traced_action;cbn[collective_action];rewrite Release;reflexivity.
Qed.

Theorem coarsened_phase_release_resumes_member : forall block physical generation operation following parent,
 context_block(physical_access_context physical)=block ->
 release_thread block(arrived_ordinary_thread physical generation ReturnExit[]operation following parent FinishThread)=
 nonwaiting_thread physical(N.succ generation)(ThreadRunning ReturnExit[]following parent FinishThread).
Proof.
 intros block physical generation operation following parent Block;unfold release_thread.
 change(block_of_thread(arrived_ordinary_thread physical generation ReturnExit[]operation following parent FinishThread))
 with(context_block(physical_access_context physical));rewrite Block,N.eqb_refl;reflexivity.
Qed.
