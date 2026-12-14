(** Connect the complete coarsened cells to actual owned compiler invocations.
    Source admission executes the original pure setups once. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace Progress OperationalConfluence NormalizedInvocation StaticAttributions.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseDecode coarsen.CoarsenedMemberBoundary coarsen.CoarsenedCellState coarsen.CoarsenedGroupedPool coarsen.CoarsenedWholeCells coarsen.CoarsenedInitialCell coarsen.CoarsenedPoolCorrespondence coarsen.CoarsenedCursorFrontier coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization prefix.PurePrefix admission.PoolSetupAdmission collective.CollectivePostReplay.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation CoarsenedPreparedMemory CoarsenedPreparedSetup.
Import ListNotations.

Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable factor:Z.
Variable preparation:checked_coarsened_owned_preparation target source selector shape before factor.
Let after:=cop_prepared _ _ _ _ _ _ preparation.
Let bound:=NormalizedSourceRewrite.normalized_rewrite_fresh_base(cop_function _ _ _ _ _ _ preparation).
Let phase:=checked_source_phase _ _ _ _ _ _(cop_phase _ _ _ _ _ _ preparation).
Let limits:=settings_limits(baseline_settings target shape).
Let following:=fold_right RegionDo(RegionDo(BarrierInstruction(coarsened_phase_barrier phase)[])(coarsened_phase_after phase))(coarsened_phase_before phase).
Let old_body:=decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ before)).
Let parent_body:=decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after)).

Theorem coarsened_prepared_parent_scope:forall input original candidate index physical,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 nth_error(collective_threads(prepared_initial candidate))index=Some physical ->
 environment_absent_above bound(coalesced_entry_environment physical).
Proof.
 intros input original candidate index physical Old New Selected.
 destruct(coarsened_phase_plan_facts _ _ _ _ _ _(checked_source_phase_plan _ _ _ _ _ _(cop_phase _ _ _ _ _ _ preparation)))as[_[Entries Rest]].
 assert(Bounds:identities_below bound(map fst(decoded_function_parameters(owned_preparation_kernel _ _ _ _ before))++
 map attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _ before)))).
 { apply Forall_forall;intros id Member;apply forallb_forall with(x:=id)in Entries;[apply Nat.ltb_lt;exact Entries|exact Member]. }
 unfold identities_below in Bounds;apply Forall_app in Bounds as[Parameters Attributions].
 eapply owned_prepared_entry_environment_bounded;[exact New| | |eapply nth_error_In;exact Selected].
 - unfold after;rewrite(cop_signature _ _ _ _ _ _ preparation);exact Parameters.
 - unfold after;rewrite(cop_attributions _ _ _ _ _ _ preparation);exact Attributions.
Qed.

Theorem coarsened_prepared_member_setup:forall input original candidate staged index physical member,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 Forall2(pure_pool_setup_pair(collective_settings(prepared_initial original))(coarsened_phase_setup phase)following)
 (collective_threads(prepared_initial original))staged ->
 nth_error(collective_threads(prepared_initial candidate))index=Some physical ->(member<Z.to_nat factor)%nat ->
 exists virtual local,
 nth_error(collective_threads(prepared_initial original))(coarsened_source_index factor index member)=Some virtual /\
 coalesced_entry_environment virtual=coalesced_entry_environment physical /\
 nth_error staged(coarsened_source_index factor index member)=Some
 (coarsened_prepared_member factor shape(thread_context(collective_thread physical))phase
 (fun slot=>coalesced_entry_at staged(coarsened_source_index factor index slot))member) /\
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits
 (coarsened_virtual_context factor shape(thread_context(collective_thread physical))(Z.of_nat member)))
 (coarsened_phase_setup phase)(coalesced_entry_environment virtual)=Returned local /\
 coalesced_entry_at staged(coarsened_source_index factor index member)=local.
Proof.
 intros input original candidate staged index physical member Old New Pairs Selected Range.
 destruct(coarsened_prepared_member_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Old New Selected Range)as[virtual[Original[Context Environments]]].
 destruct(pure_pool_setup_pair_lookup _ _ _ _ _ _ _ Pairs Original)as[written[Written Pair]].
 pose proof(owned_prepared_initial_entry _ _ _ _ _ _ _ _ Old(nth_error_In _ _ Original))as Entry.
 rewrite(coarsened_preparation_original_body _ _ _ _ _ _ preparation)in Entry.
 change(virtual=nonwaiting_thread(thread_context(collective_thread virtual))0
 (initial_thread_control(fold_right RegionDo following(coarsened_phase_setup phase))(coalesced_entry_environment virtual)))in Entry.
 destruct(pure_pool_setup_at_initial_entry _ _ _ _ _ _ _ Pair Entry)as[local[Thread Setup]].
 assert(Local:coalesced_entry_at staged(coarsened_source_index factor index member)=local).
 { rewrite(coalesced_entry_at_lookup _ _ _ Written),Thread;reflexivity. }
 exists virtual,local;split;[exact Original|];split;[exact Environments|];split.
 - unfold coarsened_prepared_member;rewrite Local,coarsened_source_pre_boundary,<-Context;fold following;rewrite<-Thread;exact Written.
 - split;[|exact Local];rewrite Context in Setup;rewrite(owned_prepared_initial_settings _ _ _ _ _ _ _ Old)in Setup;exact Setup.
Qed.

Theorem coarsened_prepared_initial_cells:forall input original candidate staged,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 Forall2(pure_pool_setup_pair(collective_settings(prepared_initial original))(coarsened_phase_setup phase)following)
 (collective_threads(prepared_initial original))staged ->
 coarsened_whole_cells bound limits(source_contract_memory target)factor shape phase
 (fun index=>coarsened_parent_entry bound(coalesced_entry_at(collective_threads(prepared_initial candidate))index))
 (fun index member=>coalesced_entry_at staged(coarsened_source_index factor index member))
 staged(collective_threads(prepared_initial candidate)).
Proof.
 intros input original candidate staged Old New Pairs.
 destruct(coarsened_prepared_pool_orders _ _ _ _ _ _ _ _ _ _ Old New)as[OldOrder NewOrder].
 assert(StagedOrder:coalesced_pool_order shape staged).
 { unfold coalesced_pool_order in *;rewrite(pure_pool_setup_contexts _ _ _ _ _ Pairs);exact OldOrder. }
 constructor;[exact StagedOrder|exact NewOrder|];intros index physical Selected.
 pose proof(coalesced_pool_order_context _ _ _ _ NewOrder Selected)as Context.
 pose proof(coarsened_ordered_pool_contexts _ _ _ _ (cop_launch _ _ _ _ _ _ preparation)NewOrder)as Contexts.
 apply Forall_forall with(x:=physical)in Contexts;[|eapply nth_error_In;exact Selected].
 pose proof(MappedCollectiveAdmission.bound_context_execution _ _ _ Contexts)as Executable.
 pose proof(coarsened_prepared_parent_scope _ _ _ _ _ Old New Selected)as Fresh.
 pose proof(owned_prepared_initial_entry _ _ _ _ _ _ _ _ New(nth_error_In _ _ Selected))as Entry.
 unfold after in Entry;rewrite(cop_body _ _ _ _ _ _ preparation)in Entry.
 rewrite<-(coalesced_entry_at_lookup _ _ _ Selected),Context in Entry.
 rewrite Entry.
 eapply coarsened_initial_cell;[rewrite<-Context;exact Executable|rewrite(coalesced_entry_at_lookup _ _ _ Selected);exact Fresh|apply coarsened_cell_members_length|].
 intros member Range;rewrite coarsened_cell_member_lookup by exact Range.
 destruct(coarsened_prepared_member_setup _ _ _ _ _ _ _ Old New Pairs Selected Range)as[virtual[local[Original[Environments[Written Rest]]]]].
 rewrite<-Context;rewrite Written;reflexivity.
Qed.

Theorem coarsened_prepared_initial_metadata:forall input original candidate staged index physical,
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 Forall2(pure_pool_setup_pair(collective_settings(prepared_initial original))(coarsened_phase_setup phase)following)
 (collective_threads(prepared_initial original))staged ->
 nth_error(collective_threads(prepared_initial candidate))index=Some physical ->
 coarsened_cell_setup bound limits factor shape(thread_context(collective_thread physical))phase
 (coarsened_parent_entry bound(coalesced_entry_environment physical))
 (fun member=>coalesced_entry_at(collective_threads(prepared_initial original))(coarsened_source_index factor index member))
 (fun member=>coalesced_entry_at staged(coarsened_source_index factor index member)).
Proof.
 intros input original candidate staged index physical Old New Pairs Selected.
 pose proof(coarsened_prepared_parent_scope _ _ _ _ _ Old New Selected)as Fresh.
 destruct(coarsened_parent_entry_facts _ _ Fresh)as[Bind[Agree[Truth Absent]]].
 constructor;[exact Absent|exact Truth| |].
 - intros member Range.
   destruct(coarsened_prepared_member_setup _ _ _ _ _ _ _ Old New Pairs Selected Range)as[virtual[local[Original[Environments Rest]]]].
   rewrite(coalesced_entry_at_lookup _ _ _ Original),Environments;exact Agree.
 - intros member Range.
   destruct(coarsened_prepared_member_setup _ _ _ _ _ _ _ Old New Pairs Selected Range)as[virtual[local[Original[Environments[Written[Setup Local]]]]]].
   rewrite(coalesced_entry_at_lookup _ _ _ Original),Local;exact Setup.
Qed.


Theorem coarsened_preparation_initialized_cells:forall input original candidate
 (certificate:operational_source_certificate(prepared_initial original)),
 owned_source_prepare _ _ _ _ before input=Returned original ->owned_source_prepare _ _ _ _ after input=Returned candidate ->
 exists staged schedule,
 let ready:=with_collective(prepared_initial original)staged(collective_memory(prepared_initial original))(collective_publications(prepared_initial original))in
 run_trace schedule(prepared_initial original)=Returned(ready,[]) /\
 reachable_collective(prepared_initial original)ready /\
 collective_memory(prepared_initial candidate)=collective_memory ready /\
 coarsened_whole_cells bound limits(source_contract_memory target)factor shape phase
 (fun index=>coarsened_parent_entry bound(coalesced_entry_at(collective_threads(prepared_initial candidate))index))
 (fun index member=>coalesced_entry_at staged(coarsened_source_index factor index member))
 (collective_threads ready)(collective_threads(prepared_initial candidate)) /\
 forall index physical,nth_error(collective_threads(prepared_initial candidate))index=Some physical ->
 coarsened_cell_setup bound limits factor shape(thread_context(collective_thread physical))phase
 (coarsened_parent_entry bound(coalesced_entry_environment physical))
 (fun member=>coalesced_entry_at(collective_threads(prepared_initial original))(coarsened_source_index factor index member))
 (fun member=>coalesced_entry_at staged(coarsened_source_index factor index member)).
Proof.
 intros input original candidate certificate Old New.
 destruct(coarsened_prepared_source_setup target source selector shape before factor preparation input original certificate Old)as[staged[schedule[Pairs[Run Ready]]]].
 exists staged,schedule;split;[exact Run|];split;[exact Ready|];split.
 - exact(coarsened_prepared_initial_memory target source selector shape before factor preparation input original candidate Old New).
 - split;[eapply coarsened_prepared_initial_cells;[exact Old|exact New|exact Pairs]|].
   intros index physical Selected;eapply coarsened_prepared_initial_metadata;[exact Old|exact New|exact Pairs|exact Selected].
Qed.

End Preparation.
