(** Actual source accesses identify their virtual owner. The checked launch
    maps that owner to the physical cell without changing accessed bytes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants Interleaving Barrier Trace AccessEvents OperationalCommutation.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPoolCorrespondence coarsen.CoarsenedGroupedPool coalesce.CoalescedPoolCorrespondence coarsen.CoarsenedCursorFrontier coarsen.CoarsenedOwnerProjection coarsen.CoarsenedAdvanceSimulation execution.OwnerProjectedTrace coalesce.CoalescedAdvanceOwners scheduling.WorkgroupEventTransport.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_advance_trace_projection:forall limits factor original pair old new index physical after schedule old_events new_events,
 checked_coarsened_launch limits factor original ->
 coarsened_grouped_pools factor original pair(collective_threads old)(collective_threads new) ->
 nth_error(collective_threads new)index=Some physical ->
 coarsened_advance_fragment factor(launch_participant_context(coarsened_launch factor original)(Z.of_nat index))index schedule old_events new_events ->
 run_trace schedule old=Returned(after,old_events) ->
 owner_projected_trace(coarsened_owner factor)(fun block=>block)old_events new_events.
Proof.
 intros limits factor original pair old new index physical after schedule old_events new_events Checked Groups Selected Fragment Run.
 destruct Fragment as[|member observation Range];[constructor|].
 destruct observation as[event|];[|constructor].
 pose proof(coalesced_singleton_trace_action _ _ _ _ Run)as Advance.
 destruct(coalesced_traced_memory_access _ _ _ _ Advance)as[logical[Original Access]].
 destruct(coarsened_grouped_lookup limits factor original pair Checked _ _ index physical member Groups Selected Range)
 as[actual[Lookup[Found Context]]];rewrite Original in Found;injection Found as <-.
 assert(Owner:event_owner event=physical_access_context(thread_context(collective_thread logical))).
 { exact(proj2(thread_access_valid _ _ _ _ _ _ Access)). }
 pose proof(coarsened_ordered_pool_contexts _ _ _ _ Checked(cgp_target_order _ _ _ _ _ Groups))as Contexts.
 pose proof(proj1(Forall_forall _ _)Contexts _ (nth_error_In _ _ Selected))as Bound.
 destruct(check_bound_launch_context_sound _ _ _ Bound)as[Shape Valid].
 assert(RangeZ:0<=Z.of_nat member<factor).
 { destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor _]]].
   apply Nat2Z.inj_lt in Range;rewrite Z2Nat.id in Range by lia;lia. }
 assert(Projected:coarsened_owner factor(event_owner event)=
 physical_access_context(launch_participant_context(coarsened_launch factor original)(Z.of_nat index))).
 { rewrite Owner,Context,(coarsened_virtual_owner_projected limits factor original(thread_context(collective_thread physical))(Z.of_nat member)Checked Shape Valid RangeZ).
   rewrite(coalesced_pool_order_context _ _ _ _(cgp_target_order _ _ _ _ _ Groups)Selected);reflexivity. }
 constructor;[|constructor];rewrite<-Projected;constructor.
Qed.
