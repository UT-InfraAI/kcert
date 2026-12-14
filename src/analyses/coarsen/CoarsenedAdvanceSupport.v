(** Shared scheduler support for complete coarsened cells. Generated silent
    steps retain the source pool. A paired update changes one logical member
    and its physical cell while every other cell keeps its projection. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace OperationalCommutation.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPoolCorrespondence coarsen.CoarsenedGroupedPool coarsen.CoarsenedCursorFrontier coarsen.CoarsenedWholeCells coarsen.CoarsenedCellState coarsen.CoarsenedMemberStatus coalesce.CoalescedPoolCorrespondence collective.CollectivePostReplay collective.OrdinaryCollectiveReplay.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_active_member_selected:forall factor pool index cursor completed pending active,
 coarsened_member_status(Z.to_nat factor)cursor completed
 (fun member thread=>if Nat.eqb member cursor then thread=active else pending member thread)
 (coarsened_cell_members factor pool index) ->
 (cursor<Z.to_nat factor)%nat ->nth_error pool(coarsened_source_index factor index cursor)=Some active.
Proof.
 intros factor pool index cursor completed pending active Status Range.
 destruct(coarsened_status_selected _ _ _ _ _ Status Range)as[thread[Selected Same]].
 rewrite Nat.eqb_refl in Same;subst thread.
 rewrite coarsened_cell_member_lookup in Selected by exact Range;injection Selected;auto.
Qed.

Theorem coarsened_whole_paired_member_update:forall bound limits cfg factor original source parents setups
 old_pool new_pool index member old physical old_after after,
 checked_coarsened_launch limits factor original ->
 coarsened_whole_cells bound limits cfg factor original source parents setups old_pool new_pool ->
 nth_error old_pool(coarsened_source_index factor index member)=Some old ->
 nth_error new_pool index=Some physical ->(member<Z.to_nat factor)%nat ->
 thread_context(collective_thread old_after)=thread_context(collective_thread old) ->
 thread_context(collective_thread after)=thread_context(collective_thread physical) ->
 coarsened_cell_state bound limits cfg factor original
 (launch_participant_context(coarsened_launch factor original)(Z.of_nat index))source(parents index)(setups index)
 (coarsened_replace_member member old_after(coarsened_cell_members factor old_pool index))after ->
 coarsened_whole_cells bound limits cfg factor original source parents setups
 (replace_collective(coarsened_source_index factor index member)old_after old_pool)
 (replace_collective index after new_pool).
Proof.
 intros bound limits cfg factor original source parents setups old_pool new_pool index member old physical old_after after
 Checked Groups Original Selected Range OldContext NewContext Cell.
 eapply(coarsened_grouped_paired_update limits factor original _ Checked);
 [exact Groups|exact Original|exact Selected|exact Range|exact OldContext|exact NewContext|].
 rewrite(coarsened_cell_members_update factor old_pool index member old old_after);
 [exact Cell| |exact Range|exact Original].
 destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor _]]];lia.
Qed.

Theorem coarsened_whole_silent_advance:forall bound limits cfg factor original source parents setups
 old new index physical generation current next,
 checked_coarsened_launch limits factor original ->
 collective_settings new={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads old)(collective_threads new) ->
 nth_error(collective_threads new)index=Some(nonwaiting_thread physical generation current) ->
 step_thread(launch_index_width limits)cfg(PhysicalContext limits physical)current(collective_memory new)=
 Returned(next,collective_memory new) ->
 thread_access(launch_index_width limits)cfg(PhysicalContext limits physical)current(collective_memory new)=Returned None ->
 coarsened_cell_state bound limits cfg factor original
 (launch_participant_context(coarsened_launch factor original)(Z.of_nat index))source(parents index)(setups index)
 (coarsened_cell_members factor(collective_threads old)index)(nonwaiting_thread physical generation next) ->
 traced_action(AdvanceThread index)new=
 Returned(nonwaiting_update new index physical generation next(collective_memory new),[]) /\
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads old)
 (collective_threads(nonwaiting_update new index physical generation next(collective_memory new))).
Proof.
 intros bound limits cfg factor original source parents setups old new index physical generation current next
 Checked Settings Groups Selected Step Access Cell.
 pose proof(coarsened_ordered_pool_contexts limits factor original(collective_threads new)Checked(cgp_target_order _ _ _ _ _ Groups))as Contexts.
 pose proof(proj1(Forall_forall _ _)Contexts _ (nth_error_In _ _ Selected))as Context.
 split.
 - apply traced_advance_construct with(thread:=nonwaiting_thread physical generation current)(observation:=None);[exact Selected| |].
   + rewrite Settings;eapply successful_nonwaiting_collective_step;[exact Context|exact Step].
   + unfold collective_access;rewrite Settings;exact Access.
 - cbn[nonwaiting_update with_collective collective_threads].
   eapply coarsened_grouped_target_update;[exact Groups|exact Selected|reflexivity|exact Cell].
Qed.
