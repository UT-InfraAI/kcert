(** Complete cell completion implies completion of every retained logical member. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory CompactParticipants ThreadStep Interleaving Barrier Progress.
From Kcert.Analyses Require Import coarsen.CoarsenedCellState coarsen.CoarsenedLaunch collective.MemberCursorProgress scheduling.ThreadFragmentContext collective.FragmentInternalProgress scheduling.SilentThreadPath collective.CollectivePostReplay coarsen.CoarsenedWholeCells coarsen.CoarsenedGroupedPool coarsen.CoarsenedPoolCorrespondence coalesce.CoalescedPoolCorrespondence coarsen.CoarsenedMemberStatus.

Theorem coarsened_cell_finished_members:forall bound limits cfg factor original physical source parent setups members thread,
 coarsened_cell_state bound limits cfg factor original physical source parent setups members thread ->
 thread_state(collective_thread thread)=ThreadFinished ->
 thread=nonwaiting_thread physical 1 ThreadFinished /\
 coarsened_member_status(Z.to_nat factor)(Z.to_nat factor)
 (fun member thread=>thread=coarsened_finished_member factor original physical member)
 (coarsened_resumed_member factor original physical source setups)members.
Proof.
 intros bound limits cfg factor original physical source parent setups members thread Cell Finished.
 destruct Cell as[cursor current remaining Status Path|
 cursor first current remaining local_setup following Range Status Following Cursor Live|
 Status|cursor current remaining Status Path|
 cursor first current remaining local_setup following source_after Range Status Following Cursor Live|Status].
 - exfalso;eapply silent_path_unfinished;[exact Path| |exact Finished];discriminate.
 - exfalso;eapply workgroup_member_cursor_unfinished;[exact Cursor| |exact Finished].
   intro End;apply fragment_control_finished_iff in End;contradiction.
 - discriminate.
 - exfalso;eapply silent_path_unfinished;[exact Path| |exact Finished];discriminate.
 - exfalso;eapply workgroup_member_cursor_unfinished;[exact Cursor| |exact Finished].
   intro End;apply fragment_control_finished_iff in End;contradiction.
 - auto.
Qed.


Theorem coarsened_whole_finished:forall bound limits cfg factor original source parents setups old new,
 checked_coarsened_launch limits factor original ->
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads old)(collective_threads new) ->
 collective_finished new ->collective_finished old.
Proof.
 intros bound limits cfg factor original source parents setups old new Checked Groups Finished.
 apply Forall_forall;intros actual Inside;apply In_nth_error in Inside as[position Selected].
 pose proof(coalesced_pool_order_length _ _(cgp_source_order _ _ _ _ _ Groups))as OldLength.
 assert(Bound:(position<Z.to_nat(launch_participant_count original))%nat).
 { rewrite<-OldLength;apply nth_error_Some;rewrite Selected;discriminate. }
 destruct(coarsened_source_index_coverage _ _ _ _ Checked Bound)as[index[member[Index[Range Position]]]];subst position.
 destruct(coalesced_pool_lookup_exists(collective_threads new)index
 ltac:(rewrite(coalesced_pool_order_length _ _(cgp_target_order _ _ _ _ _ Groups));exact Index))as[physical Physical].
 destruct(coarsened_grouped_lookup limits factor original _ Checked _ _ index physical member Groups Physical Range)
 as[logical[Lookup[Original Context]]];rewrite Selected in Original;injection Original as <-.
 pose proof(proj1(Forall_forall _ _)Finished physical(nth_error_In _ _ Physical))as[Done Waiting].
 pose proof(cgp_cells _ _ _ _ _ Groups _ _ Physical)as Cell.
 destruct(coarsened_cell_finished_members _ _ _ _ _ _ _ _ _ _ _ Cell Done)as[Exact Status].
 destruct(coarsened_status_all_complete _ _ _ _ Status member Range)as[logical[Found End]].
 rewrite Lookup in Found;injection Found as <-;rewrite End;split;reflexivity.
Qed.
