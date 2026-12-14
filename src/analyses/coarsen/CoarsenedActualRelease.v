(** A successful physical release constructs the actual original release. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Trace Progress CollectiveRank
 OperationalConfluence BlockCommutation.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedCellState coarsen.CoarsenedCellRelease coarsen.CoarsenedWholeCells coarsen.CoarsenedMemberStatus coarsen.CoarsenedGroupedPool coarsen.CoarsenedPoolCorrespondence coalesce.CoalescedPoolCorrespondence coalesce.CoalescedReleaseSimulation coarsen.CoarsenedPhaseReplay collective.OrdinaryBarrierArrival collective.CollectivePostReplay.
Import ListNotations.

Definition coarsened_block_publication source threads block:barrier_publication:={|
 publication_block:=block;publication_occurrence:={|occurrence_site:=barrier_site(coarsened_phase_barrier source);
 occurrence_loops:=[];occurrence_generation:=0|};publication_participants:=collective_owners(block_participants block threads)|}.

Theorem coarsened_actual_block_release:forall bound limits cfg factor original source parents setups old new index final events,
 checked_coarsened_launch limits factor original ->
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads old)(collective_threads new) ->
 collective_valid old ->traced_action(ReleaseBlock index)new=Returned(final,events) ->
 exists source_index after old_publication new_publication,
 traced_action(ReleaseBlock source_index)old=Returned(after,[PublicationEvent old_publication]) /\
 events=[PublicationEvent new_publication] /\
 publication_block old_publication=publication_block new_publication /\
 publication_occurrence old_publication=publication_occurrence new_publication /\
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads after)(collective_threads final) /\
 collective_memory after=collective_memory old /\collective_memory final=collective_memory new.
Proof.
 intros bound limits cfg factor original source parents setups old new index final events Checked Groups Valid Traced.
 destruct(traced_release_origin _ _ _ _ Traced)as[thread[wait[Selected[Waiting[Guards[Ready[Final Events]]]]]]].
 set(physical:=launch_participant_context(coarsened_launch factor original)(Z.of_nat index)).
 pose proof(cgp_cells _ _ _ _ _ Groups _ _ Selected)as Cell.
 destruct(coarsened_waiting_cell_members _ _ _ _ _ _ _ _ _ _ _ _ Cell Waiting)as[Thread Status].
 assert(ReadyPhysical:forall peer,In peer(block_participants(block_of_thread thread)(collective_threads new)) ->
 exists arrival,collective_wait peer=Some arrival).
 { intros peer Inside;apply forallb_forall with(x:=peer)in Ready;[|exact Inside].
   destruct(waiting_matches_sound _ _ Ready)as[arrival[Arrival Rest]];eauto. }
 assert(Range:(0<Z.to_nat factor)%nat).
 { destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor Rest]]];lia. }
 destruct(coarsened_status_all_complete _ _ _ _ Status 0%nat Range)as[logical[Slot[env[Logical Agree]]]].
 rewrite coarsened_cell_member_lookup in Slot by exact Range;injection Slot as Original.
 rewrite Logical in Original.
 assert(Block:context_block(physical_access_context(coarsened_virtual_context factor original physical 0))=block_of_thread thread).
 { rewrite Thread;change(context_block(physical_access_context(coarsened_virtual_context factor original physical 0))=
 context_block(physical_access_context physical));apply coarsened_virtual_context_keeps_block_owner;reflexivity. }
 assert(SourceComplete:block_completeb(settings_shape(collective_settings old))
 (context_block(physical_access_context(coarsened_virtual_context factor original physical 0)))(collective_owners(collective_threads old))=true).
 { exact(coalesced_valid_block_complete _ _ _ Valid Original). }
 assert(SourceReady:forall peer,In peer(block_participants(context_block(physical_access_context(coarsened_virtual_context factor original physical 0)))(collective_threads old)) ->
 exists context local,peer=arrived_ordinary_thread context 0 ReturnExit[](coarsened_phase_barrier source)(coarsened_phase_after source)local FinishThread).
 { intros peer Inside;rewrite Block in Inside;eapply coarsened_whole_cells_logical_waiters;[exact Checked|exact Groups|exact ReadyPhysical|exact Inside]. }
 pose proof(coarsened_phase_complete_block_release old(coarsened_source_index factor index 0)
 (coarsened_virtual_context factor original physical 0)0(coarsened_phase_barrier source)(coarsened_phase_after source)env
 Original(proj2(proj2 Valid))SourceComplete SourceReady)as Source.
 set(old_publication:=coarsened_block_publication source(collective_threads old)(block_of_thread thread)).
 set(after:=with_collective old(map(release_thread(block_of_thread thread))(collective_threads old))(collective_memory old)
 (old_publication::collective_publications old)).
 rewrite Block in Source.
 change(traced_action(ReleaseBlock(coarsened_source_index factor index 0))old=Returned(after,[PublicationEvent old_publication]))in Source.
 exists(coarsened_source_index factor index 0),after,old_publication,(release_publication thread wait(collective_threads new)).
 split;[exact Source|];split;[exact Events|];split;[reflexivity|];split.
 - unfold old_publication,coarsened_block_publication,release_publication;cbn[publication_occurrence].
   rewrite Thread in Waiting;cbn[arrived_ordinary_thread collective_wait]in Waiting;injection Waiting as <-;reflexivity.
 - split.
   + rewrite Final;unfold after,released_state;cbn[with_collective collective_threads].
     eapply coarsened_whole_cells_release;[exact Checked|exact Groups|exact ReadyPhysical].
   + split;[reflexivity|rewrite Final;reflexivity].
Qed.
Theorem coarsened_admitted_block_release:forall bound limits cfg factor original source parents setups
 initial(certificate:operational_source_certificate initial)old new index final events,
 checked_coarsened_launch limits factor original ->reachable_collective initial old ->
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads old)(collective_threads new) ->
 traced_action(ReleaseBlock index)new=Returned(final,events) ->
 exists source_index after old_publication new_publication,
 traced_action(ReleaseBlock source_index)old=Returned(after,[PublicationEvent old_publication]) /\
 events=[PublicationEvent new_publication] /\
 publication_block old_publication=publication_block new_publication /\
 publication_occurrence old_publication=publication_occurrence new_publication /\
 coarsened_whole_cells bound limits cfg factor original source parents setups(collective_threads after)(collective_threads final) /\
 collective_memory after=collective_memory old /\collective_memory final=collective_memory new /\
 reachable_collective initial after.
Proof.
 intros bound limits cfg factor original source parents setups initial certificate old new index final events Checked Reach Groups Traced.
 assert(Valid:collective_valid old)by(eapply reachable_collective_valid;[exact(source_valid _ certificate)|exact Reach]).
 destruct(coarsened_actual_block_release _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Groups Valid Traced)
 as[source_index[after[old_publication[new_publication[Source[Events[Block[Occurrence[Cells[OldMemory NewMemory]]]]]]]]]].
 exists source_index,after,old_publication,new_publication;split;[exact Source|];split;[exact Events|];split;[exact Block|];
 split;[exact Occurrence|];split;[exact Cells|];split;[exact OldMemory|];split;[exact NewMemory|].
 eapply ReachAction;[exact Reach|exact Source].
Qed.
