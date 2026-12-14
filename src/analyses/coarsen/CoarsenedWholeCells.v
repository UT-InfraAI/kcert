(** Complete-launch cell relations preserve grouped participant coverage and
    all retained member states across a physical workgroup release. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import coarsen.CoarsenedPhaseProgram coarsen.CoarsenedLaunch coarsen.CoarsenedPoolCorrespondence coarsen.CoarsenedGroupedPool coalesce.CoalescedPoolCorrespondence coarsen.CoarsenedCellState coarsen.CoarsenedCellRelease coarsen.CoarsenedMemberStatus collective.OrdinaryBarrierArrival collective.CollectivePostReplay.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_other_block_cell_release:forall limits factor original pair old_pool new_pool index physical block,
 checked_coarsened_launch limits factor original ->coarsened_grouped_pools factor original pair old_pool new_pool ->
 nth_error new_pool index=Some physical ->block_of_thread physical<>block ->
 map(option_map(release_thread block))(coarsened_cell_members factor old_pool index)=coarsened_cell_members factor old_pool index.
Proof.
 intros limits factor original pair old_pool new_pool index physical block Checked Groups Selected Different.
 apply nth_error_ext;intro member;rewrite nth_error_map.
 destruct(lt_dec member(Z.to_nat factor))as[Range|Outside].
 - destruct(coarsened_grouped_lookup limits factor original pair Checked old_pool new_pool index physical member Groups Selected Range)
   as[virtual[Lookup[Virtual Context]]].
   rewrite Lookup;cbn[option_map];rewrite release_thread_other_block;[reflexivity|].
   unfold block_of_thread;rewrite Context.
   rewrite coarsened_virtual_context_keeps_block_owner;[exact Different|].
   rewrite(coalesced_pool_order_context _ _ _ _(cgp_target_order _ _ _ _ _ Groups)Selected);reflexivity.
 - assert(NoneFound:nth_error(coarsened_cell_members factor old_pool index)member=None).
   { apply nth_error_None;rewrite coarsened_cell_members_length;lia. }
   rewrite NoneFound;reflexivity.
Qed.

Definition coarsened_whole_cells bound limits cfg factor original source
 (parents:nat->runtime_environment)(setups:nat->nat->runtime_environment):=
 coarsened_grouped_pools factor original(fun index=>coarsened_cell_state bound limits cfg factor original
 (launch_participant_context(coarsened_launch factor original)(Z.of_nat index))source(parents index)(setups index)).

Theorem coarsened_whole_cells_release:forall bound limits cfg factor original source parents setups old_pool new_pool block,
 checked_coarsened_launch limits factor original ->
 coarsened_whole_cells bound limits cfg factor original source parents setups old_pool new_pool ->
 (forall thread,In thread(block_participants block new_pool) ->exists wait,collective_wait thread=Some wait) ->
 coarsened_whole_cells bound limits cfg factor original source parents setups
 (map(release_thread block)old_pool)(map(release_thread block)new_pool).
Proof.
 intros bound limits cfg factor original source parents setups old_pool new_pool block Checked Groups Ready.
 eapply(coarsened_grouped_map factor original _);[exact Groups|apply release_thread_context|apply release_thread_context|].
 intros index thread Selected Cell.
 set(physical:=launch_participant_context(coarsened_launch factor original)(Z.of_nat index)).
 assert(Context:thread_context(collective_thread thread)=physical).
 { eapply coalesced_pool_order_context;[exact(cgp_target_order _ _ _ _ _ Groups)|exact Selected]. }
 destruct(N.eq_dec(context_block(physical_access_context physical))block)as[Same|Different].
 - assert(Member:In thread(block_participants block new_pool)).
   { unfold block_participants;apply filter_In;split;[eapply nth_error_In;exact Selected|].
     apply N.eqb_eq;unfold block_of_thread;rewrite Context;exact Same. }
   destruct(Ready _ Member)as[wait Waiting].
   destruct(coarsened_waiting_cell_members _ _ _ _ _ _ _ _ _ _ _ _ Cell Waiting)as[Thread Status];subst thread.
   eapply coarsened_waiting_cell_release;[reflexivity|exact Same|exact Status].
 - rewrite(coarsened_other_block_cell_release limits factor original _ old_pool new_pool index thread block Checked Groups Selected
   ltac:(unfold block_of_thread;rewrite Context;exact Different)).
   rewrite release_thread_other_block;[exact Cell|unfold block_of_thread;rewrite Context;exact Different].
Qed.

Theorem coarsened_whole_cells_logical_waiters:forall bound limits cfg factor original source parents setups old_pool new_pool block,
 checked_coarsened_launch limits factor original ->
 coarsened_whole_cells bound limits cfg factor original source parents setups old_pool new_pool ->
 (forall thread,In thread(block_participants block new_pool) ->exists wait,collective_wait thread=Some wait) ->
 forall virtual,In virtual(block_participants block old_pool) ->
 exists context env,virtual=arrived_ordinary_thread context 0 ReturnExit[](coarsened_phase_barrier source)
 (coarsened_phase_after source)env FinishThread.
Proof.
 intros bound limits cfg factor original source parents setups old_pool new_pool block Checked Groups Ready virtual Member.
 unfold block_participants in Member;apply filter_In in Member as[Inside Block];apply N.eqb_eq in Block.
 apply In_nth_error in Inside as[position Selected].
 pose proof(coalesced_pool_order_length _ _(cgp_source_order _ _ _ _ _ Groups))as OldLength.
 assert(Bound:(position<Z.to_nat(launch_participant_count original))%nat).
 { rewrite<-OldLength;apply nth_error_Some;rewrite Selected;discriminate. }
 destruct(coarsened_source_index_coverage _ _ _ _ Checked Bound)as[index[member[Index[Range Position]]]];subst position.
 destruct(coalesced_pool_lookup_exists new_pool index ltac:(rewrite(coalesced_pool_order_length _ _(cgp_target_order _ _ _ _ _ Groups));exact Index))
 as[physical Physical].
 destruct(coarsened_grouped_lookup limits factor original _ Checked old_pool new_pool index physical member Groups Physical Range)
 as[actual[Lookup[Original Context]]];rewrite Selected in Original;injection Original as <-.
 assert(Shape:context_launch(thread_context(collective_thread physical))=coarsened_launch factor original).
 { rewrite(coalesced_pool_order_context _ _ _ _(cgp_target_order _ _ _ _ _ Groups)Physical);reflexivity. }
 assert(PhysicalBlock:block_of_thread physical=block).
 { unfold block_of_thread in Block|-*;rewrite Context,coarsened_virtual_context_keeps_block_owner in Block by exact Shape;exact Block. }
 assert(PhysicalMember:In physical(block_participants block new_pool)).
 { unfold block_participants;apply filter_In;split;[eapply nth_error_In;exact Physical|apply N.eqb_eq;exact PhysicalBlock]. }
 destruct(Ready _ PhysicalMember)as[wait Waiting].
 pose proof(cgp_cells _ _ _ _ _ Groups _ _ Physical)as Cell.
 destruct(coarsened_waiting_cell_members _ _ _ _ _ _ _ _ _ _ _ _ Cell Waiting)as[PhysicalExact Status].
 destruct(coarsened_status_all_complete _ _ _ _ Status member Range)as[thread[Found[env[Thread Agree]]]].
 rewrite Lookup in Found;injection Found as <-;do 2 eexists;exact Thread.
Qed.
