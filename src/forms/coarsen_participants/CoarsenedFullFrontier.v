(** Complete cells derive each selected event from the source without a uniform SSA scope. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents Ordering
 Progress OperationalConfluence OperationalCommutation OperationalFork.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedWholeCells coarsen.CoarsenedGroupedPool coarsen.CoarsenedPoolCorrespondence coalesce.CoalescedPoolCorrespondence.
From Kcert.Forms.coarsen_participants Require Import CoarsenedCellFrontier.
From Kcert.Analyses Require Import coarsen.CoarsenedCursorFrontier scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport admission.MappedCollectiveAdmission.
Import ListNotations.

Theorem coarsened_full_cell_event_reflection:forall bound limits cfg factor original phase parents setups
 initial(certificate:operational_source_certificate initial)old new,
 checked_coarsened_launch limits factor original ->reachable_collective initial old ->
 collective_settings old={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|} ->
 collective_settings new={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 collective_capabilities new=collective_capabilities old ->collective_memory new=collective_memory old ->
 memory_nonprivate_domains(collective_memory old) ->
 (forall index,lookup_scalar(parents index)bound=Returned(Bits(Integer W1)1)) ->
 coarsened_whole_cells bound limits cfg factor original phase parents setups(collective_threads old)(collective_threads new) ->
 forall index after events event,
 traced_action(AdvanceThread index)new=Returned(after,events) ->In(MemoryEvent event)events ->
 exists member original_after original_events original_event owner,
 (member<Z.to_nat factor)%nat /\
 traced_action(AdvanceThread(coarsened_source_index factor index member))old=Returned(original_after,original_events) /\
 In(MemoryEvent original_event)original_events /\event=event_with_owner owner original_event.
Proof.
 intros bound limits cfg factor original phase parents setups initial certificate old new
 Checked Reach OldSettings NewSettings Caps Memory Domains Truth Groups index after events event Advance Inside.
 destruct(traced_advance_origin _ _ _ _ Advance)as[thread[next[written[observation[Selected Rest]]]]].
 pose proof(coarsened_ordered_pool_contexts _ _ _ _(Checked)(cgp_target_order _ _ _ _ _ Groups))as Contexts.
 apply Forall_forall with(x:=thread)in Contexts;[|eapply nth_error_In;exact Selected].
 pose proof(coalesced_pool_order_context _ _ _ _(cgp_target_order _ _ _ _ _ Groups)Selected)as Canonical.
 pose proof Contexts as CanonicalContext;rewrite Canonical in CanonicalContext.
 destruct(coarsened_complete_cell_frontier _ _ _ _ _ _ _ _ _ _ _ (Truth index)
 (bound_context_execution _ _ _ CanonicalContext)(cgp_cells _ _ _ _ _ Groups _ _ Selected))as[member[observations Cursor]].
 destruct(coarsened_cursor_cell_reflection bound observations limits cfg factor original member initial certificate old new index thread
 Checked Reach OldSettings NewSettings Caps Memory Domains Contexts Selected Cursor after events event Advance Inside)
 as[original_after[original_events[original_event[owner Result]]]].
 exists member,original_after,original_events,original_event,owner;exact Result.
Qed.

Theorem coarsened_full_cells_nonconflicting:forall bound limits cfg factor original phase parents setups
 initial(certificate:operational_source_certificate initial)old new,
 checked_coarsened_launch limits factor original ->reachable_collective initial old ->
 collective_settings old={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|} ->
 collective_settings new={|settings_limits:=limits;settings_shape:=coarsened_launch factor original;settings_memory:=cfg|} ->
 collective_capabilities new=collective_capabilities old ->collective_memory new=collective_memory old ->
 memory_nonprivate_domains(collective_memory old) ->
 (forall index,lookup_scalar(parents index)bound=Returned(Bits(Integer W1)1)) ->
 coarsened_whole_cells bound limits cfg factor original phase parents setups(collective_threads old)(collective_threads new) ->
 frontier_nonconflicting new.
Proof.
 intros bound limits cfg factor original phase parents setups initial certificate old new
 Checked Reach OldSettings NewSettings Caps Memory Domains Truth Groups
 first second left right first_events second_events Different First Second a b A B Conflict.
 destruct(coarsened_full_cell_event_reflection _ _ _ _ _ _ _ _ initial certificate old new
 Checked Reach OldSettings NewSettings Caps Memory Domains Truth Groups _ _ _ _ First A)
 as[first_member[old_left[old_first[a0[owner_a[FirstRange[OldFirst[OldA EqualA]]]]]]]].
 destruct(coarsened_full_cell_event_reflection _ _ _ _ _ _ _ _ initial certificate old new
 Checked Reach OldSettings NewSettings Caps Memory Domains Truth Groups _ _ _ _ Second B)
 as[second_member[old_right[old_second[b0[owner_b[SecondRange[OldSecond[OldB EqualB]]]]]]]].
 assert(Factor:(0<factor)%Z)by(destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Positive Rest]]];lia).
 subst a b.
 eapply(source_independent_frontier initial certificate old Reach _ _ _ _ _ _
 (coarsened_source_indices_distinct _ _ _ _ _ Factor FirstRange SecondRange Different)
 OldFirst OldSecond _ _ OldA OldB).
 apply(proj1(reowned_byte_conflict owner_a owner_b a0 b0));exact Conflict.
Qed.
