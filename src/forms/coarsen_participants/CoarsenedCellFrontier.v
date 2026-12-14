(** Every complete cell state supplies the concrete frontier projection.
    Different blocks may be in different phases and use different SSA scopes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import execution.BoundedStructured coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseControl coarsen.CoarsenedCellState coarsen.CoarsenedMemberStatus coarsen.CoarsenedCellControl coarsen.CoarsenedCursorFrontier coarsen.CoarsenedMemberBoundary scheduling.SilentThreadPath scheduling.ThreadFragmentContext execution.VoidScopeControl collective.CollectivePostReplay coarsen.CoarsenedPostEntry execution.RegionExitTransport.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_complete_cell_frontier:forall bound limits cfg factor original physical source parent setups members thread,
 lookup_scalar parent bound=Returned(Bits(Integer W1)1) ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->
 coarsened_cell_state bound limits cfg factor original physical source parent setups members thread ->
 exists member observations,
 coarsened_cell_frontier_cursor bound observations limits cfg factor original member members thread.
Proof.
 intros bound limits cfg factor original physical source parent setups members thread Truth Context Cell.
 destruct Cell as[cursor current remaining Status Path|
 cursor first current remaining local_setup following Range Status Following Cursor Live|
 Status|cursor current remaining Status Path|
 cursor first current remaining local_setup following source_after Range Status Following Cursor Live|Status].
 - destruct remaining as[|remaining].
   + inversion Path;subst current.
     destruct(lt_dec cursor(Z.to_nat factor))as[Range|Last].
     * rewrite coarsened_pre_selection_next by exact Range.
       unfold coarsened_phase_member.
       exists cursor,[];eapply CoarsenedCursorSilent with(remaining:=0%nat).
       apply void_scope_entry_path;assumption.
     * destruct Status as[Length[Bound States]];assert(cursor=Z.to_nat factor)by lia;subst cursor.
       unfold coarsened_pre_selection;rewrite coarsened_remaining_at_end.
       exists 0%nat,[];apply CoarsenedCursorBarrier.
   + exists cursor,[];eapply CoarsenedCursorSilent;exact Path.
 - exists cursor,(structured_region_identities(fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))).
   destruct(coarsened_status_selected _ _ _ _ _ Status Range)as[old[Selected State]].
   rewrite Nat.eqb_refl in State;subst old.
   eapply CoarsenedCursorMember;[exact Range|exact Selected|exact Cursor].
 - exists 0%nat,[];eapply CoarsenedCursorWaiting;reflexivity.
 - destruct remaining as[|remaining].
   + inversion Path;subst current.
     destruct(lt_dec cursor(Z.to_nat factor))as[Range|Last].
     * rewrite coarsened_post_selection_next by exact Range.
       unfold coarsened_phase_member.
       exists cursor,[];eapply CoarsenedCursorSilent with(remaining:=0%nat).
       apply void_scope_entry_path;assumption.
     * destruct Status as[Length[Bound States]];assert(cursor=Z.to_nat factor)by lia;subst cursor.
       unfold coarsened_post_selection;rewrite coarsened_remaining_at_end.
       exists 0%nat,[];eapply CoarsenedCursorSilent with(remaining:=0%nat)(final:=ThreadFinished).
       econstructor;[|constructor];intro memory;split;[|reflexivity].
       unfold step_thread;rewrite Context;reflexivity.
   + exists cursor,[];eapply CoarsenedCursorSilent;exact Path.
 - exists cursor,(structured_region_identities(coarsened_phase_after source)).
   destruct(coarsened_status_selected _ _ _ _ _ Status Range)as[old[Selected State]].
   rewrite Nat.eqb_refl in State;subst old.
   eapply CoarsenedCursorMember;[exact Range|exact Selected|exact Cursor].
 - exists 0%nat,[];apply CoarsenedCursorFinished.
Qed.
