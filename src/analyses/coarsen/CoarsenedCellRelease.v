(** A complete physical cell release resumes every retained logical member.
    The original post environments survive and both generations advance once. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseControl coarsen.CoarsenedPhaseReplay coarsen.CoarsenedCellState coarsen.CoarsenedMemberStatus coarsen.CoarsenedCellControl coarsen.CoarsenedMemberBoundary coarsen.CoarsenedPostEntry coarsen.CoarsenedGroupedPool collective.OrdinaryBarrierArrival collective.CollectivePostReplay scheduling.SilentThreadPath scheduling.ThreadFragmentContext.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_waiting_member_release:forall factor original physical source setups member thread block,
 context_launch physical=coarsened_launch factor original ->context_block(physical_access_context physical)=block ->
 coarsened_waiting_member factor original physical source setups member thread ->
 coarsened_resumed_member factor original physical source setups member(release_thread block thread).
Proof.
 intros factor original physical source setups member thread block Shape Block[env[-> Agree]].
 unfold coarsened_resumed_member;exists env;split;[|exact Agree].
 rewrite coarsened_phase_release_resumes_member;[reflexivity|].
 rewrite coarsened_virtual_context_keeps_block_owner by exact Shape;exact Block.
Qed.

Theorem coarsened_waiting_status_release:forall factor original physical source setups members block,
 context_launch physical=coarsened_launch factor original ->context_block(physical_access_context physical)=block ->
 coarsened_member_status(Z.to_nat factor)(Z.to_nat factor)
 (coarsened_waiting_member factor original physical source setups)
 (fun member thread=>thread=coarsened_prepared_member factor original physical source setups member)members ->
 coarsened_member_status(Z.to_nat factor)0(fun member thread=>thread=coarsened_finished_member factor original physical member)
 (coarsened_resumed_member factor original physical source setups)(map(option_map(release_thread block))members).
Proof.
 intros factor original physical source setups members block Shape Block Status.
 destruct Status as[Length[Cursor States]].
 split;[rewrite length_map;exact Length|];split;[lia|].
 intros member Range;destruct(States member Range)as[thread[Found Waiting]].
 rewrite(proj2(Nat.ltb_lt _ _)Range)in Waiting.
 exists(release_thread block thread);split;[rewrite nth_error_map,Found;reflexivity|].
 cbn[Nat.ltb];eapply coarsened_waiting_member_release;eassumption.
Qed.

Theorem coarsened_post_selection_zero:forall factor original bound source parent,
 coarsened_post_selection factor original bound source parent 0=
 ThreadRunning ReturnExit[](coarsened_phase_following factor original bound source)parent FinishThread.
Proof.
 intros;unfold coarsened_post_selection,coarsened_phase_remaining,coarsened_phase_following,coarsened_phase_member_calls.
 rewrite Nat.sub_0_r;reflexivity.
Qed.

Theorem coarsened_waiting_cell_release:forall bound limits cfg factor original physical source parent setups members block,
 context_launch physical=coarsened_launch factor original ->context_block(physical_access_context physical)=block ->
 coarsened_member_status(Z.to_nat factor)(Z.to_nat factor)
 (coarsened_waiting_member factor original physical source setups)
 (fun member thread=>thread=coarsened_prepared_member factor original physical source setups member)members ->
 coarsened_cell_state bound limits cfg factor original physical source parent setups
 (map(option_map(release_thread block))members)
 (release_thread block(arrived_ordinary_thread physical 0 ReturnExit[](coarsened_phase_barrier source)
 (coarsened_phase_following factor original bound source)parent FinishThread)).
Proof.
 intros bound limits cfg factor original physical source parent setups members block Shape Block Status.
 rewrite coarsened_phase_release_resumes_member by exact Block.
 eapply CoarsenedCellPostController with(cursor:=0%nat)(remaining:=0%nat).
 - eapply coarsened_waiting_status_release;eassumption.
 - rewrite coarsened_post_selection_zero;constructor.
Qed.

Theorem coarsened_waiting_cell_members:forall bound limits cfg factor original physical source parent setups members thread wait,
 coarsened_cell_state bound limits cfg factor original physical source parent setups members thread ->collective_wait thread=Some wait ->
 thread=arrived_ordinary_thread physical 0 ReturnExit[](coarsened_phase_barrier source)
 (coarsened_phase_following factor original bound source)parent FinishThread /\
 coarsened_member_status(Z.to_nat factor)(Z.to_nat factor)
 (coarsened_waiting_member factor original physical source setups)
 (fun member thread=>thread=coarsened_prepared_member factor original physical source setups member)members.
Proof.
 intros bound limits cfg factor original physical source parent setups members thread wait Cell Waiting.
 destruct Cell;cbn[nonwaiting_thread collective_wait]in Waiting;try discriminate;split;[reflexivity|assumption].
Qed.
