(** * Discharging Plan.v's hypotheses for the [loop.map_group_pipeline] kernel (#1639 step 3b, item (2)).
    This file: the pool facts (from Pool.v), the initial start control and the initial frozen memory.
    Remaining (see STATUS "Plan agent"): gp_start_views, gp_ready_step, gp_thread_phase from RunSpec P1-P4. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory AddressBinding LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses.coalesce Require Import CoalescedPoolCorrespondence.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate RunSpec Pool PlanKernel PlanReady.
Import ListNotations.
Open Scope Z_scope.

Section Pool.
Variables (grid T:Z).
Hypothesis grid_positive:0<grid.
Hypothesis width_positive:0<T.
Variable threads:list barrier_thread.
Hypothesis order:coalesced_pool_order (gp_launch grid T) threads.

(** Plan.pool_ranges *)
Theorem gp_kpool_ranges : forall index thread,nth_error threads index=Some thread ->
  0<=thread_block thread /\ block_of_thread thread=Z.to_N (thread_block thread).
Proof.
  intros index thread Found;destruct (gp_pool_ranges grid T grid_positive width_positive threads order index thread Found)
    as [_ [B I]];split;[lia|exact I].
Qed.

(** Plan.pool_unique *)
Theorem gp_kpool_unique : forall first second left right,nth_error threads first=Some left -> nth_error threads second=Some right ->
  thread_block left=thread_block right -> thread_lane left=thread_lane right -> first=second.
Proof. exact (gp_pool_unique grid T grid_positive width_positive threads order). Qed.
End Pool.

(** Plan.gp_start_initial *)
Theorem gp_kstart_initial : forall plan T params rows thread,
  gp_kstart plan T params rows thread 0 (thread_state (collective_thread thread)).
Proof. intros;left;split;reflexivity. Qed.

(** Plan.gp_ready_initial *)
Theorem gp_kready_initial : forall plan T rows memory galloc goff wgalloc wgoff grid zalloc zoff serial_mid serial_end block,
  gp_kready plan T rows memory galloc goff wgalloc wgoff grid zalloc zoff serial_mid serial_end block 0 memory.
Proof.
  intros;split;[intros id;reflexivity|].
  split;[intros;reflexivity|split;[intros;reflexivity|split;[intros Le;lia|split;[intros Le;lia|split;intros Le;lia]]]].
Qed.
