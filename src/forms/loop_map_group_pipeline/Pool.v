(** * The [loop.map_group_pipeline] kernel's initial launch pool (#1639 step 3b, the thread environment).
    The kernel launches [grid] workgroups of [T] lanes ([gp_launch grid T]). Thread [index] of the initial pool
    is lane [index mod T] of workgroup [index / T]; every lane of every workgroup occurs once. (The
    [row_scan_stage] StagedInitial lemmas, for any positive workgroup width.) *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Invocation
  AttributedInvocation LaunchCoverage.
From Kcert.Analyses Require Import coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization.
From Kcert.Analyses.phases Require Import PhasePlan.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Candidate.
Import ListNotations.
Open Scope Z_scope.

Section Pool.
Variables (grid T:Z).
Hypothesis grid_positive:0<grid.
Hypothesis width_positive:0<T.
Local Notation shape:=(gp_launch grid T).

Lemma gp_participant_ids : forall ordinal,0<=ordinal<T*grid ->
  gpu_identity_value (launch_participant_context shape ordinal) GpuThreadId AxisX=ordinal mod T /\
  gpu_identity_value (launch_participant_context shape ordinal) GpuBlockId AxisX=ordinal/T /\
  physical_access_context (launch_participant_context shape ordinal)=
    {|context_block:=Z.to_N (ordinal/T);context_thread:=Z.to_N (ordinal mod T)|}.
Proof.
  intros ordinal Range.
  assert (Block:0<=ordinal/T<grid) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  assert (Lane:0<=ordinal mod T<T) by (apply Z.mod_pos_bound;lia).
  unfold launch_participant_context,gpu_identity_value,physical_access_context,delinearize_coordinates,linearize_coordinates;
    cbn [launch_block launch_grid dimensions_volume dim_x dim_y dim_z axis_component context_block_coordinates
      context_thread_coordinates context_launch gp_launch gp_shape].
  change (dimensions_volume {|dim_x:=T;dim_y:=1;dim_z:=1|}) with (T*1*1);replace (T*1*1) with T by ring.
  rewrite (Z.mod_small (ordinal/T) grid) by lia.
  replace ((ordinal mod T) mod T) with (ordinal mod T) by (rewrite Z.mod_mod;lia).
  assert (Small:(ordinal/T)/grid=0) by (apply Z.div_small;lia).
  assert (Small2:(ordinal mod T)/T=0) by (apply Z.div_small;lia).
  rewrite Small,Small2;split;[reflexivity|split;[reflexivity|]].
  rewrite Zmod_0_l,Zdiv_0_l;rewrite !Z.add_0_l,!Z.mul_0_r,!Z.add_0_r;reflexivity.
Qed.

Variable threads:list barrier_thread.
Hypothesis order:coalesced_pool_order shape threads.

Lemma gp_pool_length : List.length threads=Z.to_nat (T*grid).
Proof.
  rewrite (coalesced_pool_order_length _ _ order);unfold launch_participant_count;
  change (dimensions_volume (launch_grid shape)) with (grid*1*1);
  change (dimensions_volume (launch_block shape)) with (T*1*1);f_equal;ring.
Qed.

Theorem gp_pool_index_ids : forall index thread,nth_error threads index=Some thread ->
  thread_lane thread=Z.of_nat index mod T /\ thread_block thread=Z.of_nat index/T /\
  block_of_thread thread=Z.to_N (Z.of_nat index/T) /\ (index<Z.to_nat (T*grid))%nat /\
  context_thread (physical_access_context (thread_context (collective_thread thread)))=Z.to_N (Z.of_nat index mod T).
Proof.
  intros index thread Found.
  assert (Below:(index<Z.to_nat (T*grid))%nat) by (rewrite <-gp_pool_length;apply nth_error_Some;rewrite Found;discriminate).
  pose proof (coalesced_pool_order_context _ _ _ _ order Found) as Context.
  destruct (gp_participant_ids (Z.of_nat index) ltac:(lia)) as [Lane [Block Owner]].
  unfold thread_lane,thread_block,block_of_thread;rewrite Context,Lane,Block.
  split;[reflexivity|split;[reflexivity|split;[|split;[exact Below|]]]];rewrite Owner;reflexivity.
Qed.

Theorem gp_pool_cover : forall block lane,0<=block<grid -> 0<=lane<T ->
  exists index thread,nth_error threads index=Some thread /\ thread_block thread=block /\ thread_lane thread=lane.
Proof.
  intros block lane Block Lane.
  set (index:=Z.to_nat (T*block+lane)).
  assert (Below:(index<List.length threads)%nat) by (rewrite gp_pool_length;unfold index;nia).
  destruct (nth_error threads index) as [thread|] eqn:Found;[|apply nth_error_None in Found;lia].
  exists index,thread;split;[exact Found|].
  destruct (gp_pool_index_ids index thread Found) as [L [B _]].
  unfold index in L,B;rewrite Z2Nat.id in L,B by lia.
  split;[rewrite B;replace (T*block+lane) with (lane+block*T) by ring;rewrite Z.div_add by lia;rewrite Z.div_small by lia;lia|
    rewrite L;replace (T*block+lane) with (lane+block*T) by ring;rewrite Z.mod_add by lia;apply Z.mod_small;lia].
Qed.

Theorem gp_pool_unique : forall first second left right,nth_error threads first=Some left -> nth_error threads second=Some right ->
  thread_block left=thread_block right -> thread_lane left=thread_lane right -> first=second.
Proof.
  intros first second left right Left Right Blocks Lanes.
  destruct (gp_pool_index_ids first left Left) as [L1 [B1 _]];destruct (gp_pool_index_ids second right Right) as [L2 [B2 _]].
  rewrite L1,L2 in Lanes;rewrite B1,B2 in Blocks.
  pose proof (Z.div_mod (Z.of_nat first) T ltac:(lia));pose proof (Z.div_mod (Z.of_nat second) T ltac:(lia));lia.
Qed.

Lemma gp_pool_ranges : forall index thread,nth_error threads index=Some thread ->
  0<=thread_lane thread<T /\ 0<=thread_block thread<grid /\ block_of_thread thread=Z.to_N (thread_block thread).
Proof.
  intros index thread Found;destruct (gp_pool_index_ids index thread Found) as [L [B [Id [Below _]]]].
  rewrite L,B,Id;split;[apply Z.mod_pos_bound;lia|split;[split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]|reflexivity]].
Qed.

(** Two threads of the same workgroup differ in their lanes. *)
Lemma gp_pool_lanes_differ : forall first second left right,first<>second ->
  nth_error threads first=Some left -> nth_error threads second=Some right ->
  block_of_thread left=block_of_thread right -> thread_lane left<>thread_lane right.
Proof.
  intros first second left right Diff Left Right Same Lanes.
  destruct (gp_pool_ranges first left Left) as [_ [B1 I1]];destruct (gp_pool_ranges second right Right) as [_ [B2 I2]].
  apply Diff;apply (gp_pool_unique first second left right Left Right);[|exact Lanes].
  rewrite I1,I2 in Same;apply (f_equal Z.of_N) in Same;rewrite !Z2N.id in Same by lia;exact Same.
Qed.
End Pool.
