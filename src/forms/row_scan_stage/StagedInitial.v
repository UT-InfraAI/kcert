(** * The staged candidate's initial launch pool.
    The candidate launches one 32-lane workgroup per group of rows. Thread
    [index] of the initial pool is lane [index mod 32] of workgroup [index / 32];
    every lane of every workgroup occurs once. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Invocation
  AttributedInvocation LaunchCoverage.
From Kcert.Analyses Require Import coalesce.CoalescedPoolCorrespondence coalesce.CoalescedPoolInitialization.
From Kcert.Analyses.phases Require Import PhasePlan.
Import ListNotations.
Open Scope Z_scope.

Definition staged_launch (groups:Z) : launch_shape :=
  {|launch_grid:={|dim_x:=groups;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition thread_lane (thread:barrier_thread) := gpu_identity_value (thread_context (collective_thread thread)) GpuThreadId AxisX.
Definition thread_block (thread:barrier_thread) := gpu_identity_value (thread_context (collective_thread thread)) GpuBlockId AxisX.

Section Pool.
Variable groups:Z.
Hypothesis groups_positive:0<groups.
Local Notation shape:=(staged_launch groups).

Lemma participant_ids : forall ordinal,0<=ordinal<32*groups ->
  gpu_identity_value (launch_participant_context shape ordinal) GpuThreadId AxisX=ordinal mod 32 /\
  gpu_identity_value (launch_participant_context shape ordinal) GpuBlockId AxisX=ordinal/32 /\
  physical_access_context (launch_participant_context shape ordinal)=
    {|context_block:=Z.to_N (ordinal/32);context_thread:=Z.to_N (ordinal mod 32)|}.
Proof.
  intros ordinal Range.
  assert (Block:0<=ordinal/32<groups) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  unfold launch_participant_context,gpu_identity_value,physical_access_context,delinearize_coordinates,linearize_coordinates;
    cbn [launch_block launch_grid dimensions_volume dim_x dim_y dim_z axis_component context_block_coordinates
      context_thread_coordinates context_launch staged_launch].
  change (dimensions_volume {|dim_x:=32;dim_y:=1;dim_z:=1|}) with 32.
  rewrite !Z.div_1_r,!Z.mod_1_r,(Z.mod_small (ordinal/32) groups) by lia.
  replace ((ordinal mod 32) mod 32) with (ordinal mod 32) by (rewrite Z.mod_mod;lia).
  assert (Small:(ordinal/32)/groups=0) by (apply Z.div_small;lia).
  assert (Small2:(ordinal mod 32)/32=0) by (apply Z.div_small;apply Z.mod_pos_bound;lia).
  rewrite Small,Small2;split;[reflexivity|split;[reflexivity|]].
  f_equal;f_equal;lia.
Qed.

Variable threads:list barrier_thread.
Hypothesis order:coalesced_pool_order shape threads.

Lemma pool_length : List.length threads=Z.to_nat (32*groups).
Proof.
  rewrite (coalesced_pool_order_length _ _ order);unfold launch_participant_count;change (dimensions_volume (launch_grid shape)) with (groups*1*1);
  change (dimensions_volume (launch_block shape)) with (32*1*1);f_equal;ring.
Qed.

Theorem pool_index_ids : forall index thread,nth_error threads index=Some thread ->
  thread_lane thread=Z.of_nat index mod 32 /\ thread_block thread=Z.of_nat index/32 /\
  block_of_thread thread=Z.to_N (Z.of_nat index/32) /\ (index<Z.to_nat (32*groups))%nat.
Proof.
  intros index thread Found.
  assert (Below:(index<Z.to_nat (32*groups))%nat) by (rewrite <-pool_length;apply nth_error_Some;rewrite Found;discriminate).
  pose proof (coalesced_pool_order_context _ _ _ _ order Found) as Context.
  destruct (participant_ids (Z.of_nat index) ltac:(lia)) as [Lane [Block Owner]].
  unfold thread_lane,thread_block,block_of_thread;rewrite Context,Lane,Block.
  split;[reflexivity|split;[reflexivity|split;[|exact Below]]].
  rewrite Owner;reflexivity.
Qed.

Theorem pool_cover : forall block lane,0<=block<groups -> 0<=lane<32 ->
  exists index thread,nth_error threads index=Some thread /\ thread_block thread=block /\ thread_lane thread=lane.
Proof.
  intros block lane Block Lane.
  set (index:=Z.to_nat (32*block+lane)).
  assert (Below:(index<List.length threads)%nat) by (rewrite pool_length;unfold index;lia).
  destruct (nth_error threads index) as [thread|] eqn:Found;[|apply nth_error_None in Found;lia].
  exists index,thread;split;[exact Found|].
  destruct (pool_index_ids index thread Found) as [L [B _]].
  unfold index in L,B;rewrite Z2Nat.id in L,B by lia.
  split;[rewrite B;replace (32*block+lane) with (lane+block*32) by ring;rewrite Z.div_add by lia;rewrite Z.div_small by lia;lia|
    rewrite L;replace (32*block+lane) with (lane+block*32) by ring;rewrite Z.mod_add by lia;apply Z.mod_small;lia].
Qed.

Theorem pool_unique : forall first second left right,nth_error threads first=Some left -> nth_error threads second=Some right ->
  thread_block left=thread_block right -> thread_lane left=thread_lane right -> first=second.
Proof.
  intros first second left right Left Right Blocks Lanes.
  destruct (pool_index_ids first left Left) as [L1 [B1 _]];destruct (pool_index_ids second right Right) as [L2 [B2 _]].
  rewrite L1,L2 in Lanes;rewrite B1,B2 in Blocks.
  pose proof (Z.div_mod (Z.of_nat first) 32 ltac:(lia));pose proof (Z.div_mod (Z.of_nat second) 32 ltac:(lia));lia.
Qed.

Lemma pool_ranges : forall index thread,nth_error threads index=Some thread ->
  0<=thread_lane thread<32 /\ 0<=thread_block thread<groups /\ block_of_thread thread=Z.to_N (thread_block thread).
Proof.
  intros index thread Found;destruct (pool_index_ids index thread Found) as [L [B [Id Below]]].
  rewrite L,B,Id;split;[apply Z.mod_pos_bound;lia|split;[split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]|reflexivity]].
Qed.
End Pool.
