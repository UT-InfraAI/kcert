(** * Multi-CTA 2D/3D Hopper Cluster TMA Multicast Specification (sm_90a)
    Minimal target-level ISA specification and conditional device premise for
    general Hopper ([sm_90a]) cluster TMA multicast
    ([cp.async.bulk.tensor.*.shared::cluster.global.*.mbarrier::complete_tx::bytes.multicast::cluster])
    across 2D/3D cluster geometries up to 16 CTAs (including [2x2], [4x2], [4x4]),
    building on [Kcert.Spec.target.PtxClusterDsmem]. Derived coverage, disjointness,
    bandwidth-amplification, and 2-CTA compatibility proofs live in
    [Kcert.Analyses.staged.TmaClusterMulticastTheory]. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import PtxClusterDsmem.

(** ** 1. Strided 16-Bit Multicast Masks Over 2D/3D Cluster Coordinates *)

Fixpoint tma_mask_stride (step count base : nat) : Z :=
  match count with
  | O => 0%Z
  | S n => Z.lor (Z.shiftl 1%Z (Z.of_nat base)) (tma_mask_stride step n (base + step))
  end.

Definition tma_row_multicast_mask (cx cy y : nat) : Z :=
  if Nat.ltb y cy then tma_mask_stride 1 cx (cx * y) else 0%Z.

Definition tma_col_multicast_mask (cx cy x : nat) : Z :=
  if Nat.ltb x cx then tma_mask_stride cx cy x else 0%Z.

Definition tma_row_multicast_mask_3d (d : cluster_dims) (y z : nat) : Z :=
  if Nat.ltb y (cd_y d) && Nat.ltb z (cd_z d)
  then tma_mask_stride 1 (cd_x d) (linear_cta_rank d 0 y z)
  else 0%Z.

Definition tma_col_multicast_mask_3d (d : cluster_dims) (x z : nat) : Z :=
  if Nat.ltb x (cd_x d) && Nat.ltb z (cd_z d)
  then tma_mask_stride (cd_x d) (cd_y d) (linear_cta_rank d x 0 z)
  else 0%Z.

(** ** 2. Mask Membership and Validity *)

Definition tma_rank_in_maskb (d : cluster_dims) (mask : Z) (k : nat) : bool :=
  Nat.ltb k (cluster_size d) && Z.testbit mask (Z.of_nat k).

Definition tma_multicast_mask_validb (d : cluster_dims) (sender_rank : nat) (mask : Z) : bool :=
  valid_hopper_cluster_dimsb d &&
  Nat.ltb sender_rank (cluster_size d) &&
  (0 <? mask)%Z &&
  (mask <? Z.shiftl 1%Z (Z.of_nat (cluster_size d)))%Z &&
  Z.testbit mask (Z.of_nat sender_rank).

(** ** 3. Conditional Hopper Multi-CTA TMA Multicast Premise (zero axioms) *)

Record tma_cluster_multicast_call : Type := mk_tma_cluster_multicast_call {
  tcm_dims : cluster_dims;
  tcm_sender : nat;
  tcm_mask : Z;
  tcm_dst : Z;
  tcm_tx_bytes : Z;
  tcm_payload : Z -> Z;
  tcm_before : nat -> Z -> Z
}.

Definition tma_cluster_multicast_call_validb (c : tma_cluster_multicast_call) : bool :=
  tma_multicast_mask_validb (tcm_dims c) (tcm_sender c) (tcm_mask c) &&
  (0 <=? tcm_dst c)%Z &&
  (tcm_dst c mod 128 =? 0)%Z &&
  (0 <? tcm_tx_bytes c)%Z &&
  (tcm_tx_bytes c mod 16 =? 0)%Z &&
  (tcm_dst c + tcm_tx_bytes c <=? 2 ^ 18)%Z.

Definition tma_cluster_box_containsb (c : tma_cluster_multicast_call) (a : Z) : bool :=
  ((tcm_dst c <=? a) && (a <? tcm_dst c + tcm_tx_bytes c))%Z.

Definition tma_cluster_multicast_device : Type :=
  tma_cluster_multicast_call -> (nat -> Z) -> (nat -> Z -> Z) -> Prop.

Definition tma_cluster_multicast_completes (device : tma_cluster_multicast_device) : Prop :=
  forall c tx after,
    tma_cluster_multicast_call_validb c = true ->
    device c tx after ->
    forall k,
      tx k = if tma_rank_in_maskb (tcm_dims c) (tcm_mask c) k then tcm_tx_bytes c else 0%Z.

Definition tma_cluster_multicast_places (device : tma_cluster_multicast_device) : Prop :=
  forall c tx after,
    tma_cluster_multicast_call_validb c = true ->
    device c tx after ->
    forall k,
      tma_rank_in_maskb (tcm_dims c) (tcm_mask c) k = true ->
      forall off, (0 <= off < tcm_tx_bytes c)%Z ->
        after k (tcm_dst c + off)%Z = tcm_payload c off.

Definition tma_cluster_multicast_frames (device : tma_cluster_multicast_device) : Prop :=
  forall c tx after,
    tma_cluster_multicast_call_validb c = true ->
    device c tx after ->
    forall k a,
      (tma_rank_in_maskb (tcm_dims c) (tcm_mask c) k && tma_cluster_box_containsb c a) = false ->
      after k a = tcm_before c k a.

Definition h100_tma_cluster_multicast_conformance (device : tma_cluster_multicast_device) : Prop :=
  tma_cluster_multicast_completes device /\
  tma_cluster_multicast_places device /\
  tma_cluster_multicast_frames device.
