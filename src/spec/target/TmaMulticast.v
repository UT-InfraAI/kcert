(** * The TMA multicast premise of h100@v0 (adopted 2026-11-17; Vista GH200 probe passed 2026-11-25)

    On [sm_90a] a thread block cluster of [2] CTAs shares its shared memory: a CTA may write another CTA's shared
    memory and arrive on its mbarriers. The premise is about the two cross-CTA operations the 2-CTA cluster form of
    the im2col direct TF32 [wgmma] convolution uses (analyses/wgmma/WgmmaConvPlan.v, [wc_multicast_adopted];
    analyses/numerics/WgmmaConvMulticast.v), and nothing else:

    - The multicast tiled load
      [cp.async.bulk.tensor.3d.shared::cluster.global.tile.mbarrier::complete_tx::bytes.multicast::cluster
       [dst], [map, {c, y, z}], [mbar], ctaMask]
      through a tiled map (encoded by [cuTensorMapEncodeTiled]) of a rank-3 packed FP32 tensor (extents
      [(D0, D1, D2)], innermost first; element [(i0, i1, i2)] is global word [(i2*D1 + i1)*D0 + i0]) with the box
      [(32, 1, rows)], element strides 1, no interleave, [SWIZZLE_128B]. It copies the box once from global memory
      and writes it into the shared memory of every CTA of the cluster whose bit is set in [ctaMask], each time at
      the same CTA-relative offset [dst], and signals its bytes on the mbarrier at the same CTA-relative offset
      [mbar] of each of those CTAs. Narrow class: a cluster of [2] CTAs ([ctaMask] in [1..3]); [D0] a positive
      multiple of [32], a channel start [c] that is a multiple of [32] with [c + 32 <= D0]; [0 <= y < D1]; the whole
      box inside the tensor ([0 <= z], [z + rows <= D2]: no out-of-bounds fill); [0 < rows <= 256]; a destination
      [dst] that is a 1024-byte multiple (the swizzle pattern's start; the shifted-descriptor premise of
      spec/target/WgmmaSwizzleShift.v was refuted on a device, so nothing is claimed about other starts).

      It states three things of [device m l tx x before after]: the load of map [m] issued as [l] from the global
      words [x] (by element index) signals [tx k] bytes on the mbarrier of CTA [k]; [before k] and [after k] are
      CTA [k]'s shared memory (by byte address) before the load and as a thread of CTA [k] reads it after it waited
      for that mbarrier phase:
      - completion ([mc_completes]): every CTA [k] of the mask is signalled exactly [128 * rows] bytes (the whole
        box), every other CTA none; an [expect_tx] that counts the box makes the phase of CTA [k] complete only
        after the box landed in CTA [k], also when the bytes arrive before that CTA's own [expect_tx] (the pending
        arrival of the phase keeps it open);
      - placement ([mc_places]): in every CTA [k] of the mask element [(r, c)] of the box ([r < rows], [c < 32]) is
        at [wg_xor_swizzle 3 (dst + 128 r + 4 c)] and holds the global word [((z + r)*D1 + y)*D0 + c_start + c]:
        the bytes a single-CTA load of the same box would place, with the [wgmma] model's 128-byte swizzle, the
        address map of the im2col premise ([mc_address_im2col], spec/target/TmaIm2col.v [i2_address]);
      - framing ([mc_frames]): no other word changes in any CTA: a CTA outside the mask keeps all of its shared
        memory, a CTA of the mask every word outside [[dst, dst + 128 rows)].

    - The cross-CTA release of a ring stage ([mc_reads_before_reuse]). A CTA's producer refills a stage of both CTAs
      by multicast, so it may refill only after the consumers of both CTAs have finished reading that stage. The
      ring protocol of the class [mc_ring_validb]: an empty mbarrier per stage per CTA counting [L + R] arrivals per
      use, where the [L] local arrivals are [mbarrier.arrive.shared.b64] by every consumer thread of the CTA after
      its [wgmma.wait_group] (as in the one-CTA form) and the [R] remote arrivals come from the other CTA, one per
      consumer warp, by its lane 0 after [bar.warp.sync], through [mapa.shared::cluster] to the same offset in this
      CTA and [mbarrier.arrive.shared::cluster.b64] (the default [.release] semantics at [.cta] scope, the form of
      CUTLASS's [ClusterBarrier::arrive]); the producer waits for the phase with [mbarrier.try_wait.parity.shared.b64]
      (as in the one-CTA form) before it issues the stage's next loads; the CTAs meet at [barrier.cluster.arrive] /
      [barrier.cluster.wait] after the mbarrier initialisation ([fence.mbarrier_init.release.cluster]) and before
      they exit. [device ring landed read]: in a run of such a
      protocol, [landed k] is CTA [k]'s shared memory once the loads of one use of a stage have landed (the phase
      its consumers waited for) and [read k a] the word a consumer thread of CTA [k] reads at [a] during that use
      (between its full wait and its arrivals). The premise: [read k a = landed k a], so no refill (local or
      multicast from the other CTA) overwrites a stage before every consumer of both CTAs has finished reading it.

    [device] is a parameter of the theorems that use the premise, never an axiom. The model has no notion of time:
    the premise states the result. A single-CTA tiled load (the weight box of the one-CTA forms) is outside this
    premise; it stays a printer detail of the external correspondence boundary
    (spec/machine/WgmmaConvContraction.v). *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
From Kcert.Spec.target Require Import TmaIm2col.
Open Scope Z_scope.

(** ** The tiled map and the multicast load *)
Record mc_map := {
  mc_d0:Z; mc_d1:Z; mc_d2:Z;                   (* extents (D0, D1, D2), packed *)
  mc_rows:Z                                    (* the box (32, 1, rows) *)
}.
Record mc_load := {
  mc_dst:Z;                                    (* the CTA-relative shared byte address of the box *)
  mc_c:Z; mc_y:Z; mc_z:Z;                      (* tensor coordinates of the instruction *)
  mc_mask:Z                                    (* ctaMask *)
}.
(** The cluster of the premise: [2] CTAs. *)
Definition mc_cluster : nat := 2.
Definition mc_tx_bytes m := 128*mc_rows m.
Definition mc_map_validb m :=
  (32<=?mc_d0 m) && (mc_d0 m mod 32=?0) && (0<?mc_d1 m) && (0<?mc_d2 m) && (0<?mc_rows m) && (mc_rows m<=?256).
Definition mc_load_validb m l :=
  (0<=?mc_dst l) && (mc_dst l mod 1024=?0) && (mc_dst l+mc_tx_bytes m<=?2^18) &&
  (0<=?mc_c l) && (mc_c l mod 32=?0) && (mc_c l+32<=?mc_d0 m) &&
  (0<=?mc_y l) && (mc_y l<?mc_d1 m) && (0<=?mc_z l) && (mc_z l+mc_rows m<=?mc_d2 m) &&
  (1<=?mc_mask l) && (mc_mask l<=?3).
(** CTA [k] is a destination: its bit of the mask. *)
Definition mc_inb l (k:nat) : bool := Nat.ltb k mc_cluster && Z.testbit (mc_mask l) (Z.of_nat k).
(** Element [(r, c)]: its global word and its shared byte address. *)
Definition mc_element m l r c : Z := ((mc_z l+r)*mc_d1 m+mc_y l)*mc_d0 m+mc_c l+c.
Definition mc_address l r c : Z := wg_xor_swizzle 3 (mc_dst l+128*r+4*c).
Definition mc_boxb m l (a:Z) : bool := (mc_dst l<=?a) && (a<?mc_dst l+mc_tx_bytes m).

(** ** The premise *)
Definition mc_completes (device:mc_map->mc_load->(nat->Z)->(Z->Z)->(nat->Z->Z)->(nat->Z->Z)->Prop) : Prop :=
  forall m l tx x before after,mc_map_validb m=true -> mc_load_validb m l=true -> device m l tx x before after ->
  forall k,tx k=(if mc_inb l k then mc_tx_bytes m else 0).
Definition mc_places (device:mc_map->mc_load->(nat->Z)->(Z->Z)->(nat->Z->Z)->(nat->Z->Z)->Prop) : Prop :=
  forall m l tx x before after,mc_map_validb m=true -> mc_load_validb m l=true -> device m l tx x before after ->
  forall k,mc_inb l k=true -> forall r c,0<=r<mc_rows m -> 0<=c<32 -> after k (mc_address l r c)=x (mc_element m l r c).
Definition mc_frames (device:mc_map->mc_load->(nat->Z)->(Z->Z)->(nat->Z->Z)->(nat->Z->Z)->Prop) : Prop :=
  forall m l tx x before after,mc_map_validb m=true -> mc_load_validb m l=true -> device m l tx x before after ->
  forall k a,mc_inb l k && mc_boxb m l a=false -> after k a=before k a.

(** ** The cross-CTA release of a ring stage *)
Record mc_ring := {
  mr_ctas:nat;                                 (* CTAs of the cluster *)
  mr_stages:nat;                               (* ring stages, one full and one empty mbarrier each per CTA *)
  mr_local:nat;                                (* local arrivals per use: every consumer thread *)
  mr_remote:nat;                               (* remote arrivals per use from each other CTA: one per consumer warp *)
  mr_expected:nat;                             (* the empty mbarrier's count *)
  mr_cluster_sync:bool                         (* barrier.cluster after the mbarrier initialisation and before exit *)
}.
Definition mc_ring_validb r :=
  Nat.eqb (mr_ctas r) mc_cluster && Nat.ltb 0 (mr_stages r) && Nat.ltb 0 (mr_local r) && Nat.ltb 0 (mr_remote r) &&
  Nat.eqb (mr_expected r) (mr_local r+(mr_ctas r-1)*mr_remote r) && mr_cluster_sync r.
Definition mc_reads_before_reuse (device:mc_ring->(nat->Z->Z)->(nat->Z->Z)->Prop) : Prop :=
  forall r landed read,mc_ring_validb r=true -> device r landed read ->
  forall k a,(k<mr_ctas r)%nat -> read k a=landed k a.

Definition tma_multicast_conformance device release : Prop :=
  mc_completes device /\ mc_places device /\ mc_frames device /\ mc_reads_before_reuse release.
(** The h100@v0 instance: adopted 2026-11-17; Vista GH200 probe passed 2026-11-25 (10 records, 0 failures; docs/TARGET_PROFILES.md). *)
Definition h100_tma_multicast_conformance device release : Prop := tma_multicast_conformance device release.

(** ** Facts of the model (no premise) *)
Lemma mc_load_valid_facts : forall m l,mc_load_validb m l=true ->
  0<=mc_dst l /\ mc_dst l mod 1024=0 /\ mc_dst l+mc_tx_bytes m<=2^18 /\ 0<=mc_c l /\ mc_c l mod 32=0 /\
  mc_c l+32<=mc_d0 m /\ 0<=mc_y l<mc_d1 m /\ 0<=mc_z l /\ mc_z l+mc_rows m<=mc_d2 m /\ 1<=mc_mask l<=3.
Proof.
  intros m l V;unfold mc_load_validb in V;repeat rewrite andb_true_iff in V.
  repeat match goal with H:_/\_ |- _=>destruct H end.
  repeat match goal with H:(_<=?_)=true |- _=>apply Z.leb_le in H | H:(_<?_)=true |- _=>apply Z.ltb_lt in H
    | H:(_=?_)=true |- _=>apply Z.eqb_eq in H end.
  repeat split;lia.
Qed.
(** The placement address map is the im2col premise's ([i2_address]) at the same destination. *)
Lemma mc_address_im2col : forall l r c (l2:im2col_load),i2_dst l2=mc_dst l -> mc_address l r c=i2_address l2 r c.
Proof. intros l r c l2 E;unfold mc_address,i2_address;rewrite E;reflexivity. Qed.
(** The mask [3] reaches both CTAs of the cluster. *)
Lemma mc_inb_both : forall l k,mc_mask l=3 -> (k<mc_cluster)%nat -> mc_inb l k=true.
Proof.
  intros l k M K;unfold mc_inb;rewrite M,(proj2 (Nat.ltb_lt k mc_cluster) K).
  unfold mc_cluster in K;destruct k as [|[|k]];[reflexivity|reflexivity|lia].
Qed.
