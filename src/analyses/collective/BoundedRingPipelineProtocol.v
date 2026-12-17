(** * Bounded [S]-Slot Ring-Buffered Tile-Pipelined GEMM + ReduceScatter & Tier-2/Tier-3 ByteMemory Bridge

    Standalone Layer 1 module providing two core results:

    1. **Bounded [S]-Slot Ring-Buffered Tile-Pipelined [GEMM + ReduceScatter]**
       ([bounded_ring_rs_protocol W T S compute_tile]):
       - Reduces per-peer staging memory from [O(T)] to [O(S)] by reusing ring slot
         [t mod S < S] across all [T] tiles (even when [T >> S] wraps around!).
       - Explicit 2-channel [.sys] release/acquire backpressure:
         - Channel 0 (producer -> consumer): after computing tile [t] into local scratch
           and pushing via [CRemoteWrite (t mod W) (W * S) (g * S + t mod S)], producer [g]
           settles and releases [(ch=0, ep=t+1)].
         - Channel 1 (consumer -> producer backpressure): after owner [t mod W] acquires
           [(p, ch=0, ep=t+1)] for all [p < W], reduces all [W] ring slots into output slot
           [W * S + 1 + t], it settles and releases [(ch=1, ep=t+1)].
         - Before producing tile [t >= S], every producer [g] acquires
           [((t - S) mod W, ch=1, ep=t - S + 1)] on channel 1, guaranteeing that every
           earlier tile [t' < t] sharing slot [t mod S] on [owner(t)] has been consumed
           before overwrite!
       - Proves for ALL [W >= 2, S >= 1, T >= 1]:
         - [bounded_ring_rs_protocol_ok] & [bounded_ring_rs_protocol_no_async]
         - [bounded_ring_rs_deadlock_free] & [bounded_ring_rs_terminates]
         - [bounded_ring_rs_correct_all_WTS]
         - [bounded_ring_rs_staging_bound]
         - [bounded_ring_rs_a100_device_refines_spec]

    2. **Tier-2 <-> Tier-3 [ByteMemory] Refinement Bridge**:
       - Bridges [Z]-indexed [ByteMemory] local phase updates over pairwise-disjoint
         per-GPU owned byte intervals [[base_g, base_g + len_g)) to [CollectiveSyncModel]'s
         framed [CLocalPhase] slot semantics:
         - [local_phase_byte_framing]
         - [local_phase_byte_slice_refines]
         - [tier2_local_stage_composes_with_tier3_collective]

    Zero custom axioms. Zero Admitted. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Analyses.collective Require Import MultiGpuProtocolChecker.
Import ListNotations.
Open Scope nat_scope.

(** ** Part 1: Bounded [S]-Slot Ring-Buffered Tile-Pipelined GEMM + ReduceScatter *)

(** *** 1.1 Modular Ring Indexing Helpers *)

Lemma lt_same_mod_add_le : forall S a b,
  1 <= S -> a < b -> a mod S = b mod S -> a + S <= b.
Proof.
  intros S a b HS Hlt Hmod.
  pose proof (Nat.div_mod a S ltac:(lia)) as Ha.
  pose proof (Nat.div_mod b S ltac:(lia)) as Hb.
  assert (Hq : a / S < b / S) by nia.
  nia.
Qed.

Lemma ring_slot_lt_WS : forall W S p t,
  1 <= S -> p < W -> p * S + (t mod S) < W * S.
Proof.
  intros W S p t HS Hp.
  pose proof (Nat.mod_upper_bound t S ltac:(lia)).
  nia.
Qed.

Lemma ring_slot_inj : forall S g1 s1 g2 s2,
  s1 < S -> s2 < S ->
  g1 * S + s1 = g2 * S + s2 ->
  g1 = g2 /\ s1 = s2.
Proof.
  intros S g1 s1 g2 s2 Hs1 Hs2 Heq.
  apply (sym_addr_injective S g1 s1 g2 s2 Hs1 Hs2 Heq).
Qed.

(** *** 1.2 Protocol Definition *)

Definition brrs_buf_slots (W T S : nat) : nat := W * S + 1 + T.
Definition brrs_ring_slot (S p t : nat) : nat := p * S + (t mod S).
Definition brrs_scratch (W S : nat) : nat := W * S.
Definition brrs_out_slot (W S t : nat) : nat := W * S + 1 + t.

Definition brrs_tile_ops (W T S : nat) (compute_tile : nat -> nat -> nat) (g t : nat)
    : list coarse_op :=
  (if S <=? t then [CSysAcquire ScopeSys ((t - S) mod W) 1 (t - S + 1)] else [])
  ++ [CWriteLocal (brrs_scratch W S) (compute_tile g t) false;
      CRemoteWrite (t mod W) (brrs_scratch W S) (brrs_ring_slot S g t);
      CGpuSettle SettleGrid 0 (t + 1);
      CSysRelease ScopeSys 0 (t + 1)]
  ++ (if t mod W =? g then
        map (fun p => CSysAcquire ScopeSys p 0 (t + 1)) (seq 0 W)
        ++ [CLocalPhase (map (fun p => brrs_ring_slot S p t) (seq 0 W))
                        [brrs_out_slot W S t]
                        (fun lm _ => list_sum (map (fun p => lm (brrs_ring_slot S p t)) (seq 0 W)))
                        false;
            CGpuSettle SettleGrid 1 (t + 1);
            CSysRelease ScopeSys 1 (t + 1)]
      else []).

Definition brrs_exit_tail (W T : nat) : list coarse_op :=
  [CGpuSettle SettleGrid 0 (T + 1); CSysRelease ScopeSys 0 (T + 1)]
  ++ map (fun p => CSysAcquire ScopeSys p 0 (T + 1)) (seq 0 W)
  ++ [CExit].

Definition brrs_prog (W T S : nat) (compute_tile : nat -> nat -> nat) (g : nat)
    : list coarse_op :=
  concat (map (brrs_tile_ops W T S compute_tile g) (seq 0 T)) ++ brrs_exit_tail W T.

Definition bounded_ring_rs_protocol (W T S : nat) (compute_tile : nat -> nat -> nat)
    : mgpu_protocol :=
  mk_mgpu_protocol W (brrs_buf_slots W T S) 2
    (map (brrs_prog W T S compute_tile) (seq 0 W)).

Definition brrs_rank (_ ch ep : nat) : nat :=
  if ch =? 0 then 2 * ep else 2 * ep + 1.

Lemma brrs_mp_prog : forall W T S compute_tile g,
  g < W ->
  mp_prog (bounded_ring_rs_protocol W T S compute_tile) g =
  brrs_prog W T S compute_tile g.
Proof.
  intros W T S compute_tile g Hg. unfold mp_prog, bounded_ring_rs_protocol; cbn.
  rewrite nth_indep with (d' := brrs_prog W T S compute_tile 0)
    by (rewrite length_map, length_seq; exact Hg).
  rewrite map_nth, seq_nth by exact Hg. reflexivity.
Qed.

(** *** 1.3 Staging Bound Theorem (Independent of [T]) *)

Definition brrs_op_staging_idx_bounded (S : nat) (op : coarse_op) : Prop :=
  match op with
  | CRemoteWrite _ _ dst_off => dst_off mod S < S
  | _ => True
  end.

Theorem bounded_ring_rs_staging_bound : forall W T S compute_tile,
  1 <= S ->
  (forall t, t mod S < S) /\
  (forall g p t, g < W -> p < W -> t < T ->
     brrs_ring_slot S p t < W * S /\ brrs_ring_slot S p t mod S < S) /\
  (forall g op, g < W -> In op (mp_prog (bounded_ring_rs_protocol W T S compute_tile) g) ->
     brrs_op_staging_idx_bounded S op /\
     (forall peer lo dst, op = CRemoteWrite peer lo dst -> dst < W * S)).
Proof.
  intros W T S compute_tile HS. split_and.
  - intros t. apply Nat.mod_upper_bound; lia.
  - intros g p t Hg Hp Ht. split; [apply ring_slot_lt_WS; assumption | apply Nat.mod_upper_bound; lia].
  - intros g op Hg Hin. split.
    + rewrite brrs_mp_prog in Hin by exact Hg.
      unfold brrs_prog in Hin. apply in_app_or in Hin as [Htiles | Hexit].
      * apply in_concat in Htiles as [blk [Hblk Hop]].
        apply in_map_iff in Hblk as [t [<- Ht]].
        unfold brrs_tile_ops in Hop.
        apply in_app_or in Hop as [Hbp | Hrest].
        -- destruct (S <=? t); cbn [In] in Hbp; intuition (subst; exact I).
        -- apply in_app_or in Hrest as [Hprod | Hcons].
           ++ cbn [In] in Hprod.
              destruct Hprod as [<- | [<- | [<- | [<- | []]]]]; cbn; try exact I.
              apply Nat.mod_upper_bound; lia.
           ++ destruct (t mod W =? g); [| contradiction].
              apply in_app_or in Hcons as [Hacq | Hc2].
              ** apply in_map_iff in Hacq as [p [<- _]]. exact I.
              ** cbn [In] in Hc2. intuition (subst; exact I).
      * unfold brrs_exit_tail in Hexit.
        apply in_app_or in Hexit as [H1 | H2]; [cbn [In] in H1; intuition (subst; exact I) |].
        apply in_app_or in H2 as [H2a | H2b];
          [apply in_map_iff in H2a as [p [<- _]]; exact I | cbn [In] in H2b; intuition (subst; exact I)].
    + intros peer lo dst Heq. subst op.
      rewrite brrs_mp_prog in Hin by exact Hg.
      unfold brrs_prog in Hin. apply in_app_or in Hin as [Htiles | Hexit].
      * apply in_concat in Htiles as [blk [Hblk Hop]].
        apply in_map_iff in Hblk as [t [<- Ht]].
        unfold brrs_tile_ops in Hop.
        apply in_app_or in Hop as [Hbp | Hrest].
        -- destruct (S <=? t); cbn [In] in Hbp; intuition discriminate.
        -- apply in_app_or in Hrest as [Hprod | Hcons].
           ++ cbn [In] in Hprod.
              destruct Hprod as [H | [H | [H | [H | []]]]]; try discriminate.
              inversion H; subst. apply ring_slot_lt_WS; assumption.
           ++ destruct (t mod W =? g); [| contradiction].
              apply in_app_or in Hcons as [Hacq | Hc2].
              ** apply in_map_iff in Hacq as [p [H _]]; discriminate.
              ** cbn [In] in Hc2; intuition discriminate.
      * unfold brrs_exit_tail in Hexit.
        apply in_app_or in Hexit as [H1 | H2]; [cbn [In] in H1; intuition discriminate |].
        apply in_app_or in H2 as [H2a | H2b];
          [apply in_map_iff in H2a as [p [H _]]; discriminate | cbn [In] in H2b; intuition discriminate].
Qed.

(** *** 1.4 Static Protocol Checker Verification, No-Async, Deadlock-Freedom & Termination *)

Lemma brrs_has_release_ch0 : forall W T S compute_tile p t,
  t < T ->
  has_release_ge_le_rank brrs_rank p 0 (t + 1) (2 * (t + 1))
    (brrs_prog W T S compute_tile p) = true.
Proof.
  intros W T S compute_tile p t Ht. unfold brrs_prog.
  rewrite has_release_ge_le_rank_app.
  assert (Hgen : forall start len, start <= t < start + len ->
    has_release_ge_le_rank brrs_rank p 0 (t + 1) (2 * (t + 1))
      (concat (map (brrs_tile_ops W T S compute_tile p) (seq start len))) = true).
  { intros start len. revert start. induction len as [|len IH]; intros start Hrng; [lia |].
    cbn [seq map concat]. rewrite has_release_ge_le_rank_app.
    destruct (Nat.eqb_spec start t) as [-> | Hne].
    - unfold brrs_tile_ops. rewrite !has_release_ge_le_rank_app.
      cbn [has_release_ge_le_rank brrs_rank scope_cross_gpu_validb Nat.eqb andb].
      rewrite Nat.leb_refl, Nat.leb_refl.
      rewrite !Bool.orb_true_l, !Bool.orb_true_r. reflexivity.
    - rewrite IH by lia. apply Bool.orb_true_r. }
  rewrite (Hgen 0 T ltac:(lia)). reflexivity.
Qed.

Lemma brrs_has_release_exit : forall W T S compute_tile p,
  has_release_ge_le_rank brrs_rank p 0 (T + 1) (2 * (T + 1))
    (brrs_prog W T S compute_tile p) = true.
Proof.
  intros W T S compute_tile p. unfold brrs_prog, brrs_exit_tail.
  rewrite !has_release_ge_le_rank_app.
  cbn [has_release_ge_le_rank brrs_rank scope_cross_gpu_validb Nat.eqb andb].
  rewrite !Nat.leb_refl, !Bool.orb_true_l, !Bool.orb_true_r. reflexivity.
Qed.

Lemma brrs_has_release_ch1 : forall W T S compute_tile t,
  1 <= W -> t < T ->
  has_release_ge_le_rank brrs_rank (t mod W) 1 (t + 1) (2 * (t + 1) + 1)
    (brrs_prog W T S compute_tile (t mod W)) = true.
Proof.
  intros W T S compute_tile t HW Ht. unfold brrs_prog.
  rewrite has_release_ge_le_rank_app.
  assert (Hgen : forall start len, start <= t < start + len ->
    has_release_ge_le_rank brrs_rank (t mod W) 1 (t + 1) (2 * (t + 1) + 1)
      (concat (map (brrs_tile_ops W T S compute_tile (t mod W)) (seq start len))) = true).
  { intros start len. revert start. induction len as [|len IH]; intros start Hrng; [lia |].
    cbn [seq map concat]. rewrite has_release_ge_le_rank_app.
    destruct (Nat.eqb_spec start t) as [-> | Hne].
    - unfold brrs_tile_ops. rewrite !has_release_ge_le_rank_app.
      rewrite Nat.eqb_refl. rewrite has_release_ge_le_rank_app.
      cbn [has_release_ge_le_rank brrs_rank scope_cross_gpu_validb Nat.eqb andb].
      rewrite Nat.leb_refl, Nat.leb_refl.
      rewrite !Bool.orb_true_r. reflexivity.
    - rewrite IH by lia. apply Bool.orb_true_r. }
  rewrite (Hgen 0 T ltac:(lia)). reflexivity.
Qed.

Lemma brrs_has_acquire_exit : forall W T S compute_tile g p,
  g < W ->
  has_acquire_before_exit g 0 (T + 1) (brrs_prog W T S compute_tile p) = true.
Proof.
  intros W T S compute_tile g p Hg. unfold brrs_prog, brrs_exit_tail.
  rewrite has_acquire_before_exit_app.
  - cbn [app has_acquire_before_exit]. rewrite has_acquire_before_exit_app;
      [| apply Forall_map, Forall_forall; intros; discriminate].
    rewrite has_acquire_in_seq by lia. rewrite !Bool.orb_true_l, !Bool.orb_true_r. reflexivity.
  - apply Forall_forall. intros op Hin.
    apply in_concat in Hin as [blk [Hblk Hop]].
    apply in_map_iff in Hblk as [t [<- _]].
    unfold brrs_tile_ops in Hop.
    apply in_app_or in Hop as [Hbp | Hrest].
    + destruct (S <=? t); cbn [In] in Hbp; intuition (subst; discriminate).
    + apply in_app_or in Hrest as [Hprod | Hcons].
      * cbn [In] in Hprod; intuition (subst; discriminate).
      * destruct (t mod W =? p); [| contradiction].
        apply in_app_or in Hcons as [Hacq | Hc2].
        -- apply in_map_iff in Hacq as [q [<- _]]; discriminate.
        -- cbn [In] in Hc2; intuition (subst; discriminate).
Qed.

Lemma brrs_other_gpu_no_remote_write : forall W T S compute_tile g q peer t,
  1 <= S -> g < W -> q < W -> q <> g ->
  forallb (fun op => negb (op_remote_writes_target peer (brrs_ring_slot S g t) op))
          (brrs_prog W T S compute_tile q) = true.
Proof.
  intros W T S compute_tile g q peer t HS Hg Hq Hneq.
  apply forallb_forall. intros op Hin.
  unfold brrs_prog in Hin. apply in_app_or in Hin as [Htiles | Hexit].
  - apply in_concat in Htiles as [blk [Hblk Hop]].
    apply in_map_iff in Hblk as [t0 [<- _]].
    unfold brrs_tile_ops in Hop.
    apply in_app_or in Hop as [Hbp | Hrest].
    + destruct (S <=? t0); cbn [In] in Hbp; intuition (subst; reflexivity).
    + apply in_app_or in Hrest as [Hprod | Hcons].
      * cbn [In] in Hprod.
        destruct Hprod as [<- | [<- | [<- | [<- | []]]]]; try reflexivity.
        cbn [op_remote_writes_target].
        destruct (t0 mod W =? peer); [| reflexivity].
        cbn [andb].
        destruct (Nat.eqb_spec (brrs_ring_slot S q t0) (brrs_ring_slot S g t)) as [Heq | _]; [| reflexivity].
        exfalso. unfold brrs_ring_slot in Heq.
        apply ring_slot_inj in Heq; [destruct Heq; lia | apply Nat.mod_upper_bound; lia | apply Nat.mod_upper_bound; lia].
      * destruct (t0 mod W =? q); [| contradiction].
        apply in_app_or in Hcons as [Hacq | Hc2].
        -- apply in_map_iff in Hacq as [p [<- _]]; reflexivity.
        -- cbn [In] in Hc2; intuition (subst; reflexivity).
  - unfold brrs_exit_tail in Hexit.
    apply in_app_or in Hexit as [H1 | H2]; [cbn [In] in H1; intuition (subst; reflexivity) |].
    apply in_app_or in H2 as [H2a | H2b];
      [apply in_map_iff in H2a as [p [<- _]]; reflexivity | cbn [In] in H2b; intuition (subst; reflexivity)].
Qed.

Lemma brrs_peer_no_touch_slot : forall W T S compute_tile g r acq_p sig_g,
  1 <= W -> 1 <= S -> g < W -> r < T ->
  sig_g 0 = r ->
  (forall t0, t0 < r -> t0 + S <= r -> t0 mod W = r mod W -> t0 + 1 <= acq_p 1) ->
  peer_no_touch_before_g_rel g (brrs_ring_slot S g r) acq_p sig_g
    (brrs_prog W T S compute_tile (r mod W)) = true.
Proof.
  intros W T S compute_tile g r acq_p sig_g HW HS Hg Hr Hsig0 Hacq1.
  set (peer := r mod W).
  set (off := brrs_ring_slot S g r).
  assert (Hoff_lt : off < W * S) by (unfold off; apply ring_slot_lt_WS; assumption).
  unfold brrs_prog.
  assert (Hsplit : seq 0 T = seq 0 r ++ r :: seq (Datatypes.S r) (T - Datatypes.S r)).
  { transitivity (seq 0 (r + (T - r))); [f_equal; lia |].
    rewrite seq_app, seq_split_head by lia. reflexivity. }
  rewrite Hsplit, map_app, concat_app. cbn [map concat].
  rewrite <- !app_assoc.
  (* Prove: prefix [0..r-1] preserves peer_no_touch_before_g_rel, and tile r triggers early stop! *)
  assert (Hstop_r : forall tail,
    peer_no_touch_before_g_rel g off acq_p sig_g
      (brrs_tile_ops W T S compute_tile peer r ++ tail) = true).
  { intro tail. unfold brrs_tile_ops. rewrite <- !app_assoc.
    apply peer_no_touch_before_g_rel_app_no_touch.
    - destruct (S <=? r); [repeat constructor | constructor].
    - apply peer_no_touch_before_g_rel_app_no_touch.
      + constructor; [cbn [op_touches_local_off CWriteLocal existsb]; unfold brrs_scratch;
          destruct (Nat.eqb_spec off (W * S)); [lia | reflexivity] |].
        constructor; [cbn [op_touches_local_off]; unfold brrs_scratch;
          destruct (Nat.eqb_spec (W * S) off); [lia | reflexivity] |].
        repeat constructor.
      + fold peer. rewrite Nat.eqb_refl. rewrite <- app_assoc.
        assert (Hstop_seq : forall start len rest0,
          start <= g < start + len ->
          peer_no_touch_before_g_rel g off acq_p sig_g
            (map (fun p => CSysAcquire ScopeSys p 0 (r + 1)) (seq start len) ++ rest0) = true).
        { intros start len. revert start. induction len as [|len IH]; intros start rest0 Hrng; [lia |].
          cbn [seq map app peer_no_touch_before_g_rel scope_cross_gpu_validb andb].
          destruct (Nat.eqb_spec start g) as [-> | Hne].
          - rewrite Hsig0. destruct (Nat.ltb_spec r (r + 1)); [reflexivity | lia].
          - apply IH; lia. }
        apply Hstop_seq. lia. }
  assert (Hprefix : forall start len tail,
    start + len <= r ->
    peer_no_touch_before_g_rel g off acq_p sig_g tail = true ->
    peer_no_touch_before_g_rel g off acq_p sig_g
      (concat (map (brrs_tile_ops W T S compute_tile peer) (seq start len)) ++ tail) = true).
  { intros start len. revert start. induction len as [|len IH]; intros start tail Hle Htail; [exact Htail |].
    cbn [seq map concat]. rewrite <- app_assoc.
    assert (Hrest_ok : peer_no_touch_before_g_rel g off acq_p sig_g
      (concat (map (brrs_tile_ops W T S compute_tile peer) (seq (Datatypes.S start) len)) ++ tail) = true)
      by (apply IH; [lia | exact Htail]).
    unfold brrs_tile_ops at 1. rewrite <- !app_assoc.
    apply peer_no_touch_before_g_rel_app_no_touch.
    - destruct (S <=? start); [repeat constructor | constructor].
    - apply peer_no_touch_before_g_rel_app_no_touch.
      + constructor; [cbn [op_touches_local_off CWriteLocal existsb]; unfold brrs_scratch;
          destruct (Nat.eqb_spec off (W * S)); [lia | reflexivity] |].
        constructor; [cbn [op_touches_local_off]; unfold brrs_scratch;
          destruct (Nat.eqb_spec (W * S) off); [lia | reflexivity] |].
        repeat constructor.
      + destruct (Nat.eqb_spec (start mod W) peer) as [Hown | Hnwn]; [| exact Hrest_ok].
        rewrite <- app_assoc.
        apply peer_no_touch_before_g_rel_app_no_touch;
          [apply Forall_map, Forall_forall; intros; reflexivity |].
        cbn [app peer_no_touch_before_g_rel].
        apply Bool.andb_true_iff; split.
        * destruct (op_touches_local_off off
            (CLocalPhase (map (fun p => brrs_ring_slot S p start) (seq 0 W))
                         [brrs_out_slot W S start]
                         (fun lm _ => list_sum (map (fun p => lm (brrs_ring_slot S p start)) (seq 0 W)))
                         false)) eqn:Htouch; [| reflexivity].
          cbn [op_touches_local_off existsb] in Htouch.
          apply Bool.orb_true_iff in Htouch as [Hrd | Hwr].
          -- apply existsb_exists in Hrd as [x [Hin Hx]].
             apply Nat.eqb_eq in Hx.
             apply in_map_iff in Hin as [p [Hx_eq Hp]]. apply in_seq in Hp.
             unfold off, brrs_ring_slot in Hx, Hx_eq. rewrite <- Hx_eq in Hx.
             apply ring_slot_inj in Hx;
               [| apply Nat.mod_upper_bound; lia | apply Nat.mod_upper_bound; lia].
             destruct Hx as [_ Hmod_eq].
             assert (Hle_S : start + S <= r) by (apply lt_same_mod_add_le; lia).
             assert (Hacq_le : start + 1 <= acq_p 1) by (apply Hacq1; [lia | exact Hle_S | exact Hown]).
             cbn [suffix_releases scope_cross_gpu_validb existsb].
             destruct (Nat.leb_spec (start + 1) (acq_p 1)); [reflexivity | lia].
          -- unfold brrs_out_slot in Hwr. rewrite Bool.orb_false_r in Hwr.
             apply Nat.eqb_eq in Hwr. lia.
        * cbn [peer_no_touch_before_g_rel op_touches_local_off]. exact Hrest_ok. }
  apply Hprefix; [lia | apply Hstop_r].
Qed.

Lemma check_brrs_tiles : forall W T S compute_tile g start len set0 ep0 rk acq,
  1 <= W -> 1 <= S -> g < W -> start + len = T ->
  ep0 0 = start ->
  ep0 1 <= start ->
  rk <= 2 * start + 1 ->
  (forall t0, t0 + S < start -> t0 + 1 <= acq (t0 mod W) 1) ->
  check_gpu_ops (bounded_ring_rs_protocol W T S compute_tile) brrs_rank g
    (mk_gpu_check_state false set0 ep0 rk acq false)
    (concat (map (brrs_tile_ops W T S compute_tile g) (seq start len)) ++ brrs_exit_tail W T) <> None.
Proof.
  intros W T S compute_tile g start len. revert start.
  induction len as [|len IH]; intros start set0 ep0 rk acq HW HS Hg Hsum Hep0 Hep1 Hrk Hacq_bp.
  - (* Exit tail *)
    cbn [seq map concat app]. unfold brrs_exit_tail.
    cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
         scope_cross_gpu_validb andb negb mp_world_size mp_buf_slots mp_num_channels
         bounded_ring_rs_protocol].
    destruct (Nat.ltb_spec 0 2); [| lia].
    destruct (Nat.ltb_spec 0 (T + 1)); [| lia].
    unfold bool_upd1. rewrite Nat.eqb_refl, Hep0.
    destruct (Nat.ltb_spec start (T + 1)); [| lia].
    change (brrs_rank g 0 (T + 1)) with (2 * (T + 1)).
    destruct (Nat.leb_spec rk (2 * (T + 1))); [| lia].
    cbn [andb].
    destruct (check_ts_acquires (bounded_ring_rs_protocol W T S compute_tile) brrs_rank g
                0 (T + 1) (2 * (T + 1)) 0 W
                (fun x => if x =? 0 then true else set0 x)
                (nat_upd1 ep0 0 (T + 1)) (2 * (T + 1)) acq [CExit])
      as [rk' [acq' [_ [_ Hacq]]]].
    + cbn. lia.
    + cbn. lia.
    + lia.
    + intros p Hp. split; [reflexivity |].
      rewrite brrs_mp_prog by lia. apply brrs_has_release_exit.
    + rewrite Hacq. cbn. discriminate.
  - (* Tile start *)
    cbn [seq map concat]. rewrite <- app_assoc.
    unfold brrs_tile_ops at 1. rewrite <- !app_assoc. cbn [app].
    (* Step A: optional backpressure acquire if S <= start *)
    assert (HstepA : exists rk1 acq1,
      rk1 <= 2 * start + 2 /\
      (forall t0, t0 + S <= start -> t0 + 1 <= acq1 (t0 mod W) 1) /\
      check_gpu_ops (bounded_ring_rs_protocol W T S compute_tile) brrs_rank g
        (mk_gpu_check_state false set0 ep0 rk acq false)
        ((if S <=? start then [CSysAcquire ScopeSys ((start - S) mod W) 1 (start - S + 1)] else [])
         ++ CWriteLocal (brrs_scratch W S) (compute_tile g start) false
         :: CRemoteWrite (start mod W) (brrs_scratch W S) (brrs_ring_slot S g start)
         :: CGpuSettle SettleGrid 0 (start + 1)
         :: CSysRelease ScopeSys 0 (start + 1)
         :: (if start mod W =? g
             then map (fun p => CSysAcquire ScopeSys p 0 (start + 1)) (seq 0 W)
                  ++ [CLocalPhase (map (fun p => brrs_ring_slot S p start) (seq 0 W))
                                  [brrs_out_slot W S start]
                                  (fun lm _ => list_sum (map (fun p => lm (brrs_ring_slot S p start)) (seq 0 W)))
                                  false;
                      CGpuSettle SettleGrid 1 (start + 1);
                      CSysRelease ScopeSys 1 (start + 1)]
             else [])
         ++ concat (map (brrs_tile_ops W T S compute_tile g) (seq (Datatypes.S start) len))
         ++ brrs_exit_tail W T) =
      check_gpu_ops (bounded_ring_rs_protocol W T S compute_tile) brrs_rank g
        (mk_gpu_check_state false set0 ep0 rk1 acq1 false)
        (CWriteLocal (brrs_scratch W S) (compute_tile g start) false
         :: CRemoteWrite (start mod W) (brrs_scratch W S) (brrs_ring_slot S g start)
         :: CGpuSettle SettleGrid 0 (start + 1)
         :: CSysRelease ScopeSys 0 (start + 1)
         :: (if start mod W =? g
             then map (fun p => CSysAcquire ScopeSys p 0 (start + 1)) (seq 0 W)
                  ++ [CLocalPhase (map (fun p => brrs_ring_slot S p start) (seq 0 W))
                                  [brrs_out_slot W S start]
                                  (fun lm _ => list_sum (map (fun p => lm (brrs_ring_slot S p start)) (seq 0 W)))
                                  false;
                      CGpuSettle SettleGrid 1 (start + 1);
                      CSysRelease ScopeSys 1 (start + 1)]
             else [])
         ++ concat (map (brrs_tile_ops W T S compute_tile g) (seq (Datatypes.S start) len))
         ++ brrs_exit_tail W T)).
    { destruct (Nat.leb_spec S start) as [HleS | HltS].
      - cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
             scope_cross_gpu_validb andb mp_world_size mp_num_channels bounded_ring_rs_protocol].
        assert (Hmod_lt : (start - S) mod W < W) by (apply Nat.mod_upper_bound; lia).
        destruct (Nat.ltb_spec ((start - S) mod W) W); [| lia].
        destruct (Nat.ltb_spec 1 2); [| lia].
        destruct (Nat.ltb_spec 0 (start - S + 1)); [| lia].
        rewrite brrs_mp_prog by exact Hmod_lt.
        change (brrs_rank ((start - S) mod W) 1 (start - S + 1)) with (2 * (start - S + 1) + 1).
        rewrite (brrs_has_release_ch1 W T S compute_tile (start - S) HW ltac:(lia)).
        cbn [andb].
        exists (Nat.max rk (Datatypes.S (2 * (start - S + 1) + 1))),
               (nat_upd2 acq ((start - S) mod W) 1 (Nat.max (acq ((start - S) mod W) 1) (start - S + 1))).
        split; [lia | split; [| reflexivity]].
        intros t0 Ht0.
        destruct (Nat.eqb_spec (t0 + S) start) as [HeqS | HneS].
        + assert (Ht0_eq : t0 = start - S) by lia. subst t0.
          unfold nat_upd2. rewrite !Nat.eqb_refl. cbn. lia.
        + eapply Nat.le_trans; [apply Hacq_bp; lia | apply nat_upd2_max_ge].
      - exists rk, acq. split; [lia | split; [intros t0 Ht0; lia | reflexivity]]. }
    destruct HstepA as [rk1 [acq1 [Hrk1 [Hacq1 HeqA]]]].
    rewrite HeqA. clear HeqA.
    (* Step B: CWriteLocal, CRemoteWrite, CGpuSettle 0, CSysRelease 0 *)
    cbn [check_gpu_ops CWriteLocal gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
         forallb scope_cross_gpu_validb andb negb orb mp_world_size mp_buf_slots mp_num_channels
         bounded_ring_rs_protocol].
    unfold brrs_buf_slots, brrs_scratch.
    destruct (Nat.ltb_spec (W * S) (W * S + 1 + T)); [| lia].
    assert (Hown_lt : start mod W < W) by (apply Nat.mod_upper_bound; lia).
    destruct (Nat.ltb_spec (start mod W) W); [| lia].
    assert (Hslot_lt : brrs_ring_slot S g start < W * S) by (apply ring_slot_lt_WS; assumption).
    destruct (Nat.ltb_spec (brrs_ring_slot S g start) (W * S + 1 + T)); [| lia].
    assert (Hpush_ok :
      (if start mod W =? g then true
       else peer_no_touch_before_g_rel g (brrs_ring_slot S g start) (acq1 (start mod W)) ep0
              (mp_prog (bounded_ring_rs_protocol W T S compute_tile) (start mod W)) &&
            forallb (fun q =>
              if q =? g then true
              else forallb (fun op => negb (op_remote_writes_target (start mod W) (brrs_ring_slot S g start) op))
                           (mp_prog (bounded_ring_rs_protocol W T S compute_tile) q))
              (seq 0 W)) = true).
    { destruct (Nat.eqb_spec (start mod W) g); [reflexivity |].
      rewrite brrs_mp_prog by exact Hown_lt.
      rewrite (brrs_peer_no_touch_slot W T S compute_tile g start (acq1 (start mod W)) ep0
                 HW HS Hg ltac:(lia) Hep0).
      - cbn [andb]. apply forallb_forall. intros q Hq. apply in_seq in Hq.
        destruct (Nat.eqb_spec q g); [reflexivity |].
        rewrite brrs_mp_prog by lia.
        apply brrs_other_gpu_no_remote_write; lia.
      - intros t0 _ HleS Hown. rewrite <- Hown. apply Hacq1. exact HleS. }
    rewrite Hpush_ok.
    assert (Hmix : forallb (fun q =>
      if q =? g then true
      else peer_no_remote_read_before_g_rel g (start mod W) (brrs_ring_slot S g start) (acq1 q) ep0
             (mp_prog (bounded_ring_rs_protocol W T S compute_tile) q)) (seq 0 W) = true).
    { apply forallb_forall. intros q Hq. apply in_seq in Hq.
      destruct (Nat.eqb_spec q g); [reflexivity |].
      rewrite brrs_mp_prog by lia. apply peer_no_remote_read_before_g_rel_no_reads.
      unfold brrs_prog, brrs_exit_tail. apply Forall_app; split.
      - apply Forall_forall. intros op Hin.
        apply in_concat in Hin as [blk [Hblk Hop]].
        apply in_map_iff in Hblk as [t0 [<- _]].
        unfold brrs_tile_ops in Hop.
        apply in_app_or in Hop as [Hbp | Hrest].
        + destruct (S <=? t0); cbn [In] in Hbp; intuition (subst; reflexivity).
        + apply in_app_or in Hrest as [Hprod | Hcons].
          * cbn [In] in Hprod; intuition (subst; reflexivity).
          * destruct (t0 mod W =? q); [| contradiction].
            apply in_app_or in Hcons as [Hacq | Hc2];
              [apply in_map_iff in Hacq as [p [<- _]]; reflexivity | cbn [In] in Hc2; intuition (subst; reflexivity)].
      - repeat (apply Forall_app; split);
          try (apply Forall_map, Forall_forall; intros; reflexivity);
          repeat constructor. }
    rewrite Hmix.
    assert (Hbr : existsb
      (fun '(ch, ep) => has_acquire_before_exit g ch ep
         (mp_prog (bounded_ring_rs_protocol W T S compute_tile) (start mod W)))
      (suffix_releases
         (CGpuSettle SettleGrid 0 (start + 1)
          :: CSysRelease ScopeSys 0 (start + 1)
          :: (if start mod W =? g
              then map (fun p => CSysAcquire ScopeSys p 0 (start + 1)) (seq 0 W)
                   ++ [CLocalPhase (map (fun p => brrs_ring_slot S p start) (seq 0 W))
                                   [brrs_out_slot W S start]
                                   (fun lm _ => list_sum (map (fun p => lm (brrs_ring_slot S p start)) (seq 0 W)))
                                   false;
                       CGpuSettle SettleGrid 1 (start + 1);
                       CSysRelease ScopeSys 1 (start + 1)]
              else [])
          ++ concat (map (brrs_tile_ops W T S compute_tile g) (seq (Datatypes.S start) len))
          ++ brrs_exit_tail W T)) = true).
    { apply existsb_exists. exists (0, T + 1). split.
      - cbn [suffix_releases scope_cross_gpu_validb]. right.
        rewrite !suffix_releases_app. apply in_or_app. right.
        apply in_or_app. right. unfold brrs_exit_tail. cbn. left. reflexivity.
      - rewrite brrs_mp_prog by exact Hown_lt. apply brrs_has_acquire_exit. exact Hg. }
    rewrite Hbr. cbn [andb].
    destruct (Nat.ltb_spec 0 2); [| lia].
    destruct (Nat.ltb_spec 0 (start + 1)); [| lia].
    unfold bool_upd1. rewrite Nat.eqb_refl, Hep0.
    destruct (Nat.ltb_spec start (start + 1)); [| lia].
    change (brrs_rank g 0 (start + 1)) with (2 * (start + 1)).
    destruct (Nat.leb_spec rk1 (2 * (start + 1))); [| lia].
    cbn [andb].
    (* Step C: optional consumer reduction if start mod W = g *)
    destruct (Nat.eqb_spec (start mod W) g) as [Hown_g | Hnwn_g].
    + rewrite <- app_assoc.
      destruct (check_ts_acquires (bounded_ring_rs_protocol W T S compute_tile) brrs_rank g
                  0 (start + 1) (2 * (start + 1)) 0 W
                  (fun x => if x =? 0 then true else false)
                  (nat_upd1 ep0 0 (start + 1)) (2 * (start + 1)) acq1
                  ([CLocalPhase (map (fun p => brrs_ring_slot S p start) (seq 0 W))
                                [brrs_out_slot W S start]
                                (fun lm _ => list_sum (map (fun p => lm (brrs_ring_slot S p start)) (seq 0 W)))
                                false;
                    CGpuSettle SettleGrid 1 (start + 1);
                    CSysRelease ScopeSys 1 (start + 1)]
                   ++ concat (map (brrs_tile_ops W T S compute_tile g) (seq (Datatypes.S start) len))
                   ++ brrs_exit_tail W T))
        as [rk2 [acq2 [Hrk2 [Hacq2 HeqC]]]].
      * cbn. lia.
      * cbn. lia.
      * lia.
      * intros p Hp. split; [reflexivity |].
        rewrite brrs_mp_prog by lia. apply brrs_has_release_ch0. lia.
      * rewrite HeqC.
        cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
             forallb scope_cross_gpu_validb andb negb orb mp_world_size mp_buf_slots mp_num_channels
             bounded_ring_rs_protocol].
        unfold brrs_buf_slots, brrs_out_slot.
        assert (Hreads_ok : forallb (fun o => o <? W * S + 1 + T)
                              (map (fun p => brrs_ring_slot S p start) (seq 0 W)) = true).
        { apply forallb_forall. intros o Ho.
          apply in_map_iff in Ho as [p [<- Hp]]. apply in_seq in Hp.
          apply Nat.ltb_lt. unfold brrs_ring_slot. pose proof (ring_slot_lt_WS W S p start HS ltac:(lia)). lia. }
        rewrite Hreads_ok.
        destruct (Nat.ltb_spec (W * S + 1 + start) (W * S + 1 + T)); [| lia].
        destruct (Nat.ltb_spec 1 2); [| lia].
        destruct (Nat.ltb_spec 0 (start + 1)); [| lia].
        unfold bool_upd1, nat_upd1. cbn [Nat.eqb andb].
        destruct (Nat.ltb_spec (ep0 1) (start + 1)); [| lia].
        change (brrs_rank g 1 (start + 1)) with (2 * (start + 1) + 1).
        destruct (Nat.leb_spec rk2 (2 * (start + 1) + 1)); [| destruct W; cbn in Hrk2; lia].
        cbn [andb].
        apply IH; try lia.
        -- try unfold nat_upd1; cbn [Nat.eqb]; lia.
        -- try unfold nat_upd1; cbn [Nat.eqb]; lia.
        -- intros t0 Ht0. rewrite Hacq2.
           destruct ((0 <=? t0 mod W) && (t0 mod W <? 0 + W) && (1 =? 0)) eqn:E;
             [rewrite Bool.andb_false_r in E; discriminate | apply Hacq1; lia].
    + cbn [app]. apply IH; try lia.
      * unfold nat_upd1. cbn [Nat.eqb]. lia.
      * unfold nat_upd1. cbn [Nat.eqb]. lia.
      * intros t0 Ht0. apply Hacq1; lia.
Qed.

Theorem bounded_ring_rs_protocol_ok : forall W T S compute_tile,
  2 <= W -> 1 <= S -> 1 <= T ->
  mgpu_protocol_ok brrs_rank (bounded_ring_rs_protocol W T S compute_tile) = true.
Proof.
  intros W T S compute_tile HW HS HT.
  unfold mgpu_protocol_ok.
  cbn [mp_world_size mp_buf_slots mp_num_channels mp_progs bounded_ring_rs_protocol].
  unfold brrs_buf_slots.
  rewrite length_map, length_seq, Nat.eqb_refl.
  destruct (Nat.leb_spec 1 W); [| lia].
  destruct (Nat.leb_spec 1 (W * S + 1 + T)); [| lia].
  cbn [andb Nat.leb].
  apply forallb_forall. intros g Hg. apply in_seq in Hg.
  rewrite brrs_mp_prog by lia.
  unfold brrs_prog, gcs_init.
  match goal with |- match ?X with Some _ => true | None => false end = true =>
    destruct X eqn:E; [reflexivity |]
  end.
  exfalso. eapply check_brrs_tiles in E; [exact E | lia | exact HS | lia | lia | reflexivity | lia | lia | intros; lia].
Qed.

Theorem bounded_ring_rs_protocol_no_async : forall W T S compute_tile,
  protocol_no_async (bounded_ring_rs_protocol W T S compute_tile).
Proof.
  intros W T S compute_tile g Hg.
  cbn [mp_world_size bounded_ring_rs_protocol] in Hg.
  rewrite brrs_mp_prog by exact Hg.
  unfold brrs_prog, ops_no_async.
  apply Forall_app; split.
  - apply Forall_forall. intros op Hin.
    apply in_concat in Hin as [blk [Hblk Hop]].
    apply in_map_iff in Hblk as [t [<- _]].
    unfold brrs_tile_ops in Hop.
    apply in_app_or in Hop as [Hbp | Hrest].
    + destruct (S <=? t); cbn [In] in Hbp; intuition (subst; exact I).
    + apply in_app_or in Hrest as [Hprod | Hcons].
      * cbn [In] in Hprod; intuition (subst; exact I).
      * destruct (t mod W =? g); [| contradiction].
        apply in_app_or in Hcons as [Hacq | Hc2].
        -- apply in_map_iff in Hacq as [p [<- _]]; exact I.
        -- cbn [In] in Hc2; intuition (subst; exact I).
  - unfold brrs_exit_tail.
    apply Forall_app; split; [repeat constructor |].
    apply Forall_app; split; [apply Forall_map, Forall_forall; intros; exact I | repeat constructor].
Qed.

Theorem bounded_ring_rs_deadlock_free : forall W T S compute_tile m0 tr st rem,
  2 <= W -> 1 <= S -> 1 <= T ->
  cprog_steps W (brrs_buf_slots W T S)
    (coarse_init m0, rem_init (bounded_ring_rs_protocol W T S compute_tile)) tr (st, rem) ->
  protocol_done W rem \/
  exists g op st' rem', cprog_step W (brrs_buf_slots W T S) (st, rem) (g, op) (st', rem').
Proof.
  intros W T S compute_tile m0 tr st rem HW HS HT Hsteps.
  exact (mgpu_protocol_deadlock_free brrs_rank (bounded_ring_rs_protocol W T S compute_tile) m0 tr st rem
           (bounded_ring_rs_protocol_ok W T S compute_tile HW HS HT) Hsteps).
Qed.

Theorem bounded_ring_rs_terminates : forall W T S compute_tile m0,
  2 <= W -> 1 <= S -> 1 <= T ->
  exists tr st_fin rem_fin,
    cprog_steps W (brrs_buf_slots W T S)
      (coarse_init m0, rem_init (bounded_ring_rs_protocol W T S compute_tile)) tr (st_fin, rem_fin) /\
    protocol_done W rem_fin /\
    cs_fault st_fin = false.
Proof.
  intros W T S compute_tile m0 HW HS HT.
  exact (mgpu_protocol_terminates brrs_rank (bounded_ring_rs_protocol W T S compute_tile) m0
           (bounded_ring_rs_protocol_ok W T S compute_tile HW HS HT)).
Qed.

(** *** 1.5 Functional Correctness Across ALL Interleavings (ALL [W >= 2, S >= 1, T >= 1]) *)

Inductive brrs_pc : Type :=
| BBackAcq (t : nat)
| BLocalWrite (t : nat)
| BPush (t : nat)
| BProdSettle (t : nat)
| BProdRel (t : nat)
| BConsAcq (t k : nat)
| BConsReduce (t : nat)
| BConsSettle (t : nat)
| BConsRel (t : nat)
| BExitSettle
| BExitRel
| BExitAcq (k : nat)
| BExit
| BDone.

Definition brrs_next_tile_pc (T S t : nat) : brrs_pc :=
  if t <? T then (if S <=? t then BBackAcq t else BLocalWrite t)
  else BExitSettle.

Definition brrs_pc_wf (W T S g : nat) (pc : brrs_pc) : Prop :=
  match pc with
  | BBackAcq t => S <= t /\ t < T
  | BLocalWrite t | BPush t | BProdSettle t | BProdRel t => t < T
  | BConsAcq t k => t < T /\ t mod W = g /\ k < W
  | BConsReduce t | BConsSettle t | BConsRel t => t < T /\ t mod W = g
  | BExitAcq k => k < W
  | BExitSettle | BExitRel | BExit | BDone => True
  end.

Definition brrs_tail_from (W T S : nat) (compute_tile : nat -> nat -> nat) (g t : nat)
    : list coarse_op :=
  concat (map (brrs_tile_ops W T S compute_tile g) (seq t (T - t))) ++ brrs_exit_tail W T.

Definition brrs_cons_tail (W T S : nat) (compute_tile : nat -> nat -> nat) (g t : nat)
    : list coarse_op :=
  (if t mod W =? g then
     map (fun p => CSysAcquire ScopeSys p 0 (t + 1)) (seq 0 W)
     ++ [CLocalPhase (map (fun p => brrs_ring_slot S p t) (seq 0 W))
                     [brrs_out_slot W S t]
                     (fun lm _ => list_sum (map (fun p => lm (brrs_ring_slot S p t)) (seq 0 W)))
                     false;
         CGpuSettle SettleGrid 1 (t + 1);
         CSysRelease ScopeSys 1 (t + 1)]
   else [])
  ++ brrs_tail_from W T S compute_tile g (Datatypes.S t).

Definition brrs_rem (W T S : nat) (compute_tile : nat -> nat -> nat) (g : nat) (pc : brrs_pc)
    : list coarse_op :=
  match pc with
  | BBackAcq t =>
      CSysAcquire ScopeSys ((t - S) mod W) 1 (t - S + 1)
      :: CWriteLocal (brrs_scratch W S) (compute_tile g t) false
      :: CRemoteWrite (t mod W) (brrs_scratch W S) (brrs_ring_slot S g t)
      :: CGpuSettle SettleGrid 0 (t + 1)
      :: CSysRelease ScopeSys 0 (t + 1)
      :: brrs_cons_tail W T S compute_tile g t
  | BLocalWrite t =>
      CWriteLocal (brrs_scratch W S) (compute_tile g t) false
      :: CRemoteWrite (t mod W) (brrs_scratch W S) (brrs_ring_slot S g t)
      :: CGpuSettle SettleGrid 0 (t + 1)
      :: CSysRelease ScopeSys 0 (t + 1)
      :: brrs_cons_tail W T S compute_tile g t
  | BPush t =>
      CRemoteWrite (t mod W) (brrs_scratch W S) (brrs_ring_slot S g t)
      :: CGpuSettle SettleGrid 0 (t + 1)
      :: CSysRelease ScopeSys 0 (t + 1)
      :: brrs_cons_tail W T S compute_tile g t
  | BProdSettle t =>
      CGpuSettle SettleGrid 0 (t + 1)
      :: CSysRelease ScopeSys 0 (t + 1)
      :: brrs_cons_tail W T S compute_tile g t
  | BProdRel t =>
      CSysRelease ScopeSys 0 (t + 1)
      :: brrs_cons_tail W T S compute_tile g t
  | BConsAcq t k =>
      map (fun p => CSysAcquire ScopeSys p 0 (t + 1)) (seq k (W - k))
      ++ [CLocalPhase (map (fun p => brrs_ring_slot S p t) (seq 0 W))
                      [brrs_out_slot W S t]
                      (fun lm _ => list_sum (map (fun p => lm (brrs_ring_slot S p t)) (seq 0 W)))
                      false;
          CGpuSettle SettleGrid 1 (t + 1);
          CSysRelease ScopeSys 1 (t + 1)]
      ++ brrs_tail_from W T S compute_tile g (Datatypes.S t)
  | BConsReduce t =>
      CLocalPhase (map (fun p => brrs_ring_slot S p t) (seq 0 W))
                  [brrs_out_slot W S t]
                  (fun lm _ => list_sum (map (fun p => lm (brrs_ring_slot S p t)) (seq 0 W)))
                  false
      :: CGpuSettle SettleGrid 1 (t + 1)
      :: CSysRelease ScopeSys 1 (t + 1)
      :: brrs_tail_from W T S compute_tile g (Datatypes.S t)
  | BConsSettle t =>
      CGpuSettle SettleGrid 1 (t + 1)
      :: CSysRelease ScopeSys 1 (t + 1)
      :: brrs_tail_from W T S compute_tile g (Datatypes.S t)
  | BConsRel t =>
      CSysRelease ScopeSys 1 (t + 1)
      :: brrs_tail_from W T S compute_tile g (Datatypes.S t)
  | BExitSettle => brrs_exit_tail W T
  | BExitRel => CSysRelease ScopeSys 0 (T + 1) :: map (fun p => CSysAcquire ScopeSys p 0 (T + 1)) (seq 0 W) ++ [CExit]
  | BExitAcq k => map (fun p => CSysAcquire ScopeSys p 0 (T + 1)) (seq k (W - k)) ++ [CExit]
  | BExit => [CExit]
  | BDone => []
  end.

Definition brrs_pushed (t : nat) (pc : brrs_pc) : Prop :=
  match pc with
  | BBackAcq t' | BLocalWrite t' | BPush t' => t < t'
  | BProdSettle t' | BProdRel t' | BConsAcq t' _ | BConsReduce t' | BConsSettle t' | BConsRel t' => t <= t'
  | BExitSettle | BExitRel | BExitAcq _ | BExit | BDone => True
  end.

Definition brrs_past_backacq (r : nat) (pc : brrs_pc) : Prop :=
  match pc with
  | BBackAcq t' => r < t'
  | BLocalWrite t' | BPush t' | BProdSettle t' | BProdRel t'
  | BConsAcq t' _ | BConsReduce t' | BConsSettle t' | BConsRel t' => r <= t'
  | BExitSettle | BExitRel | BExitAcq _ | BExit | BDone => True
  end.

Definition brrs_before_cons_rel (t : nat) (pc : brrs_pc) : Prop :=
  match pc with
  | BBackAcq t' | BLocalWrite t' | BPush t' | BProdSettle t' | BProdRel t'
  | BConsAcq t' _ | BConsReduce t' | BConsSettle t' | BConsRel t' => t' <= t
  | BExitSettle | BExitRel | BExitAcq _ | BExit | BDone => False
  end.

Definition brrs_out_done (t : nat) (pc : brrs_pc) : Prop :=
  match pc with
  | BBackAcq t' | BLocalWrite t' | BPush t' | BProdSettle t' | BProdRel t'
  | BConsAcq t' _ | BConsReduce t' => t < t'
  | BConsSettle t' | BConsRel t' => t <= t'
  | BExitSettle | BExitRel | BExitAcq _ | BExit | BDone => True
  end.

Definition brrs_inv (W T S : nat) (compute_tile : nat -> nat -> nat)
    (st : coarse_state) (pcs : nat -> brrs_pc) (rem : nat -> list coarse_op) : Prop :=
  (forall g, g < W -> brrs_pc_wf W T S g (pcs g) /\ rem g = brrs_rem W T S compute_tile g (pcs g)) /\
  (forall g t, g < W -> pcs g = BPush t ->
     cs_mem st (sym_addr (brrs_buf_slots W T S) g (brrs_scratch W S)) = compute_tile g t) /\
  (forall g t, g < W -> t < T -> brrs_pushed t (pcs g) ->
     cs_sig st (t mod W) 1 < t + 1 ->
     cs_mem st (sym_addr (brrs_buf_slots W T S) (t mod W) (brrs_ring_slot S g t)) = compute_tile g t) /\
  (forall g t, g < W -> t < T -> t + 1 <= cs_sig st g 0 -> brrs_pushed t (pcs g)) /\
  (forall g t, g < W -> t < T -> brrs_before_cons_rel t (pcs g) -> cs_sig st g 1 < t + 1) /\
  (forall g t, g < W -> t + S < T -> brrs_past_backacq (t + S) (pcs g) ->
     t + 1 <= cs_sig st (t mod W) 1) /\
  (forall g t k, g < W -> pcs g = BConsAcq t k ->
     forall p, p < k -> t + 1 <= cs_sig st p 0) /\
  (forall g t, g < W -> pcs g = BConsReduce t ->
     forall p, p < W -> t + 1 <= cs_sig st p 0) /\
  (forall g t, g < W -> t < T -> t mod W = g -> brrs_out_done t (pcs g) ->
     cs_mem st (sym_addr (brrs_buf_slots W T S) g (brrs_out_slot W S t)) =
     list_sum (map (fun p => compute_tile p t) (seq 0 W))).

Lemma brrs_tail_from_eq_next : forall W T S compute_tile g t,
  brrs_tail_from W T S compute_tile g t =
  brrs_rem W T S compute_tile g (brrs_next_tile_pc T S t).
Proof.
  intros W T S compute_tile g t. unfold brrs_next_tile_pc, brrs_tail_from.
  destruct (Nat.ltb_spec t T) as [Hlt | Hge].
  - rewrite seq_split_head by exact Hlt. cbn [map concat]. rewrite <- app_assoc.
    unfold brrs_tile_ops at 1. rewrite <- !app_assoc.
    destruct (Nat.leb_spec S t); reflexivity.
  - replace (T - t) with 0 by lia. reflexivity.
Qed.

Lemma brrs_inv_init : forall W T S compute_tile m0,
  1 <= W -> 1 <= S -> 1 <= T ->
  brrs_inv W T S compute_tile (coarse_init m0) (fun _ => BLocalWrite 0)
    (rem_init (bounded_ring_rs_protocol W T S compute_tile)).
Proof.
  intros W T S compute_tile m0 HW HS HT.
  unfold brrs_inv. split_and; [| intros; cbn in *; try lia; try discriminate ..].
  intros g Hg. split; [cbn; exact HT |].
  unfold rem_init. rewrite brrs_mp_prog by exact Hg.
  unfold brrs_prog.
  replace (seq 0 T) with (seq 0 (T - 0)) by (f_equal; lia).
  rewrite seq_split_head by lia. cbn [map concat]. rewrite <- app_assoc.
  unfold brrs_tile_ops at 1. destruct (Nat.leb_spec S 0); [lia |].
  rewrite <- !app_assoc. cbn [app]. reflexivity.
Qed.

Lemma existsb_ring_slot_in_seq : forall W S p t,
  1 <= S -> p < W ->
  existsb (Nat.eqb (brrs_ring_slot S p t))
    (map (fun q => brrs_ring_slot S q t) (seq 0 W)) = true.
Proof.
  intros W S p t HS Hp.
  apply existsb_exists. exists (brrs_ring_slot S p t). split.
  - apply in_map_iff. exists p. split; [reflexivity | apply in_seq; lia].
  - apply Nat.eqb_refl.
Qed.

Lemma brrs_inv_step : forall W T S compute_tile st pcs rem g op st' rem',
  1 <= W -> 1 <= S -> 1 <= T ->
  brrs_inv W T S compute_tile st pcs rem ->
  cprog_step W (brrs_buf_slots W T S) (st, rem) (g, op) (st', rem') ->
  exists pcs', brrs_inv W T S compute_tile st' pcs' rem'.
Proof.
  intros W T S compute_tile st pcs rem g op st' rem' HW HS HT
    [Hrem [Hscr [Hring [Hsig0 [Hsig1 [Hback [Hca [Hcr Hout]]]]]]]] Hstep.
  inversion Hstep as [? ? ? ? rest ? Hg Hrg Hcstep]; subst.
  destruct (Hrem g Hg) as [Hwf Hrg_eq]. rewrite Hrg in Hrg_eq.
  unfold brrs_inv.
  destruct (pcs g) eqn:Epc.
  - (* BBackAcq t *)
    destruct Hwf as [HleS Ht].
    cbn [brrs_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (BLocalWrite t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | reflexivity]); try (apply Hrem; assumption); try discriminate;
      try (apply Hscr; assumption);
      try (apply Hring; [exact Hg | assumption | rewrite Epc; assumption | assumption]);
      try (apply Hring; assumption);
      try (pose proof (Hsig0 g t0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hp; rewrite Epc in Hp; exact Hp);
      try (apply Hsig0; assumption);
      try (apply Hsig1; [exact Hg | assumption | rewrite Epc; assumption]);
      try (apply Hsig1; assumption);
      try (match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end);
      try (match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end);
      try (apply Hout; [exact Hg | assumption | assumption | rewrite Epc; assumption]);
      try (apply Hout; assumption).
    + cbn [brrs_past_backacq] in *.
      destruct (Nat.eqb_spec (t0 + S) t) as [HeqS | HneS].
      * replace t0 with (t - S) by lia. assumption.
      * eapply Hback; [exact Hg | assumption | rewrite Epc; cbn; lia].
    + match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end.
  - (* BLocalWrite t *)
    cbn [brrs_pc_wf] in Hwf.
    cbn [brrs_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (BPush t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig apply_local_writes] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | reflexivity]); try (apply Hrem; assumption); try discriminate;
      try (pose proof (Hsig0 g t0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hp; rewrite Epc in Hp; exact Hp);
      try (apply Hsig0; assumption);
      try (apply Hsig1; [exact Hg | assumption | rewrite Epc; assumption]);
      try (apply Hsig1; assumption);
      try (eapply Hback; [exact Hg | assumption | rewrite Epc; assumption]);
      try (match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end);
      try (match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end);
      try (match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end).
    + match goal with H : BPush _ = BPush _ |- _ => inversion H; subst end.
      rewrite mem_upd_eq. reflexivity.
    + rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_scratch; solve_sym_neq).
      apply Hscr; assumption.
    + assert (Hslot_lt : brrs_ring_slot S g t0 < W * S) by (apply ring_slot_lt_WS; assumption).
      rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_scratch; solve_sym_neq).
      apply Hring; [exact Hg | assumption | rewrite Epc; assumption | assumption].
    + assert (Hslot_lt : brrs_ring_slot S g0 t0 < W * S) by (apply ring_slot_lt_WS; assumption).
      rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_scratch; solve_sym_neq).
      apply Hring; assumption.
    + rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_scratch, brrs_out_slot; solve_sym_neq).
      apply Hout; [exact Hg | assumption | assumption | rewrite Epc; assumption].
    + rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_scratch, brrs_out_slot; solve_sym_neq).
      apply Hout; assumption.
  - (* BPush t *)
    cbn [brrs_pc_wf] in Hwf.
    cbn [brrs_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    assert (Hval_g : cs_mem st (sym_addr (brrs_buf_slots W T S) g (brrs_scratch W S)) = compute_tile g t)
      by (apply Hscr; [exact Hg | exact Epc]).
    assert (Hslot_t : brrs_ring_slot S g t < W * S) by (apply ring_slot_lt_WS; assumption).
    exists (pc_upd pcs g (BProdSettle t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | reflexivity]); try (apply Hrem; assumption); try discriminate;
      try (pose proof (Hsig0 g t0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hp; rewrite Epc in Hp; cbn in Hp |- *; lia);
      try (apply Hsig0; assumption);
      try (apply Hsig1; [exact Hg | assumption | rewrite Epc; assumption]);
      try (apply Hsig1; assumption);
      try (eapply Hback; [exact Hg | assumption | rewrite Epc; assumption]);
      try (match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end);
      try (match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end);
      try (match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end).
    + rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_scratch; solve_sym_neq).
      apply Hscr; assumption.
    + (* Ring slot for same producer g, tile t0 <= t *)
      destruct (Nat.eqb_spec t0 t) as [-> | Hne_t].
      * rewrite mem_upd_eq. exact Hval_g.
      * assert (Hslot_t0 : brrs_ring_slot S g t0 < W * S) by (apply ring_slot_lt_WS; assumption).
        rewrite mem_upd_neq.
        -- apply Hring; [exact Hg | assumption | rewrite Epc; cbn in *; lia | assumption].
        -- intro Heq. apply sym_addr_injective in Heq;
             [| unfold brrs_buf_slots; lia | unfold brrs_buf_slots; lia].
           destruct Heq as [Hmod_W Hslot_eq].
           unfold brrs_ring_slot in Hslot_eq.
           apply ring_slot_inj in Hslot_eq;
             [| apply Nat.mod_upper_bound; lia | apply Nat.mod_upper_bound; lia].
           destruct Hslot_eq as [_ Hmod_S].
           assert (Ht0_lt : t0 < t) by (cbn in *; lia).
           assert (Hle_S : t0 + S <= t) by (apply lt_same_mod_add_le; lia).
           assert (Hbp_le : t0 + 1 <= cs_sig st (t0 mod W) 1).
           { apply (Hback g t0 Hg ltac:(lia)). rewrite Epc. cbn. exact Hle_S. }
           lia.
    + (* Ring slot for different producer g0 <> g *)
      assert (Hslot_t0 : brrs_ring_slot S g0 t0 < W * S) by (apply ring_slot_lt_WS; assumption).
      rewrite mem_upd_neq.
      * apply Hring; assumption.
      * intro Heq. apply sym_addr_injective in Heq;
          [| unfold brrs_buf_slots; lia | unfold brrs_buf_slots; lia].
        destruct Heq as [_ Hslot_eq]. unfold brrs_ring_slot in Hslot_eq.
        apply ring_slot_inj in Hslot_eq;
          [destruct Hslot_eq; lia | apply Nat.mod_upper_bound; lia | apply Nat.mod_upper_bound; lia].
    + rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_out_slot; solve_sym_neq).
      apply Hout; [exact Hg | assumption | assumption | rewrite Epc; assumption].
    + rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_out_slot; solve_sym_neq).
      apply Hout; assumption.
  - (* BProdSettle t *)
    cbn [brrs_pc_wf] in Hwf.
    cbn [brrs_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (BProdRel t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | reflexivity]); try (apply Hrem; assumption); try discriminate;
      try (apply Hscr; assumption);
      try (apply Hring; [exact Hg | assumption | rewrite Epc; assumption | assumption]);
      try (apply Hring; assumption);
      try (pose proof (Hsig0 g t0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hp; rewrite Epc in Hp; exact Hp);
      try (apply Hsig0; assumption);
      try (apply Hsig1; [exact Hg | assumption | rewrite Epc; assumption]);
      try (apply Hsig1; assumption);
      try (eapply Hback; [exact Hg | assumption | rewrite Epc; assumption]);
      try (match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end);
      try (match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end);
      try (match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end);
      try (apply Hout; [exact Hg | assumption | assumption | rewrite Epc; assumption]);
      try (apply Hout; assumption).
  - (* BProdRel t *)
    cbn [brrs_pc_wf] in Hwf.
    cbn [brrs_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (if t mod W =? g then BConsAcq t 0 else brrs_next_tile_pc T S (Datatypes.S t))).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption);
      try (destruct (Nat.eqb_spec (t mod W) g); [discriminate | unfold brrs_next_tile_pc in *; destruct (Datatypes.S t <? T); [destruct (S <=? Datatypes.S t); discriminate | discriminate]]);
      try (apply Hscr; assumption).
    + (* Hrem g *)
      destruct (Nat.eqb_spec (t mod W) g) as [Hown | Hnwn].
      * split; [cbn; lia |]. unfold brrs_cons_tail. rewrite (proj2 (Nat.eqb_eq _ _) Hown).
        cbn [brrs_rem]. rewrite Nat.sub_0_r, <- app_assoc. reflexivity.
      * split.
        -- unfold brrs_next_tile_pc. destruct (Nat.ltb_spec (Datatypes.S t) T); [| exact I].
           destruct (Nat.leb_spec S (Datatypes.S t)); cbn; lia.
        -- unfold brrs_cons_tail. rewrite (proj2 (Nat.eqb_neq _ _) Hnwn). cbn [app].
           apply brrs_tail_from_eq_next.
    + (* Hring g *)
      assert (Hcs1 : cs_sig st (t0 mod W) 1 < t0 + 1).
      { unfold nat_upd2 in *. destruct ((t0 mod W =? g) && (1 =? 0)) eqn:E;
          [rewrite Bool.andb_false_r in E; discriminate | assumption]. }
      apply Hring; [exact Hg | assumption | | exact Hcs1].
      rewrite Epc. destruct (Nat.eqb_spec (t mod W) g); [exact H1 |].
      unfold brrs_next_tile_pc in H1. destruct (Nat.ltb_spec (Datatypes.S t) T);
        [destruct (Nat.leb_spec S (Datatypes.S t)); cbn in *; lia | cbn in *; lia].
    + (* Hring g0 <> g *)
      assert (Hcs1 : cs_sig st (t0 mod W) 1 < t0 + 1).
      { unfold nat_upd2 in *. destruct ((t0 mod W =? g) && (1 =? 0)) eqn:E;
          [rewrite Bool.andb_false_r in E; discriminate | assumption]. }
      apply Hring; assumption.
    + (* Hsig0 g *)
      unfold nat_upd2 in *. rewrite !Nat.eqb_refl in *. cbn [andb] in *.
      destruct (Nat.le_gt_cases (cs_sig st g 0) (t + 1)) as [Hle | Hgt].
      * destruct (Nat.eqb_spec (t mod W) g); [cbn; lia |].
        unfold brrs_next_tile_pc. destruct (Nat.ltb_spec (Datatypes.S t) T);
          [destruct (Nat.leb_spec S (Datatypes.S t)); cbn; lia | exact I].
      * pose proof (Hsig0 g t0 Hg ltac:(assumption) ltac:(lia)) as Hp.
        rewrite Epc in Hp. destruct (Nat.eqb_spec (t mod W) g); [exact Hp |].
        unfold brrs_next_tile_pc. destruct (Nat.ltb_spec (Datatypes.S t) T);
          [destruct (Nat.leb_spec S (Datatypes.S t)); cbn in *; lia | exact I].
    + (* Hsig0 g0 <> g *)
      unfold nat_upd2 in *.
      match goal with Hneq : ?x <> g |- _ => destruct (Nat.eqb_spec x g); [congruence |] end.
      cbn [andb] in *. apply Hsig0; assumption.
    + (* Hsig1 g *)
      unfold nat_upd2. rewrite Bool.andb_false_r.
      apply Hsig1; [exact Hg | assumption | rewrite Epc].
      destruct (Nat.eqb_spec (t mod W) g); [assumption |].
      unfold brrs_next_tile_pc in *. destruct (Nat.ltb_spec (Datatypes.S t) T);
        [destruct (Nat.leb_spec S (Datatypes.S t)); cbn in *; lia | contradiction].
    + (* Hsig1 g0 <> g *)
      unfold nat_upd2. rewrite Bool.andb_false_r. apply Hsig1; assumption.
    + (* Hback g *)
      unfold nat_upd2. rewrite Bool.andb_false_r.
      eapply Hback; [exact Hg | assumption | rewrite Epc].
      destruct (Nat.eqb_spec (t mod W) g); [assumption |].
      unfold brrs_next_tile_pc in *. destruct (Nat.ltb_spec (Datatypes.S t) T);
        [destruct (Nat.leb_spec S (Datatypes.S t)); cbn in *; lia | cbn in *; lia].
    + (* Hback g0 <> g *)
      unfold nat_upd2. rewrite Bool.andb_false_r. match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end.
    + (* Hca g *)
      destruct (Nat.eqb_spec (t mod W) g);
        [match goal with H : BConsAcq _ _ = BConsAcq _ _ |- _ => inversion H; subst end; lia
        | unfold brrs_next_tile_pc in *; destruct (Datatypes.S t <? T); [destruct (S <=? Datatypes.S t); discriminate | discriminate]].
    + (* Hca g0 <> g *)
      eapply Nat.le_trans; [| apply nat_upd2_max_ge]. match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end.
    + (* Hcr g0 <> g *)
      eapply Nat.le_trans; [| apply nat_upd2_max_ge]. match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end.
    + (* Hout g *)
      apply Hout; [exact Hg | assumption | assumption | rewrite Epc].
      destruct (Nat.eqb_spec (t mod W) g) as [Hown | Hnwn]; [assumption |].
      unfold brrs_next_tile_pc in *. destruct (Nat.ltb_spec (Datatypes.S t) T);
        [destruct (Nat.leb_spec S (Datatypes.S t)); cbn in *; [assert (t0 <> t) by congruence; lia | assert (t0 <> t) by congruence; lia]
        | cbn in *; assert (t0 <> t) by congruence; lia].
    + (* Hout g0 <> g *)
      apply Hout; assumption.
  - (* BConsAcq t k *)
    destruct Hwf as [Ht [Hown Hk]].
    cbn [brrs_rem] in Hrg_eq. rewrite seq_split_head in Hrg_eq by exact Hk.
    cbn [map app] in Hrg_eq. inversion Hrg_eq; subst op rest. revert Hown; inversion Hcstep; subst; intro Hown.
    exists (pc_upd pcs g (if Datatypes.S k <? W then BConsAcq t (Datatypes.S k) else BConsReduce t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption);
      try (destruct (Nat.ltb_spec (Datatypes.S k) W); discriminate);
      try (apply Hscr; assumption);
      try (apply Hring; [exact Hg | assumption | rewrite Epc; destruct (Nat.ltb_spec (Datatypes.S k) W); assumption | assumption]);
      try (apply Hring; assumption);
      try (pose proof (Hsig0 g t0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hp; rewrite Epc in Hp; destruct (Nat.ltb_spec (Datatypes.S k) W); exact Hp);
      try (apply Hsig0; assumption);
      try (apply Hsig1; [exact Hg | assumption | rewrite Epc; destruct (Nat.ltb_spec (Datatypes.S k) W); assumption]);
      try (apply Hsig1; assumption);
      try (eapply Hback; [exact Hg | assumption | rewrite Epc; destruct (Nat.ltb_spec (Datatypes.S k) W); assumption]);
      try (match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end);
      try (apply Hout; [exact Hg | assumption | assumption | rewrite Epc; destruct (Nat.ltb_spec (Datatypes.S k) W); assumption]);
      try (apply Hout; assumption).
    + destruct (Nat.ltb_spec (Datatypes.S k) W).
      * split; [cbn; lia | reflexivity].
      * split; [cbn; lia | replace (W - Datatypes.S k) with 0 by lia; reflexivity].
    + destruct (Nat.ltb_spec (Datatypes.S k) W); [| discriminate].
      match goal with H : BConsAcq _ _ = BConsAcq _ _ |- _ => inversion H; subst end.
      destruct (Nat.eqb_spec p k) as [-> | Hne]; [assumption | eapply Hca; [exact Hg | exact Epc | lia]].
    + match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end.
    + destruct (Nat.ltb_spec (Datatypes.S k) W); [discriminate |].
      match goal with H : BConsReduce _ = BConsReduce _ |- _ => inversion H; subst end.
      destruct (Nat.eqb_spec p k) as [-> | Hne]; [assumption | eapply Hca; [exact Hg | exact Epc | lia]].
    + match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end.
  - (* BConsReduce t *)
    destruct Hwf as [Ht Hown].
    cbn [brrs_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. revert Hown; inversion Hcstep; subst; intro Hown.
    assert (Hsig1_lt : cs_sig st g 1 < t + 1)
      by (apply Hsig1; [exact Hg | exact Ht | rewrite Epc; cbn; lia]).
    assert (Hsum_eq :
      list_sum (map (fun p =>
        (if existsb (Nat.eqb (brrs_ring_slot S p t)) (map (fun q => brrs_ring_slot S q t) (seq 0 W))
         then cs_mem st (sym_addr (brrs_buf_slots W T S) g (brrs_ring_slot S p t)) else 0)) (seq 0 W)) =
      list_sum (map (fun p => compute_tile p t) (seq 0 W))).
    { f_equal. apply map_ext_in. intros p Hp. apply in_seq in Hp.
      rewrite existsb_ring_slot_in_seq by lia.
      rewrite <- Hown.
      apply Hring; [lia | exact Ht | | rewrite Hown; exact Hsig1_lt].
      apply Hsig0; [lia | exact Ht | eapply Hcr; [exact Hg | exact Epc | lia]]. }
    exists (pc_upd pcs g (BConsSettle t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig apply_local_writes] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | reflexivity]); try (apply Hrem; assumption); try discriminate;
      try (pose proof (Hsig0 g t0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hp; rewrite Epc in Hp; exact Hp);
      try (apply Hsig0; assumption);
      try (apply Hsig1; [exact Hg | assumption | rewrite Epc; assumption]);
      try (apply Hsig1; assumption);
      try (eapply Hback; [exact Hg | assumption | rewrite Epc; assumption]);
      try (match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end);
      try (match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end);
      try (match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end).
    + rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_scratch, brrs_out_slot; solve_sym_neq).
      apply Hscr; assumption.
    + assert (Hslot_lt : brrs_ring_slot S g t0 < W * S) by (apply ring_slot_lt_WS; assumption).
      rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_out_slot; solve_sym_neq).
      apply Hring; [exact Hg | assumption | rewrite Epc; assumption | assumption].
    + assert (Hslot_lt : brrs_ring_slot S g0 t0 < W * S) by (apply ring_slot_lt_WS; assumption).
      rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_out_slot; solve_sym_neq).
      apply Hring; assumption.
    + destruct (Nat.eqb_spec t0 t) as [-> | Hne].
      * rewrite mem_upd_eq. exact Hsum_eq.
      * rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_out_slot; solve_sym_neq).
        apply Hout; [exact Hg | assumption | assumption | rewrite Epc; cbn in *; lia].
    + rewrite mem_upd_neq by (unfold brrs_buf_slots, brrs_out_slot; solve_sym_neq).
      apply Hout; assumption.
  - (* BConsSettle t *)
    destruct Hwf as [Ht Hown].
    cbn [brrs_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. revert Hown; inversion Hcstep; subst; intro Hown.
    exists (pc_upd pcs g (BConsRel t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | reflexivity]); try (apply Hrem; assumption); try discriminate;
      try (apply Hscr; assumption);
      try (apply Hring; [exact Hg | assumption | rewrite Epc; assumption | assumption]);
      try (apply Hring; assumption);
      try (pose proof (Hsig0 g t0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hp; rewrite Epc in Hp; exact Hp);
      try (apply Hsig0; assumption);
      try (apply Hsig1; [exact Hg | assumption | rewrite Epc; assumption]);
      try (apply Hsig1; assumption);
      try (eapply Hback; [exact Hg | assumption | rewrite Epc; assumption]);
      try (match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end);
      try (match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end);
      try (match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end);
      try (apply Hout; [exact Hg | assumption | assumption | rewrite Epc; assumption]);
      try (apply Hout; assumption).
  - (* BConsRel t *)
    destruct Hwf as [Ht Hown].
    cbn [brrs_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. revert Hown; inversion Hcstep; subst; intro Hown.
    exists (pc_upd pcs g (brrs_next_tile_pc T S (Datatypes.S t))).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption);
      try (unfold brrs_next_tile_pc in *; destruct (Datatypes.S t <? T); [destruct (S <=? Datatypes.S t); discriminate | discriminate]);
      try (apply Hscr; assumption).
    + split.
      * unfold brrs_next_tile_pc. destruct (Nat.ltb_spec (Datatypes.S t) T); [| exact I].
        destruct (Nat.leb_spec S (Datatypes.S t)); cbn; lia.
      * apply brrs_tail_from_eq_next.
    + (* Hring g *)
      assert (Hcs1 : cs_sig st (t0 mod W) 1 < t0 + 1).
      { eapply Nat.le_lt_trans; [apply nat_upd2_max_ge | eassumption]. }
      apply Hring; [exact Hg | assumption | | exact Hcs1].
      rewrite Epc. unfold brrs_next_tile_pc in *.
      destruct (Nat.ltb_spec (Datatypes.S t) T);
        [destruct (Nat.leb_spec S (Datatypes.S t)); cbn in *; lia | cbn in *; lia].
    + (* Hring g0 <> g *)
      assert (Hcs1 : cs_sig st (t0 mod W) 1 < t0 + 1).
      { eapply Nat.le_lt_trans; [apply nat_upd2_max_ge | eassumption]. }
      apply Hring; assumption.
    + (* Hsig0 g *)
      unfold nat_upd2 in *. rewrite Bool.andb_false_r in *.
      pose proof (Hsig0 g t0 Hg ltac:(assumption) ltac:(assumption)) as Hp.
      rewrite Epc in Hp. unfold brrs_next_tile_pc.
      destruct (Nat.ltb_spec (Datatypes.S t) T);
        [destruct (Nat.leb_spec S (Datatypes.S t)); cbn in *; lia | exact I].
    + (* Hsig0 g0 <> g *)
      unfold nat_upd2 in *. rewrite Bool.andb_false_r in *. apply Hsig0; assumption.
    + (* Hsig1 g *)
      unfold nat_upd2. rewrite !Nat.eqb_refl. cbn [andb].
      assert (Hlt_t0 : t < t0).
      { unfold brrs_next_tile_pc in *.
        destruct (Nat.ltb_spec (Datatypes.S t) T);
          [destruct (Nat.leb_spec S (Datatypes.S t)); cbn in *; lia | contradiction]. }
      assert (Hprev : cs_sig st g 1 < t0 + 1)
        by (apply Hsig1; [exact Hg | assumption | rewrite Epc; cbn; lia]).
      lia.
    + (* Hsig1 g0 <> g *)
      unfold nat_upd2.
      match goal with Hneq : ?x <> g |- _ => destruct (Nat.eqb_spec x g); [congruence |] end.
      cbn [andb]. apply Hsig1; assumption.
    + (* Hback g *)
      eapply Nat.le_trans; [| apply nat_upd2_max_ge].
      eapply Hback; [exact Hg | assumption | rewrite Epc].
      unfold brrs_next_tile_pc in *.
      destruct (Nat.ltb_spec (Datatypes.S t) T);
        [destruct (Nat.leb_spec S (Datatypes.S t)); cbn in *; lia | cbn in *; lia].
    + (* Hback g0 <> g *)
      eapply Nat.le_trans; [| apply nat_upd2_max_ge]. match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end.
    + (* Hca g0 <> g *)
      unfold nat_upd2. rewrite Bool.andb_false_r. match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end.
    + (* Hcr g0 <> g *)
      unfold nat_upd2. rewrite Bool.andb_false_r. match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end.
    + (* Hout g *)
      apply Hout; [exact Hg | assumption | assumption | rewrite Epc].
      unfold brrs_next_tile_pc in *.
      destruct (Nat.ltb_spec (Datatypes.S t) T);
        [destruct (Nat.leb_spec S (Datatypes.S t)); cbn in *; lia | cbn in *; lia].
    + (* Hout g0 <> g *)
      apply Hout; assumption.
  - (* BExitSettle *)
    cbn [brrs_rem] in Hrg_eq. unfold brrs_exit_tail in Hrg_eq. cbn [app] in Hrg_eq.
    inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g BExitRel).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption); try discriminate; try contradiction;
      try (apply Hscr; assumption);
      try (apply Hring; [exact Hg | assumption | rewrite Epc; exact I | assumption]);
      try (apply Hring; assumption);
      try exact I;
      try (apply Hsig0; assumption);
      try (apply Hsig1; assumption);
      try (eapply Hback; [exact Hg | assumption | rewrite Epc; exact I]);
      try (match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end);
      try (match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end);
      try (match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end);
      try (apply Hout; [exact Hg | assumption | assumption | rewrite Epc; exact I]);
      try (apply Hout; assumption).
  - (* BExitRel *)
    cbn [brrs_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (BExitAcq 0)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | cbn [brrs_rem]; rewrite Nat.sub_0_r; reflexivity]);
      try (apply Hrem; assumption); try discriminate; try contradiction;
      try (apply Hscr; assumption);
      try exact I;
      try (apply Hout; [exact Hg | assumption | assumption | rewrite Epc; exact I]);
      try (apply Hout; assumption).
    + unfold nat_upd2 in *. rewrite Bool.andb_false_r in *.
      apply Hring; [exact Hg | assumption | rewrite Epc; exact I | assumption].
    + unfold nat_upd2 in *. rewrite Bool.andb_false_r in *. apply Hring; assumption.
    + unfold nat_upd2 in *.
      match goal with Hneq : ?x <> g |- _ => destruct (Nat.eqb_spec x g); [congruence |] end.
      cbn [andb] in *. apply Hsig0; assumption.
    + unfold nat_upd2. rewrite Bool.andb_false_r. apply Hsig1; assumption.
    + unfold nat_upd2. rewrite Bool.andb_false_r. eapply Hback; [exact Hg | assumption | rewrite Epc; exact I].
    + unfold nat_upd2. rewrite Bool.andb_false_r. match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end.
    + eapply Nat.le_trans; [| apply nat_upd2_max_ge]. match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end.
    + eapply Nat.le_trans; [| apply nat_upd2_max_ge]. match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end.
  - (* BExitAcq k *)
    cbn [brrs_pc_wf] in Hwf.
    cbn [brrs_rem] in Hrg_eq. rewrite seq_split_head in Hrg_eq by exact Hwf.
    cbn [map app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (if Datatypes.S k <? W then BExitAcq (Datatypes.S k) else BExit)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption);
      try (destruct (Nat.ltb_spec (Datatypes.S k) W); discriminate);
      try (destruct (Nat.ltb_spec (Datatypes.S k) W); contradiction);
      try (apply Hscr; assumption);
      try (apply Hring; [exact Hg | assumption | rewrite Epc; exact I | assumption]);
      try (apply Hring; assumption);
      try (destruct (Nat.ltb_spec (Datatypes.S k) W); exact I);
      try (apply Hsig0; assumption);
      try (apply Hsig1; assumption);
      try (eapply Hback; [exact Hg | assumption | rewrite Epc; exact I]);
      try (match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end);
      try (match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end);
      try (match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end);
      try (apply Hout; [exact Hg | assumption | assumption | rewrite Epc; exact I]);
      try (apply Hout; assumption).
    destruct (Nat.ltb_spec (Datatypes.S k) W).
    + split; [cbn; lia | reflexivity].
    + split; [exact I | replace (W - Datatypes.S k) with 0 by lia; reflexivity].
  - (* BExit *)
    cbn [brrs_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g BDone).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption); try discriminate; try contradiction;
      try (apply Hscr; assumption);
      try (apply Hring; [exact Hg | assumption | rewrite Epc; exact I | assumption]);
      try (apply Hring; assumption);
      try exact I;
      try (apply Hsig0; assumption);
      try (apply Hsig1; assumption);
      try (eapply Hback; [exact Hg | assumption | rewrite Epc; exact I]);
      try (match goal with Hb : brrs_past_backacq (?t0 + S) (pcs ?g0) |- _ => exact (Hback g0 t0 ltac:(assumption) ltac:(assumption) Hb) end);
      try (match goal with Heq : pcs ?g0 = BConsAcq ?t0 ?k0 |- _ => eapply (Hca g0 t0 k0 ltac:(assumption) Heq); assumption end);
      try (match goal with Heq : pcs ?g0 = BConsReduce ?t0 |- _ => eapply (Hcr g0 t0 ltac:(assumption) Heq); assumption end);
      try (apply Hout; [exact Hg | assumption | assumption | rewrite Epc; exact I]);
      try (apply Hout; assumption).
  - (* BDone *)
    cbn [brrs_rem] in Hrg_eq. discriminate.
Qed.

Theorem bounded_ring_rs_correct_all_WTS : forall W T S compute_tile m0 tr st_fin rem_fin,
  2 <= W -> 1 <= S -> 1 <= T ->
  cprog_steps W (brrs_buf_slots W T S)
    (coarse_init m0, rem_init (bounded_ring_rs_protocol W T S compute_tile))
    tr (st_fin, rem_fin) ->
  protocol_done W rem_fin ->
  cs_fault st_fin = false /\
  (forall t, t < T ->
     cs_mem st_fin (sym_addr (brrs_buf_slots W T S) (t mod W) (brrs_out_slot W S t)) =
     list_sum (map (fun p => compute_tile p t) (seq 0 W))).
Proof.
  intros W T S compute_tile m0 tr st_fin rem_fin HW HS HT Hsteps Hdone.
  split.
  - eapply mgpu_protocol_fault_free;
      [apply bounded_ring_rs_protocol_ok; [exact HW | exact HS | exact HT] | exact Hsteps].
  - assert (Hinv : exists pcs, brrs_inv W T S compute_tile st_fin pcs rem_fin).
    { eapply cprog_steps_inv with (Inv := fun s r => exists pcs, brrs_inv W T S compute_tile s pcs r);
        [eexists; apply brrs_inv_init; lia
        | intros s r g op s' r' [pcs0 H0] Hs; eapply brrs_inv_step; [lia | exact HS | exact HT | exact H0 | exact Hs]
        | exact Hsteps]. }
    destruct Hinv as [pcs [Hrem [_ [_ [_ [_ [_ [_ [_ Hout]]]]]]]]].
    intros t Ht.
    assert (Hmod : t mod W < W) by (apply Nat.mod_upper_bound; lia).
    apply Hout; [exact Hmod | exact Ht | reflexivity |].
    destruct (Hrem (t mod W) Hmod) as [Hwf Hrg].
    rewrite (Hdone (t mod W) Hmod) in Hrg.
    destruct (pcs (t mod W)); cbn in Hwf, Hrg; try discriminate; try exact I.
    destruct Hwf as [_ [_ Hk]]. rewrite seq_split_head in Hrg by exact Hk. cbn in Hrg. discriminate.
Qed.

Theorem bounded_ring_rs_a100_device_refines_spec : forall device L W T S compute_tile m0 m_final,
  2 <= W -> 1 <= S -> 1 <= T ->
  ml_world_size L = W ->
  ml_buf_slots L = brrs_buf_slots W T S ->
  ml_num_channels L = 2 ->
  multigpu_signal_contract L ->
  a100_nvlink_sync_conformance device ->
  device L m0 (bounded_ring_rs_protocol W T S compute_tile) m_final ->
  forall t, t < T ->
    m_final (sym_addr (brrs_buf_slots W T S) (t mod W) (brrs_out_slot W S t)) =
    list_sum (map (fun p => compute_tile p t) (seq 0 W)).
Proof.
  intros device L W T S compute_tile m0 m_final HW HS HT HLW HLS HLC Hsig Hconf Hdev t Ht.
  destruct (Hconf L m0 (bounded_ring_rs_protocol W T S compute_tile) m_final HLW HLS HLC Hsig
              (mgpu_protocol_ok_implies_semantic_ok brrs_rank _
                (bounded_ring_rs_protocol_ok W T S compute_tile HW HS HT))
              (bounded_ring_rs_protocol_no_async W T S compute_tile) Hdev)
    as [tr [st_fin [rem_fin [Hsteps [Hdone Hmem]]]]].
  destruct (bounded_ring_rs_correct_all_WTS W T S compute_tile m0 tr st_fin rem_fin HW HS HT Hsteps Hdone)
    as [_ Hall].
  assert (Hmod : t mod W < W) by (apply Nat.mod_upper_bound; lia).
  cbn [mp_world_size mp_buf_slots bounded_ring_rs_protocol] in Hmem.
  rewrite Hmem by (unfold brrs_buf_slots, brrs_out_slot; lia).
  apply Hall; exact Ht.
Qed.

(** ** Part 2: Tier-2 <-> Tier-3 [ByteMemory] Refinement Bridge *)

(** Pairwise disjoint owned byte intervals [[base g, base g + len g)) across [W] GPUs. *)
Definition gpu_byte_intervals_disjoint (W : nat) (base len : nat -> Z) : Prop :=
  (forall g, g < W -> (0 <= base g /\ 0 < len g)%Z) /\
  (forall g1 g2, g1 < W -> g2 < W -> g1 <> g2 ->
     (base g1 + len g1 <= base g2 \/ base g2 + len g2 <= base g1)%Z).

(** Byte offset of symmetric slot [(g, off)] inside GPU [g]'s owned byte interval. *)
Definition slot_byte_offset (w : storage_width) (base : nat -> Z) (g off : nat) : Z :=
  (base g + Z.of_nat off * Z.of_nat (storage_bytes w))%Z.

(** Abstraction relation between [Z]-indexed [ByteMemory] cells and [CollectiveSyncModel]'s
    [nat]-indexed symmetric slot memory [cmem]. *)
Definition byte_cells_refines_coarse (bo : byte_order) (w : storage_width)
    (W B : nat) (base : nat -> Z) (cells : Z -> option Z) (cmem : nat -> nat) : Prop :=
  forall g off, g < W -> off < B ->
    exists bs,
      read_bytes cells (slot_byte_offset w base g off) (storage_bytes w) = Returned bs /\
      decode_integer bo bs = Z.of_nat (cmem (sym_addr B g off)).

(** Tier-2 byte-level realization of a framed [CLocalPhase] write list on GPU [g]. *)
Fixpoint apply_byte_local_writes (bo : byte_order) (w : storage_width) (base : nat -> Z)
    (g : nat) (out_view : nat -> nat) (writes : list nat) (cells : Z -> option Z)
    : Z -> option Z :=
  match writes with
  | [] => cells
  | off :: rest =>
      apply_byte_local_writes bo w base g out_view rest
        (write_bytes cells (slot_byte_offset w base g off)
           (encode_integer bo w (Z.of_nat (out_view off))))
  end.

Lemma storage_bytes_pos : forall w, 1 <= storage_bytes w.
Proof.
  intros []; cbn; lia.
Qed.

Lemma decode_encode_nat : forall bo w v,
  (Z.of_nat v < byte_capacity (storage_bytes w))%Z ->
  decode_integer bo (encode_integer bo w (Z.of_nat v)) = Z.of_nat v.
Proof.
  intros [|] w v Hv; unfold decode_integer, encode_integer;
    try rewrite rev_involutive; apply decode_encode_little; lia.
Qed.

(** Theorem 2a (Tier-2 Byte-Level Framing):
    Applying GPU [g]'s local phase writes modifies ZERO bytes outside GPU [g]'s owned
    interval [[base g, base g + B * storage_bytes w)), and in particular leaves EVERY
    other GPU [g' <> g]'s disjoint owned interval untouched byte-for-byte. *)
Theorem local_phase_byte_framing : forall bo w B base g out_view writes cells addr,
  Forall (fun o => o < B) writes ->
  ((addr < base g)%Z \/ (base g + Z.of_nat B * Z.of_nat (storage_bytes w) <= addr)%Z) ->
  apply_byte_local_writes bo w base g out_view writes cells addr = cells addr.
Proof.
  intros bo w B base g out_view writes.
  induction writes as [|o rest IH]; intros cells addr Hwf Hout; cbn [apply_byte_local_writes]; [reflexivity |].
  inversion Hwf as [|? ? Ho Hrest]; subst.
  rewrite IH by assumption.
  apply write_bytes_frame.
  rewrite encode_integer_length.
  unfold slot_byte_offset.
  pose proof (storage_bytes_pos w).
  destruct Hout as [Hlo | Hhi]; [left | right]; nia.
Qed.

Lemma local_phase_byte_other_slot : forall bo w B base g out_view writes cells off,
  Forall (fun o => o < B) writes ->
  off < B -> ~ In off writes ->
  read_bytes (apply_byte_local_writes bo w base g out_view writes cells)
             (slot_byte_offset w base g off) (storage_bytes w) =
  read_bytes cells (slot_byte_offset w base g off) (storage_bytes w).
Proof.
  intros bo w B base g out_view writes.
  induction writes as [|o rest IH]; intros cells off Hwf Hoff Hnin; cbn [apply_byte_local_writes]; [reflexivity |].
  inversion Hwf as [|? ? Ho Hrest]; subst.
  rewrite IH; [| exact Hrest | exact Hoff | intro Hin; apply Hnin; right; exact Hin].
  apply read_bytes_write_disjoint.
  rewrite encode_integer_length. unfold slot_byte_offset.
  pose proof (storage_bytes_pos w).
  assert (Hne : off <> o) by (intro Heq; apply Hnin; left; congruence).
  destruct (Nat.lt_trichotomy off o) as [Hlt | [Heq | Hgt]]; [left | contradiction | right]; nia.
Qed.

Lemma local_phase_byte_in_nodup : forall bo w B base g out_view writes cells off,
  Forall (fun o => o < B) writes ->
  NoDup writes ->
  In off writes ->
  read_bytes (apply_byte_local_writes bo w base g out_view writes cells)
             (slot_byte_offset w base g off) (storage_bytes w) =
  Returned (encode_integer bo w (Z.of_nat (out_view off))).
Proof.
  intros bo w B base g out_view writes.
  induction writes as [|o rest IH]; intros cells off Hwf Hnd Hin; [inversion Hin |].
  inversion Hwf as [|? ? Ho Hrest]; subst.
  inversion Hnd as [|? ? Hnin Hndr]; subst.
  cbn [apply_byte_local_writes].
  destruct Hin as [-> | Hin].
  - rewrite (local_phase_byte_other_slot bo w B base g out_view rest) by assumption.
    rewrite <- (encode_integer_length bo w (Z.of_nat (out_view off))).
    apply read_bytes_write_same. apply encode_integer_valid.
  - apply IH; assumption.
Qed.

(** Theorem 2b (Tier-2 <-> Tier-3 [CLocalPhase] Slice Refinement):
    If Tier-2 byte cells refine coarse state [st] over pairwise-disjoint owned byte
    intervals [[base g, base g + B * storage_bytes w)), then GPU [g]'s byte-level
    local phase update [apply_byte_local_writes] refines the Tier-3 [CLocalPhase] step
    on EVERY slot [(g', off)] across ALL GPUs [g' < W]. *)
Theorem local_phase_byte_slice_refines :
  forall bo w W B base cells st g reads writes stage is_async,
    gpu_byte_intervals_disjoint W base (fun _ => (Z.of_nat B * Z.of_nat (storage_bytes w))%Z) ->
    byte_cells_refines_coarse bo w W B base cells (cs_mem st) ->
    g < W -> cs_exited st g = false ->
    Forall (fun o => o < B) reads ->
    Forall (fun o => o < B) writes ->
    NoDup writes ->
    let local_view := fun o => if existsb (Nat.eqb o) reads
                               then cs_mem st (sym_addr B g o) else 0 in
    let out_view := stage local_view in
    (forall o, In o writes -> (Z.of_nat (out_view o) < byte_capacity (storage_bytes w))%Z) ->
    let cells' := apply_byte_local_writes bo w base g out_view writes cells in
    let st' := mk_coarse_state
                 (apply_local_writes B g out_view writes (cs_mem st))
                 (cs_sig st) (cs_sig_scope st) (cs_acq st) (cs_exited st) (cs_fault st) in
    coarse_step W B st g (CLocalPhase reads writes stage is_async) st' /\
    byte_cells_refines_coarse bo w W B base cells' (cs_mem st').
Proof.
  intros bo w W B base cells st g reads writes stage is_async
         [Hpos Hdisj] Href Hg Hex Hrd Hwr Hnd local_view out_view Hfit cells' st'.
  split.
  - apply CStepLocalPhase; assumption.
  - intros g' off Hg' Hoff. cbn [cs_mem st'].
    destruct (Nat.eqb_spec g' g) as [-> | Hneq].
    + destruct (in_dec Nat.eq_dec off writes) as [Hin | Hnin].
      * exists (encode_integer bo w (Z.of_nat (out_view off))). split.
        -- apply (local_phase_byte_in_nodup bo w B base g out_view writes cells off Hwr Hnd Hin).
        -- rewrite apply_local_writes_in_nodup by assumption.
           apply decode_encode_nat. apply Hfit. exact Hin.
      * rewrite apply_local_writes_notin by assumption.
        destruct (Href g off Hg Hoff) as [bs [Hread Hdec]].
        exists bs. split; [| exact Hdec].
        unfold cells'. rewrite (local_phase_byte_other_slot bo w B base g out_view writes) by assumption. exact Hread.
    + rewrite apply_local_writes_other_gpu by assumption.
      destruct (Href g' off Hg' Hoff) as [bs [Hread Hdec]].
      exists bs. split; [| exact Hdec].
      unfold cells'. rewrite <- Hread.
      apply read_bytes_extensional. intros addr Haddr.
      apply (local_phase_byte_framing bo w B base g out_view writes cells addr Hwr).
      unfold slot_byte_offset in Haddr.
      pose proof (storage_bytes_pos w).
      destruct (Hdisj g' g Hg' Hg Hneq) as [Hle1 | Hle2]; [left | right]; nia.
Qed.

(** Theorem 2c (End-to-End Composition: Tier-2 [ByteMemory] Local Stage + Tier-3 Collective):
    Composes a Tier-2 [byte_memory] allocation update (using [replace_allocation] and
    [with_cells]) refining a [CLocalPhase] step with ANY downstream Tier-3 collective
    execution [cprog_steps] (preserving framing of every other allocation [other <> aid]
    and refining the initial state of the collective trace). *)
Theorem tier2_local_stage_composes_with_tier3_collective :
  forall bo w W B base (bm : byte_memory) aid a st0 rem0 g reads writes stage is_async
         rest_g tr st_fin rem_fin,
    bm aid = Some a ->
    gpu_byte_intervals_disjoint W base (fun _ => (Z.of_nat B * Z.of_nat (storage_bytes w))%Z) ->
    byte_cells_refines_coarse bo w W B base (allocation_cells a) (cs_mem st0) ->
    g < W -> cs_exited st0 g = false ->
    rem0 g = CLocalPhase reads writes stage is_async :: rest_g ->
    Forall (fun o => o < B) reads ->
    Forall (fun o => o < B) writes ->
    NoDup writes ->
    let local_view := fun o => if existsb (Nat.eqb o) reads
                               then cs_mem st0 (sym_addr B g o) else 0 in
    let out_view := stage local_view in
    (forall o, In o writes -> (Z.of_nat (out_view o) < byte_capacity (storage_bytes w))%Z) ->
    let cells1 := apply_byte_local_writes bo w base g out_view writes (allocation_cells a) in
    let bm1 := replace_allocation bm aid (with_cells a cells1) in
    let st1 := mk_coarse_state
                 (apply_local_writes B g out_view writes (cs_mem st0))
                 (cs_sig st0) (cs_sig_scope st0) (cs_acq st0) (cs_exited st0) (cs_fault st0) in
    cprog_steps W B (st1, rem_upd rem0 g rest_g) tr (st_fin, rem_fin) ->
    (forall other, other <> aid -> bm1 other = bm other) /\
    bm1 aid = Some (with_cells a cells1) /\
    byte_cells_refines_coarse bo w W B base cells1 (cs_mem st1) /\
    cprog_steps W B (st0, rem0) ((g, CLocalPhase reads writes stage is_async) :: tr) (st_fin, rem_fin).
Proof.
  intros bo w W B base bm aid a st0 rem0 g reads writes stage is_async
         rest_g tr st_fin rem_fin Haid Hdisj Href Hg Hex Hrg Hrd Hwr Hnd
         local_view out_view Hfit cells1 bm1 st1 Htail.
  destruct (local_phase_byte_slice_refines bo w W B base (allocation_cells a) st0 g reads writes
              stage is_async Hdisj Href Hg Hex Hrd Hwr Hnd Hfit) as [Hstep Href1].
  repeat split.
  - intros other Hneq. unfold bm1. apply replace_allocation_other. exact Hneq.
  - unfold bm1. apply replace_allocation_same.
  - exact Href1.
  - eapply CPStepsCons; [| exact Htail].
    eapply CProgStep; [exact Hg | exact Hrg | exact Hstep].
Qed.
