(** * Verified Symbolic NVLink P2P Push Ring AllGather Protocol (ALL [W >= 2])

    Standalone Layer 1 collective protocol built on [MultiGpuProtocolChecker]
    exercising [CRemoteWrite] (NVLink P2P / NVSHMEM push) and [ps_push_drf_ra]:
    - Buffer slots [W] per GPU (one slot per shard [0 .. W - 1]), 1 sync channel.
    - Phase 0: each GPU [g] writes its own shard [g] via
      [CLocalPhase [] [g] (fun _ _ => shard g) false], settles ([SettleGrid]),
      and releases channel [0] epoch [1].
    - Rounds [step = 0 .. W - 2]: GPU [g] pushes slot [src := (g + W - step) mod W]
      to [next := (g + 1) mod W] at [dst := src] via [CRemoteWrite next src src],
      settles ([SettleGrid]), releases channel [0] epoch [step + 2], and acquires
      [prev := (g + W - 1) mod W] channel [0] epoch [step + 2].
    - Exit tail: [CGpuSettle SettleGrid 0 (W + 1)], [CSysRelease ScopeSys 0 (W + 1)],
      [CSysAcquire ScopeSys prev 0 (W + 1)], [CExit].

    Proves (zero custom axioms, zero [Admitted]):
    - [ring_allgather_protocol_ok] & [ring_allgather_protocol_no_async]
    - [ring_allgather_deadlock_free] & [ring_allgather_terminates]
    - [ring_allgather_correct_all_W] (every GPU [g < W] ends with [shard c] in slot [c]
      for ALL [c < W], across ALL interleavings, ALL [W >= 2])
    - [ring_allgather_a100_device_refines_spec] (end-to-end under A100 generic [.sys] clause). *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Analyses.collective Require Import MultiGpuProtocolChecker.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Modular Ring Arithmetic Helpers *)

Definition ring_next (W g : nat) : nat := (g + 1) mod W.
Definition ring_prev (W g : nat) : nat := (g + W - 1) mod W.
Definition ring_src (W g step : nat) : nat := (g + W - step) mod W.

Lemma ring_next_lt : forall W g, 2 <= W -> ring_next W g < W.
Proof. intros W g HW. unfold ring_next. apply Nat.mod_upper_bound; lia. Qed.

Lemma ring_prev_lt : forall W g, 2 <= W -> ring_prev W g < W.
Proof. intros W g HW. unfold ring_prev. apply Nat.mod_upper_bound; lia. Qed.

Lemma ring_src_lt : forall W g step, 2 <= W -> ring_src W g step < W.
Proof. intros W g step HW. unfold ring_src. apply Nat.mod_upper_bound; lia. Qed.

Lemma ring_next_eq : forall W g,
  2 <= W -> g < W ->
  ring_next W g = if g + 1 <? W then g + 1 else 0.
Proof.
  intros W g HW Hg. unfold ring_next.
  destruct (Nat.ltb_spec (g + 1) W).
  - apply Nat.mod_small; lia.
  - replace (g + 1) with W by lia. apply Nat.Div0.mod_same.
Qed.

Lemma ring_prev_eq : forall W g,
  2 <= W -> g < W ->
  ring_prev W g = if g =? 0 then W - 1 else g - 1.
Proof.
  intros W g HW Hg. unfold ring_prev.
  destruct (Nat.eqb_spec g 0) as [-> | Hnz].
  - replace (0 + W - 1) with (W - 1) by lia. apply Nat.mod_small; lia.
  - replace (g + W - 1) with ((g - 1) + 1 * W) by lia.
    rewrite Nat.Div0.mod_add. apply Nat.mod_small; lia.
Qed.

Lemma ring_next_neq_self : forall W g,
  2 <= W -> g < W -> ring_next W g <> g.
Proof.
  intros W g HW Hg. rewrite ring_next_eq by assumption.
  destruct (Nat.ltb_spec (g + 1) W); lia.
Qed.

Lemma ring_prev_next : forall W g,
  2 <= W -> g < W -> ring_prev W (ring_next W g) = g.
Proof.
  intros W g HW Hg.
  rewrite ring_next_eq by assumption.
  destruct (Nat.ltb_spec (g + 1) W).
  - rewrite ring_prev_eq by lia. destruct (Nat.eqb_spec (g + 1) 0); lia.
  - rewrite ring_prev_eq by lia. cbn [Nat.eqb]. lia.
Qed.

Lemma ring_next_prev : forall W g,
  2 <= W -> g < W -> ring_next W (ring_prev W g) = g.
Proof.
  intros W g HW Hg.
  rewrite ring_prev_eq by assumption.
  destruct (Nat.eqb_spec g 0) as [-> | Hnz].
  - rewrite ring_next_eq by lia. destruct (Nat.ltb_spec (W - 1 + 1) W); lia.
  - rewrite ring_next_eq by lia. destruct (Nat.ltb_spec (g - 1 + 1) W); lia.
Qed.

Lemma ring_next_inj : forall W g1 g2,
  2 <= W -> g1 < W -> g2 < W ->
  ring_next W g1 = ring_next W g2 -> g1 = g2.
Proof.
  intros W g1 g2 HW H1 H2 Heq.
  rewrite <- (ring_prev_next W g1 HW H1), <- (ring_prev_next W g2 HW H2).
  rewrite Heq. reflexivity.
Qed.

Lemma ring_src_0 : forall W g,
  2 <= W -> g < W -> ring_src W g 0 = g.
Proof.
  intros W g HW Hg. unfold ring_src.
  replace (g + W - 0) with (g + 1 * W) by lia.
  rewrite Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity.
Qed.

Lemma ring_src_prev_step : forall W g step,
  2 <= W -> g < W -> step < W - 1 ->
  ring_src W (ring_prev W g) step = ring_src W g (S step).
Proof.
  intros W g step HW Hg Hst.
  rewrite ring_prev_eq by assumption. unfold ring_src.
  destruct (Nat.eqb_spec g 0) as [-> | Hnz].
  - replace (W - 1 + W - step) with ((W - 1 - step) + 1 * W) by lia.
    replace (0 + W - S step) with (W - 1 - step) by lia.
    rewrite Nat.Div0.mod_add. reflexivity.
  - f_equal. lia.
Qed.

Lemma ring_src_next_S : forall W g step,
  2 <= W -> g < W -> step < W - 1 ->
  ring_src W (ring_next W g) (S step) = ring_src W g step.
Proof.
  intros W g step HW Hg Hst.
  rewrite <- ring_src_prev_step by (try apply ring_next_lt; assumption).
  rewrite ring_prev_next by assumption. reflexivity.
Qed.

Lemma mod_add_small_neq : forall W a d,
  2 <= W -> a < W -> 1 <= d < W -> (a + d) mod W <> a.
Proof.
  intros W a d HW Ha Hd.
  destruct (Nat.ltb_spec (a + d) W).
  - rewrite Nat.mod_small by lia. lia.
  - replace (a + d) with ((a + d - W) + 1 * W) by lia.
    rewrite Nat.Div0.mod_add, Nat.mod_small by lia. lia.
Qed.

Lemma ring_src_next_neq : forall W g r step,
  2 <= W -> g < W -> r <= step -> step < W - 1 ->
  ring_src W (ring_next W g) r <> ring_src W g step.
Proof.
  intros W g r step HW Hg Hle Hst.
  assert (Hrel : ring_src W (ring_next W g) r = (ring_src W g step + (step - r + 1)) mod W).
  { unfold ring_src.
    rewrite Nat.Div0.add_mod_idemp_l.
    rewrite ring_next_eq by assumption.
    destruct (Nat.ltb_spec (g + 1) W).
    - f_equal. lia.
    - replace (g + W - step + (step - r + 1)) with ((0 + W - r) + 1 * W) by lia.
      rewrite Nat.Div0.mod_add. reflexivity. }
  rewrite Hrel. apply mod_add_small_neq; [exact HW | apply ring_src_lt; exact HW | lia].
Qed.

Lemma ring_src_inj : forall W g s1 s2,
  2 <= W -> g < W -> s1 < W -> s2 < W ->
  ring_src W g s1 = ring_src W g s2 -> s1 = s2.
Proof.
  intros W g s1 s2 HW Hg Hs1 Hs2 Heq.
  unfold ring_src in Heq.
  destruct (Nat.leb_spec s1 g); destruct (Nat.leb_spec s2 g).
  - replace (g + W - s1) with ((g - s1) + 1 * W) in Heq by lia.
    replace (g + W - s2) with ((g - s2) + 1 * W) in Heq by lia.
    rewrite !Nat.Div0.mod_add, !Nat.mod_small in Heq by lia. lia.
  - replace (g + W - s1) with ((g - s1) + 1 * W) in Heq by lia.
    rewrite Nat.Div0.mod_add, !Nat.mod_small in Heq by lia. lia.
  - replace (g + W - s2) with ((g - s2) + 1 * W) in Heq by lia.
    rewrite Nat.Div0.mod_add, !Nat.mod_small in Heq by lia. lia.
  - rewrite !Nat.mod_small in Heq by lia. lia.
Qed.

Lemma ring_src_surj : forall W g c,
  2 <= W -> g < W -> c < W ->
  exists k, k < W /\ ring_src W g k = c.
Proof.
  intros W g c HW Hg Hc.
  destruct (Nat.leb_spec c g).
  - exists (g - c). split; [lia |].
    unfold ring_src. replace (g + W - (g - c)) with (c + 1 * W) by lia.
    rewrite Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity.
  - exists (g + W - c). split; [lia |].
    unfold ring_src. replace (g + W - (g + W - c)) with c by lia.
    rewrite Nat.mod_small by lia. reflexivity.
Qed.

(** ** 2. Protocol Definition *)

Definition ring_init_phase (shard : nat -> nat) (g : nat) : list coarse_op :=
  [CLocalPhase [] [g] (fun _ _ => shard g) false;
   CGpuSettle SettleGrid 0 1;
   CSysRelease ScopeSys 0 1].

Definition ring_round (W g step : nat) : list coarse_op :=
  let src := ring_src W g step in
  let next := ring_next W g in
  let prev := ring_prev W g in
  [CRemoteWrite next src src;
   CGpuSettle SettleGrid 0 (step + 2);
   CSysRelease ScopeSys 0 (step + 2);
   CSysAcquire ScopeSys prev 0 (step + 2)].

Definition ring_exit_tail (W g : nat) : list coarse_op :=
  [CGpuSettle SettleGrid 0 (W + 1);
   CSysRelease ScopeSys 0 (W + 1);
   CSysAcquire ScopeSys (ring_prev W g) 0 (W + 1);
   CExit].

Definition ring_prog (W : nat) (shard : nat -> nat) (g : nat) : list coarse_op :=
  ring_init_phase shard g
  ++ concat (map (ring_round W g) (seq 0 (W - 1)))
  ++ ring_exit_tail W g.

Definition ring_allgather_protocol (W : nat) (shard : nat -> nat) : mgpu_protocol :=
  mk_mgpu_protocol W W 1 (map (ring_prog W shard) (seq 0 W)).

Definition ring_rank (_ _ ep : nat) : nat := ep - 1.

Lemma ring_mp_prog : forall W shard g,
  g < W -> mp_prog (ring_allgather_protocol W shard) g = ring_prog W shard g.
Proof.
  intros W shard g Hg. unfold mp_prog, ring_allgather_protocol; cbn.
  rewrite nth_indep with (d' := ring_prog W shard 0) by (rewrite length_map, length_seq; exact Hg).
  rewrite map_nth, seq_nth by exact Hg. reflexivity.
Qed.

(** ** 3. Static Protocol Checker Verification, Deadlock-Freedom & Termination *)

Lemma ring_has_acquire_exit : forall W shard g,
  2 <= W -> g < W ->
  has_acquire_before_exit g 0 (W + 1) (ring_prog W shard (ring_next W g)) = true.
Proof.
  intros W shard g HW Hg.
  unfold ring_prog, ring_init_phase, ring_exit_tail.
  rewrite has_acquire_before_exit_app.
  - rewrite has_acquire_before_exit_app.
    + cbn [has_acquire_before_exit scope_cross_gpu_validb].
      rewrite ring_prev_next by assumption.
      rewrite !Nat.eqb_refl, Nat.leb_refl, !Bool.orb_true_r. reflexivity.
    + apply Forall_forall. intros op Hin.
      apply in_concat in Hin as [blk [Hblk Hop]].
      apply in_map_iff in Hblk as [s [<- _]].
      unfold ring_round in Hop. cbn [In] in Hop. intuition (subst; discriminate).
  - repeat constructor; discriminate.
Qed.

Lemma ring_has_release_round : forall W shard p step,
  step < W - 1 ->
  has_release_ge_le_rank ring_rank p 0 (step + 2) (step + 1) (ring_prog W shard p) = true.
Proof.
  intros W shard p step Hst.
  unfold ring_prog. rewrite !has_release_ge_le_rank_app.
  assert (Hgen : forall start len, start <= step < start + len ->
    has_release_ge_le_rank ring_rank p 0 (step + 2) (step + 1)
      (concat (map (ring_round W p) (seq start len))) = true).
  { intros start len. revert start. induction len as [|len IH]; intros start Hrng; [lia |].
    cbn [seq map concat]. rewrite has_release_ge_le_rank_app.
    destruct (Nat.eqb_spec start step) as [-> | Hne].
    - unfold ring_round, ring_rank. cbn.
      rewrite Nat.leb_refl.
      replace (step + 2 - 1) with (step + 1) by lia.
      rewrite Nat.leb_refl. reflexivity.
    - rewrite IH by lia. apply Bool.orb_true_r. }
  rewrite Hgen by lia. rewrite Bool.orb_true_r. reflexivity.
Qed.

Lemma ring_has_release_exit : forall W shard p,
  has_release_ge_le_rank ring_rank p 0 (W + 1) W (ring_prog W shard p) = true.
Proof.
  intros W shard p. unfold ring_prog, ring_exit_tail, ring_rank.
  rewrite !has_release_ge_le_rank_app. cbn.
  rewrite Nat.leb_refl. replace (W + 1 - 1) with W by lia.
  rewrite Nat.leb_refl, !Bool.orb_true_r. reflexivity.
Qed.

Lemma ring_peer_no_touch_before_g_rel : forall W shard g step acq_next sig_g,
  2 <= W -> g < W -> step < W - 1 ->
  sig_g 0 = step + 1 ->
  peer_no_touch_before_g_rel g (ring_src W g step) acq_next sig_g
    (ring_prog W shard (ring_next W g)) = true.
Proof.
  intros W shard g step acq_next sig_g HW Hg Hst Hsig.
  unfold ring_prog.
  assert (Hseq_split : seq 0 (W - 1) = seq 0 step ++ step :: seq (S step) (W - 1 - S step)).
  { transitivity (seq 0 (step + (W - 1 - step))); [f_equal; lia |].
    rewrite seq_app, seq_split_head by lia. reflexivity. }
  rewrite Hseq_split, map_app, concat_app. cbn [map concat].
  rewrite <- !app_assoc.
  apply peer_no_touch_before_g_rel_app_no_touch.
  - unfold ring_init_phase. repeat constructor.
    cbn [op_touches_local_off existsb orb].
    pose proof (ring_src_next_neq W g 0 step HW Hg ltac:(lia) Hst) as Hne.
    rewrite ring_src_0 in Hne by (try apply ring_next_lt; assumption).
    destruct (Nat.eqb_spec (ring_src W g step) (ring_next W g)); [congruence | reflexivity].
  - apply peer_no_touch_before_g_rel_app_no_touch.
    + apply Forall_forall. intros op Hin.
      apply in_concat in Hin as [blk [Hblk Hop]].
      apply in_map_iff in Hblk as [r [<- Hr]]. apply in_seq in Hr.
      unfold ring_round in Hop. cbn [In] in Hop.
      destruct Hop as [<- | [<- | [<- | [<- | []]]]]; cbn [op_touches_local_off]; try reflexivity.
      pose proof (ring_src_next_neq W g r step HW Hg ltac:(lia) Hst) as Hne.
      destruct (Nat.eqb_spec (ring_src W (ring_next W g) r) (ring_src W g step)); [congruence | reflexivity].
    + unfold ring_round at 1. cbn [app peer_no_touch_before_g_rel op_touches_local_off scope_cross_gpu_validb].
      pose proof (ring_src_next_neq W g step step HW Hg (Nat.le_refl step) Hst) as Hne.
      destruct (Nat.eqb_spec (ring_src W (ring_next W g) step) (ring_src W g step)); [congruence |].
      rewrite ring_prev_next by assumption.
      rewrite Hsig, Nat.eqb_refl.
      destruct (Nat.ltb_spec (step + 1) (step + 2)); [reflexivity | lia].
Qed.

Lemma ring_other_gpus_no_remote_write : forall W shard g dst_off,
  2 <= W -> g < W ->
  forallb (fun q =>
    if q =? g then true
    else forallb (fun op0 => negb (op_remote_writes_target (ring_next W g) dst_off op0))
                 (mp_prog (ring_allgather_protocol W shard) q))
    (seq 0 W) = true.
Proof.
  intros W shard g dst_off HW Hg.
  apply forallb_forall. intros q Hq. apply in_seq in Hq.
  destruct (Nat.eqb_spec q g) as [-> | Hneq]; [reflexivity |].
  rewrite ring_mp_prog by lia.
  apply forallb_forall. intros op Hin.
  unfold ring_prog in Hin.
  apply in_app_or in Hin as [Hinit | Hrest].
  - unfold ring_init_phase in Hinit. cbn [In] in Hinit.
    destruct Hinit as [<- | [<- | [<- | []]]]; reflexivity.
  - apply in_app_or in Hrest as [Hrounds | Htail].
    + apply in_concat in Hrounds as [blk [Hblk Hop]].
      apply in_map_iff in Hblk as [s [<- _]].
      unfold ring_round in Hop. cbn [In] in Hop.
      destruct Hop as [<- | [<- | [<- | [<- | []]]]]; cbn [op_remote_writes_target]; try reflexivity.
      destruct (Nat.eqb_spec (ring_next W q) (ring_next W g)) as [Heq | _]; [| reflexivity].
      exfalso. apply Hneq. eapply ring_next_inj; [exact HW | lia | exact Hg | exact Heq].
    + unfold ring_exit_tail in Htail. cbn [In] in Htail.
      destruct Htail as [<- | [<- | [<- | [<- | []]]]]; reflexivity.
Qed.

Theorem ring_allgather_protocol_ok : forall W shard,
  2 <= W ->
  mgpu_protocol_ok ring_rank (ring_allgather_protocol W shard) = true.
Proof.
  intros W shard HW.
  unfold mgpu_protocol_ok.
  set (P := ring_allgather_protocol W shard).
  assert (HWp : mp_world_size P = W) by reflexivity.
  assert (HSp : mp_buf_slots P = W) by reflexivity.
  assert (HCp : mp_num_channels P = 1) by reflexivity.
  assert (Hmp : forall p, p < W -> mp_prog P p = ring_prog W shard p)
    by (intros p Hp; apply ring_mp_prog; exact Hp).
  change (mp_world_size P) with W; change (mp_buf_slots P) with W;
    change (mp_num_channels P) with 1; change (mp_progs P) with (map (ring_prog W shard) (seq 0 W)).
  rewrite length_map, length_seq, Nat.eqb_refl.
  destruct (Nat.leb_spec 1 W); [| lia].
  cbn [Nat.leb andb]. apply forallb_forall. intros g Hg. apply in_seq in Hg.
  rewrite Hmp by lia.
  unfold ring_prog, ring_init_phase, gcs_init.
  cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb forallb ring_rank].
  destruct (Nat.ltb_spec g (mp_buf_slots P)); [| rewrite HSp in *; lia].
  cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb Nat.ltb Nat.leb Nat.eqb ring_rank].
  assert (Hrounds : forall start len set0 ep rk acq,
    start + len = W - 1 ->
    ep 0 = start + 1 ->
    rk <= start + 1 ->
    exists set' ep' rk' acq',
      ep' 0 = W /\
      rk' <= W /\
      check_gpu_ops P ring_rank g (mk_gpu_check_state false set0 ep rk acq false)
        (concat (map (ring_round W g) (seq start len)) ++ ring_exit_tail W g) =
      check_gpu_ops P ring_rank g (mk_gpu_check_state false set' ep' rk' acq' false) (ring_exit_tail W g)).
  { intros start len. revert start. induction len as [|len IH]; intros start set0 ep rk acq Hsum Hep Hrk.
    - exists set0, ep, rk, acq. split; [lia | split; [lia | reflexivity]].
    - cbn [seq map concat]. rewrite <- app_assoc. unfold ring_round at 1.
      cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
           scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb ring_rank].
      destruct (Nat.ltb_spec (ring_next W g) (mp_world_size P)); [| rewrite HWp in *; pose proof (ring_next_lt W g HW); lia].
      destruct (Nat.ltb_spec (ring_src W g start) (mp_buf_slots P)); [| rewrite HSp in *; pose proof (ring_src_lt W g start HW); lia].
      destruct (Nat.eqb_spec (ring_next W g) g) as [Heq_self | _]; [exfalso; exact (ring_next_neq_self W g HW ltac:(lia) Heq_self) |].
      rewrite Hmp by (apply ring_next_lt; exact HW).
      rewrite ring_peer_no_touch_before_g_rel by (assumption || lia).
      rewrite HWp.
      assert (Hwaw : forallb (fun q =>
        if q =? g then true
        else forallb (fun op0 => negb (op_remote_writes_target (ring_next W g) (ring_src W g start) op0))
                     (mp_prog P q)) (seq 0 W) = true)
        by (apply ring_other_gpus_no_remote_write; lia).
      rewrite Hwaw.
      assert (Hmix : forallb (fun q =>
        if q =? g then true
        else peer_no_remote_read_before_g_rel g (ring_next W g) (ring_src W g start) (acq q) ep (mp_prog P q))
        (seq 0 W) = true).
      { apply forallb_forall. intros q Hq. apply in_seq in Hq.
        destruct (Nat.eqb_spec q g); [reflexivity |].
        rewrite Hmp by lia. apply peer_no_remote_read_before_g_rel_no_reads.
        unfold ring_prog, ring_init_phase, ring_exit_tail.
        repeat (apply Forall_app; split); try repeat constructor.
        apply Forall_forall. intros op Hin.
        apply in_concat in Hin as [blk [Hblk Hop]].
        apply in_map_iff in Hblk as [st0 [<- _]].
        unfold ring_round in Hop. cbn [In] in Hop. intuition (subst op; reflexivity). }
      rewrite Hmix.
      assert (Hbr : existsb (fun '(ch, e) => has_acquire_before_exit g ch e (ring_prog W shard (ring_next W g)))
                      (suffix_releases
                        (CGpuSettle SettleGrid 0 (start + 2) :: CSysRelease ScopeSys 0 (start + 2) ::
                         CSysAcquire ScopeSys (ring_prev W g) 0 (start + 2) ::
                         (concat (map (ring_round W g) (seq (S start) len)) ++ ring_exit_tail W g))) = true).
      { cbn [suffix_releases scope_cross_gpu_validb existsb].
        rewrite !suffix_releases_app, !existsb_app.
        unfold ring_exit_tail. cbn [app suffix_releases scope_cross_gpu_validb existsb].
        rewrite ring_has_acquire_exit by (assumption || lia).
        rewrite !Bool.orb_true_r. reflexivity. }
      rewrite Hbr. cbn [andb].
      cbn [check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
           scope_cross_gpu_validb bool_upd1 negb andb].
      rewrite HCp, Hep.
      change (0 <? 1) with true; change (0 =? 0) with true.
      destruct (Nat.ltb_spec 0 (start + 2)); [| lia].
      destruct (Nat.ltb_spec (start + 1) (start + 2)); [| lia].
      change (ring_rank g 0 (start + 2)) with (start + 2 - 1).
      change (ring_rank (ring_prev W g) 0 (start + 2)) with (start + 2 - 1).
      replace (start + 2 - 1) with (start + 1) by lia.
      destruct (Nat.leb_spec rk (start + 1)); [| lia].
      destruct (Nat.ltb_spec (ring_prev W g) W); [| pose proof (ring_prev_lt W g HW); lia].
      rewrite Hmp by (apply ring_prev_lt; exact HW).
      rewrite (ring_has_release_round W shard (ring_prev W g) start ltac:(lia)).
      cbn [andb].
      match goal with
      | |- context[check_gpu_ops P ring_rank g (mk_gpu_check_state false ?s0 ?e0 ?r0 ?a0 false) _] =>
        destruct (IH (S start) s0 e0 r0 a0 ltac:(lia)) as [s' [ep' [rk' [acq' [Hep' [Hrk' Heq]]]]]]
      end.
      + unfold nat_upd1. cbn [Nat.eqb]. lia.
      + lia.
      + exists s', ep', rk', acq'. repeat split; [exact Hep' | exact Hrk' | exact Heq]. }
  match goal with
  | |- context[check_gpu_ops P ring_rank g (mk_gpu_check_state false ?s0 ?e0 ?r0 ?a0 false) _] =>
    destruct (Hrounds 0 (W - 1) s0 e0 r0 a0 ltac:(lia) ltac:(unfold nat_upd1; reflexivity) ltac:(unfold ring_rank; lia))
      as [s' [ep' [rk' [acq' [Hep' [Hrk' ->]]]]]]
  end.
  unfold ring_exit_tail.
  cbn [check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       scope_cross_gpu_validb bool_upd1 negb andb].
  rewrite HCp, Hep'.
  change (0 <? 1) with true; change (0 =? 0) with true.
  destruct (Nat.ltb_spec 0 (W + 1)); [| lia].
  destruct (Nat.ltb_spec W (W + 1)); [| lia].
  change (ring_rank g 0 (W + 1)) with (W + 1 - 1).
  change (ring_rank (ring_prev W g) 0 (W + 1)) with (W + 1 - 1).
  replace (W + 1 - 1) with W by lia.
  destruct (Nat.leb_spec rk' W); [| lia].
  destruct (Nat.ltb_spec (ring_prev W g) (mp_world_size P)); [| rewrite HWp in *; pose proof (ring_prev_lt W g HW); lia].
  rewrite Hmp by (apply ring_prev_lt; exact HW).
  rewrite ring_has_release_exit.
  cbn [andb check_gpu_ops gcs_exited gcs_dirty_async negb]. reflexivity.
Qed.

Theorem ring_allgather_protocol_no_async : forall W shard,
  protocol_no_async (ring_allgather_protocol W shard).
Proof.
  intros W shard g Hg. cbn in Hg. rewrite ring_mp_prog by exact Hg.
  unfold ring_prog, ring_init_phase, ring_exit_tail, ops_no_async.
  repeat (apply Forall_app; split); try (repeat constructor).
  apply Forall_forall. intros op Hin.
  apply in_concat in Hin as [blk [Hblk Hop]].
  apply in_map_iff in Hblk as [s [<- _]].
  unfold ring_round in Hop. cbn [In] in Hop.
  destruct Hop as [<- | [<- | [<- | [<- | []]]]]; exact I.
Qed.

Theorem ring_allgather_deadlock_free : forall W shard m0 tr st rem,
  2 <= W ->
  cprog_steps W W (coarse_init m0, rem_init (ring_allgather_protocol W shard)) tr (st, rem) ->
  protocol_done W rem \/
  exists g op st' rem', cprog_step W W (st, rem) (g, op) (st', rem').
Proof.
  intros W shard m0 tr st rem HW Hsteps.
  exact (mgpu_protocol_deadlock_free ring_rank (ring_allgather_protocol W shard) m0 tr st rem
           (ring_allgather_protocol_ok W shard HW) Hsteps).
Qed.

Theorem ring_allgather_terminates : forall W shard m0,
  2 <= W ->
  exists tr st_fin rem_fin,
    cprog_steps W W (coarse_init m0, rem_init (ring_allgather_protocol W shard)) tr (st_fin, rem_fin) /\
    protocol_done W rem_fin /\
    cs_fault st_fin = false.
Proof.
  intros W shard m0 HW.
  exact (mgpu_protocol_terminates ring_rank (ring_allgather_protocol W shard) m0
           (ring_allgather_protocol_ok W shard HW)).
Qed.

(** ** 4. Exact Value Correctness Across ALL Interleavings (ALL [W >= 2]) *)

Inductive ring_pc : Type :=
| RInitWrite | RInitSettle | RInitRel
| RPush (step : nat) | RRoundSettle (step : nat) | RRoundRel (step : nat) | RRoundAcq (step : nat)
| RExitSettle | RExitRel | RExitAcq | RExit | RDone.

Definition ring_rounds_from (W g s_next : nat) : list coarse_op :=
  concat (map (ring_round W g) (seq s_next (W - 1 - s_next))) ++ ring_exit_tail W g.

Definition ring_rem (W : nat) (shard : nat -> nat) (g : nat) (pc : ring_pc) : list coarse_op :=
  match pc with
  | RInitWrite => ring_init_phase shard g ++ ring_rounds_from W g 0
  | RInitSettle => [CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1] ++ ring_rounds_from W g 0
  | RInitRel => [CSysRelease ScopeSys 0 1] ++ ring_rounds_from W g 0
  | RPush step => ring_rounds_from W g step
  | RRoundSettle step =>
      [CGpuSettle SettleGrid 0 (step + 2); CSysRelease ScopeSys 0 (step + 2);
       CSysAcquire ScopeSys (ring_prev W g) 0 (step + 2)] ++ ring_rounds_from W g (S step)
  | RRoundRel step =>
      [CSysRelease ScopeSys 0 (step + 2);
       CSysAcquire ScopeSys (ring_prev W g) 0 (step + 2)] ++ ring_rounds_from W g (S step)
  | RRoundAcq step =>
      [CSysAcquire ScopeSys (ring_prev W g) 0 (step + 2)] ++ ring_rounds_from W g (S step)
  | RExitSettle => ring_exit_tail W g
  | RExitRel => [CSysRelease ScopeSys 0 (W + 1); CSysAcquire ScopeSys (ring_prev W g) 0 (W + 1); CExit]
  | RExitAcq => [CSysAcquire ScopeSys (ring_prev W g) 0 (W + 1); CExit]
  | RExit => [CExit]
  | RDone => []
  end.

Definition ring_pc_wf (W : nat) (pc : ring_pc) : Prop :=
  match pc with
  | RPush s | RRoundSettle s | RRoundRel s | RRoundAcq s => s < W - 1
  | _ => True
  end.

Definition ring_init_written (pc : ring_pc) : Prop :=
  match pc with RInitWrite => False | _ => True end.

Definition ring_pushed (W : nat) (pc : ring_pc) (step : nat) : Prop :=
  match pc with
  | RInitWrite | RInitSettle | RInitRel => False
  | RPush s => step < s
  | RRoundSettle s | RRoundRel s | RRoundAcq s => step <= s
  | RExitSettle | RExitRel | RExitAcq | RExit | RDone => step < W - 1
  end.

Definition ring_released_round (W : nat) (pc : ring_pc) (step : nat) : Prop :=
  match pc with
  | RInitWrite | RInitSettle | RInitRel => False
  | RPush s | RRoundSettle s | RRoundRel s => step < s
  | RRoundAcq s => step <= s
  | RExitSettle | RExitRel | RExitAcq | RExit | RDone => step < W - 1
  end.

Definition ring_acquired_round (W : nat) (pc : ring_pc) (step : nat) : Prop :=
  match pc with
  | RInitWrite | RInitSettle | RInitRel => False
  | RPush s | RRoundSettle s | RRoundRel s | RRoundAcq s => step < s
  | RExitSettle | RExitRel | RExitAcq | RExit | RDone => step < W - 1
  end.

Lemma ring_released_implies_pushed : forall W pc s,
  ring_released_round W pc s -> ring_pushed W pc s.
Proof. intros W [] s H; cbn in *; try exact H; lia. Qed.

Definition ring_inv (W : nat) (shard : nat -> nat) (st : coarse_state)
    (pcs : nat -> ring_pc) (rem : nat -> list coarse_op) : Prop :=
  (forall g, g < W -> ring_pc_wf W (pcs g) /\ rem g = ring_rem W shard g (pcs g)) /\
  (forall g, g < W -> ring_init_written (pcs g) ->
     cs_mem st (sym_addr W g g) = shard g) /\
  (forall g s, g < W -> s < W - 1 -> ring_pushed W (pcs (ring_prev W g)) s ->
     cs_mem st (sym_addr W g (ring_src W g (S s))) = shard (ring_src W g (S s))) /\
  (forall g s, g < W -> s < W - 1 -> s + 2 <= cs_sig st g 0 ->
     ring_released_round W (pcs g) s) /\
  (forall g s, g < W -> s < W - 1 -> ring_acquired_round W (pcs g) s ->
     s + 2 <= cs_sig st (ring_prev W g) 0).

Lemma ring_inv_init : forall W shard m0,
  2 <= W ->
  ring_inv W shard (coarse_init m0) (fun _ => RInitWrite)
    (rem_init (ring_allgather_protocol W shard)).
Proof.
  intros W shard m0 HW. unfold ring_inv. split.
  - intros g Hg. split; [exact I |].
    unfold rem_init. rewrite ring_mp_prog by exact Hg.
    unfold ring_prog, ring_rem, ring_rounds_from. rewrite Nat.sub_0_r. reflexivity.
  - repeat split; intros; cbn in *; try lia; contradiction.
Qed.

Ltac split_eq_g g :=
  repeat match goal with
  | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g); try subst x
  | |- context [?x =? g] => destruct (Nat.eqb_spec x g); try subst x
  end.

Lemma ring_inv_step : forall W shard st pcs rem g op st' rem',
  2 <= W ->
  ring_inv W shard st pcs rem ->
  cprog_step W W (st, rem) (g, op) (st', rem') ->
  exists pcs', ring_inv W shard st' pcs' rem'.
Proof.
  intros W shard st pcs rem g op st' rem' HW [Hrem [Hinit [Hpush [Hrel Hacq]]]] Hstep.
  inversion Hstep as [? ? ? ? rest ? Hg Hrg Hcstep]; subst.
  destruct (Hrem g Hg) as [Hwf Hrg_eq].
  rewrite Hrg in Hrg_eq. unfold ring_inv.
  destruct (pcs g) eqn:Epc; cbn in Hwf.
  - (* RInitWrite *)
    cbn [ring_rem ring_init_phase app] in Hrg_eq.
    inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g RInitSettle).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig apply_local_writes] in *;
      split_eq_g g; cbn [ring_init_written ring_pushed ring_released_round ring_acquired_round] in *;
      try (apply Hrem; assumption); try (apply Hrel; assumption); try (apply Hacq; assumption).
    + split; [exact I | reflexivity].
    + apply mem_upd_eq.
    + rewrite mem_upd_neq by solve_sym_neq. apply Hinit; assumption.
    + contradiction.
    + rewrite mem_upd_neq.
      * apply Hpush; assumption.
      * intro Heq. apply sym_addr_injective in Heq; [| apply ring_src_lt; exact HW | exact Hg].
        destruct Heq as [-> Hs_eq].
        pose proof (ring_src_inj W g 0 (S s) HW Hg ltac:(lia) ltac:(lia)) as Hc.
        rewrite ring_src_0 in Hc by assumption. lia.
    + pose proof (Hrel g s Hg H0 H1). rewrite Epc in H2; exact H2.
    + contradiction.
  - (* RInitSettle *)
    cbn [ring_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g RInitRel).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      split_eq_g g; cbn [ring_init_written ring_pushed ring_released_round ring_acquired_round] in *;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hinit; [exact Hg | rewrite Epc; exact I]); try (apply Hinit; assumption);
      try contradiction; try (apply Hpush; assumption);
      try (pose proof (Hrel g s Hg H0 H1); rewrite Epc in H2; exact H2);
      try (apply Hrel; assumption); try (apply Hacq; assumption).
  - (* RInitRel *)
    cbn [ring_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (RPush 0)).
    split_and; intros; unfold pc_upd, rem_upd, nat_upd2 in *; cbn [cs_mem cs_sig] in *;
      split_eq_g g; cbn [Nat.eqb andb ring_init_written ring_pushed ring_released_round ring_acquired_round] in *;
      try (split; [cbn; lia | reflexivity]); try (apply Hrem; assumption);
      try (apply Hinit; [exact Hg | rewrite Epc; exact I]); try (apply Hinit; assumption);
      try lia; try (apply Hpush; assumption); try (apply Hrel; assumption);
      try (apply Hacq; assumption).
    + exfalso. pose proof (Hrel g s Hg H0 ltac:(lia)). rewrite Epc in H2; exact H2.
    + pose proof (Hacq g0 s H H0 H1) as Hle. rewrite e in Hle. lia.
  - (* RPush step *)
    cbn [ring_rem] in Hrg_eq. unfold ring_rounds_from in Hrg_eq.
    rewrite seq_split_head in Hrg_eq by exact Hwf. cbn [seq map concat] in Hrg_eq.
    rewrite <- app_assoc in Hrg_eq. fold (ring_rounds_from W g (S step)) in Hrg_eq.
    unfold ring_round in Hrg_eq. cbn [app] in Hrg_eq.
    inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    assert (Hsrc_val : cs_mem st (sym_addr W g (ring_src W g step)) = shard (ring_src W g step)).
    { destruct step as [|step0].
      - rewrite ring_src_0 by assumption. apply Hinit; [exact Hg | rewrite Epc; exact I].
      - assert (Hsig_prev : step0 + 2 <= cs_sig st (ring_prev W g) 0).
        { apply (Hacq g step0 Hg ltac:(lia)). rewrite Epc; cbn; lia. }
        assert (Hrel_prev : ring_released_round W (pcs (ring_prev W g)) step0)
          by (apply Hrel; [apply ring_prev_lt; exact HW | lia | exact Hsig_prev]).
        apply Hpush; [exact Hg | lia | apply ring_released_implies_pushed; exact Hrel_prev]. }
    exists (pc_upd pcs g (RRoundSettle step)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      split_eq_g g; try (apply Hrem; assumption); try (apply Hrel; assumption); try (apply Hacq; assumption).
    + split; [exact Hwf | reflexivity].
    + rewrite mem_upd_neq.
      * apply Hinit; [exact Hg | rewrite Epc; exact I].
      * intro Heq. apply sym_addr_injective in Heq; [| exact Hg | apply ring_src_lt; exact HW].
        destruct Heq as [Hgn _]. exact (ring_next_neq_self W g HW Hg (eq_sym Hgn)).
    + rewrite mem_upd_neq.
      * apply Hinit; assumption.
      * intro Heq. apply sym_addr_injective in Heq; [| exact H | apply ring_src_lt; exact HW].
        destruct Heq as [-> Hsrc_eq].
        pose proof (ring_src_next_neq W g 0 step HW Hg ltac:(lia) Hwf) as Hne.
        rewrite ring_src_0 in Hne by (try apply ring_next_lt; assumption). congruence.
    + assert (Hg0_eq : g0 = ring_next W g) by (rewrite <- (ring_next_prev W g0 HW H), e; reflexivity).
      subst g0.
      destruct (Nat.eqb_spec s step) as [-> | Hnes].
      * rewrite ring_src_next_S by assumption. rewrite mem_upd_eq. exact Hsrc_val.
      * rewrite mem_upd_neq.
        -- apply Hpush; [apply ring_next_lt; exact HW | exact H0 | rewrite e, Epc; cbn in *; lia].
        -- intro Heq. apply sym_addr_injective in Heq; [| apply ring_src_lt; exact HW | apply ring_src_lt; exact HW].
           destruct Heq as [_ Hs_eq].
           rewrite ring_src_next_S in Hs_eq by (assumption || lia).
           apply Hnes. eapply ring_src_inj; [exact HW | exact Hg | lia | lia | exact Hs_eq].
    + rewrite mem_upd_neq.
      * apply Hpush; assumption.
      * intro Heq. apply sym_addr_injective in Heq; [| apply ring_src_lt; exact HW | apply ring_src_lt; exact HW].
        destruct Heq as [Hg0_eq _]. subst g0.
        rewrite ring_prev_next in n by assumption. contradiction.
    + pose proof (Hrel g s Hg H0 H1) as Hr. rewrite Epc in Hr; exact Hr.
    + apply (Hacq g s Hg H0). rewrite Epc; exact H1.
  - (* RRoundSettle step *)
    cbn [ring_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (RRoundRel step)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      split_eq_g g;
      try (split; [exact Hwf | reflexivity]); try (apply Hrem; assumption);
      try (apply Hinit; [exact Hg | rewrite Epc; exact I]); try (apply Hinit; assumption);
      try (apply Hpush; [assumption | assumption | rewrite e, Epc; exact H1]);
      try (apply Hpush; assumption);
      try (pose proof (Hrel g s Hg H0 H1) as Hr; rewrite Epc in Hr; exact Hr);
      try (apply Hrel; assumption);
      try (apply (Hacq g s Hg H0); rewrite Epc; exact H1);
      try (apply Hacq; assumption).
  - (* RRoundRel step *)
    cbn [ring_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (RRoundAcq step)).
    split_and; intros; unfold pc_upd, rem_upd, nat_upd2 in *; cbn [cs_mem cs_sig] in *;
      split_eq_g g; cbn [Nat.eqb andb ring_init_written ring_pushed ring_released_round ring_acquired_round] in *;
      try (split; [exact Hwf | reflexivity]); try (apply Hrem; assumption);
      try (apply Hinit; [exact Hg | rewrite Epc; exact I]); try (apply Hinit; assumption);
      try (apply Hpush; [assumption | assumption | rewrite e, Epc; exact H1]);
      try (apply Hpush; assumption);
      try (apply Hrel; assumption);
      try (apply (Hacq g s Hg H0); rewrite Epc; exact H1);
      try (apply Hacq; assumption).
    + destruct (Nat.leb_spec s step); [lia |].
      pose proof (Hrel g s Hg H0 ltac:(lia)) as Hr. rewrite Epc in Hr; cbn in Hr; lia.
    + pose proof (Hacq g s Hg H0 ltac:(rewrite Epc; exact H1)) as Hle. rewrite e in Hle. lia.
    + pose proof (Hacq g0 s H H0 H1) as Hle. rewrite e in Hle. lia.
  - (* RRoundAcq step *)
    cbn [ring_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (if S step <? W - 1 then RPush (S step) else RExitSettle)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      split_eq_g g; try (apply Hrem; assumption); try (apply Hinit; assumption);
      try (apply Hpush; assumption); try (apply Hrel; assumption); try (apply Hacq; assumption).
    + destruct (Nat.ltb_spec (S step) (W - 1));
        [split; [exact H0 | reflexivity] |
         split; [exact I | cbn [ring_rem]; unfold ring_rounds_from; replace (W - 1 - S step) with 0 by lia; reflexivity]].
    + apply Hinit; [exact Hg | rewrite Epc; exact I].
    + apply Hpush; [exact H | exact H0 | rewrite e, Epc; cbn; destruct (Nat.ltb_spec (S step) (W - 1)); cbn in H1; lia].
    + pose proof (Hrel g s Hg H0 H1) as Hr. rewrite Epc in Hr; cbn in Hr.
      destruct (Nat.ltb_spec (S step) (W - 1)); cbn; lia.
    + destruct (Nat.eqb_spec s step) as [-> | Hnes]; [assumption |].
      apply (Hacq g s Hg H0). rewrite Epc; cbn.
      destruct (Nat.ltb_spec (S step) (W - 1)); cbn in H1; lia.
  - (* RExitSettle *)
    cbn [ring_rem ring_exit_tail app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g RExitRel).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      split_eq_g g;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hinit; [exact Hg | rewrite Epc; exact I]); try (apply Hinit; assumption);
      try (apply Hpush; [exact H | exact H0 | rewrite e, Epc; exact H1]);
      try (apply Hpush; assumption);
      try (exact H0); try (apply Hrel; assumption);
      try (apply (Hacq g s Hg H0); rewrite Epc; exact H1); try (apply Hacq; assumption).
  - (* RExitRel *)
    cbn [ring_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g RExitAcq).
    split_and; intros; unfold pc_upd, rem_upd, nat_upd2 in *; cbn [cs_mem cs_sig] in *;
      split_eq_g g; cbn [Nat.eqb andb ring_init_written ring_pushed ring_released_round ring_acquired_round] in *;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hinit; [exact Hg | rewrite Epc; exact I]); try (apply Hinit; assumption);
      try (apply Hpush; [exact H | exact H0 | rewrite e, Epc; exact H1]);
      try (apply Hpush; assumption);
      try (exact H0); try (apply Hrel; assumption);
      try (apply (Hacq g s Hg H0); rewrite Epc; exact H1);
      try (pose proof (Hacq g s Hg H0 ltac:(rewrite Epc; exact H1)) as Hle; rewrite e in Hle; lia);
      try (pose proof (Hacq g0 s H H0 H1) as Hle; rewrite e in Hle; lia); try (apply Hacq; assumption).
  - (* RExitAcq *)
    cbn [ring_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g RExit).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      split_eq_g g;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hinit; [exact Hg | rewrite Epc; exact I]); try (apply Hinit; assumption);
      try (apply Hpush; [exact H | exact H0 | rewrite e, Epc; exact H1]);
      try (apply Hpush; assumption);
      try (exact H0); try (apply Hrel; assumption);
      try (apply (Hacq g s Hg H0); rewrite Epc; exact H1); try (apply Hacq; assumption).
  - (* RExit *)
    cbn [ring_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g RDone).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      split_eq_g g; cbn [ring_init_written ring_pushed ring_released_round ring_acquired_round] in *;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hinit; [exact Hg | rewrite Epc; exact I]); try (apply Hinit; assumption);
      try (apply Hpush; [assumption | assumption | rewrite e, Epc; assumption]);
      try (apply Hpush; assumption);
      try assumption; try (apply Hrel; assumption);
      try (apply (Hacq g s Hg); [assumption | rewrite Epc; assumption]); try (apply Hacq; assumption).
  - (* RDone *)
    cbn [ring_rem] in Hrg_eq. discriminate.
Qed.

Lemma ring_done_pc : forall W shard g pc,
  ring_pc_wf W pc ->
  ring_rem W shard g pc = [] ->
  pc = RDone.
Proof.
  intros W shard g pc Hwf Hrem.
  destruct pc; cbn in Hwf, Hrem; try discriminate; [| reflexivity].
  unfold ring_rounds_from in Hrem. rewrite seq_split_head in Hrem by exact Hwf.
  cbn in Hrem. discriminate.
Qed.

Theorem ring_allgather_correct_all_W : forall W shard m0 tr st_fin rem_fin,
  2 <= W ->
  cprog_steps W W
    (coarse_init m0, rem_init (ring_allgather_protocol W shard))
    tr (st_fin, rem_fin) ->
  protocol_done W rem_fin ->
  cs_fault st_fin = false /\
  (forall g c, g < W -> c < W ->
     cs_mem st_fin (sym_addr W g c) = shard c).
Proof.
  intros W shard m0 tr st_fin rem_fin HW Hsteps Hdone.
  split.
  - eapply mgpu_protocol_fault_free; [apply ring_allgather_protocol_ok; exact HW | exact Hsteps].
  - assert (Hinv : exists pcs, ring_inv W shard st_fin pcs rem_fin).
    { eapply cprog_steps_inv with (Inv := fun s r => exists pcs, ring_inv W shard s pcs r);
        [eexists; apply ring_inv_init; exact HW
        | intros s r g op s' r' [pcs0 H0] Hs; eapply ring_inv_step; eassumption
        | exact Hsteps]. }
    destruct Hinv as [pcs [Hrem [Hinit [Hpush _]]]].
    assert (Hall_done : forall g, g < W -> pcs g = RDone).
    { intros g Hg. destruct (Hrem g Hg) as [Hwf Hrg].
      rewrite (Hdone g Hg) in Hrg. eapply ring_done_pc; [exact Hwf | symmetry; exact Hrg]. }
    intros g c Hg Hc.
    destruct (ring_src_surj W g c HW Hg Hc) as [k [Hk <-]].
    destruct k as [|s].
    + rewrite ring_src_0 by assumption.
      apply Hinit; [exact Hg | rewrite (Hall_done g Hg); exact I].
    + apply Hpush; [exact Hg | lia | rewrite (Hall_done (ring_prev W g) (ring_prev_lt W g HW)); cbn; lia].
Qed.

(** End-to-End Device Refinement Theorem for P2P Push Ring AllGather on A100:
    Composes [a100_nvlink_sync_conformance] (generic [.sys] clause ONLY — zero TMA premise!)
    + [mgpu_protocol_ok_implies_semantic_ok] (including [ps_push_drf_ra]!)
    + [ring_allgather_protocol_ok] + [ring_allgather_protocol_no_async]
    + [ring_allgather_correct_all_W]. *)
Theorem ring_allgather_a100_device_refines_spec : forall device L W shard m0 m_final,
  2 <= W ->
  ml_world_size L = W ->
  ml_buf_slots L = W ->
  ml_num_channels L = 1 ->
  multigpu_signal_contract L ->
  a100_nvlink_sync_conformance device ->
  device L m0 (ring_allgather_protocol W shard) m_final ->
  forall g c, g < W -> c < W ->
    m_final (sym_addr W g c) = shard c.
Proof.
  intros device L W shard m0 m_final HW HLW HLS HLC Hsig Hconf Hdev g c Hg Hc.
  destruct (Hconf L m0 (ring_allgather_protocol W shard) m_final HLW HLS HLC Hsig
              (mgpu_protocol_ok_implies_semantic_ok ring_rank _ (ring_allgather_protocol_ok W shard HW))
              (ring_allgather_protocol_no_async W shard) Hdev)
    as [tr [st_fin [rem_fin [Hsteps [Hdone Hmem]]]]].
  destruct (ring_allgather_correct_all_W W shard m0 tr st_fin rem_fin HW Hsteps Hdone) as [_ Hall].
  cbn [mp_world_size mp_buf_slots ring_allgather_protocol] in Hmem.
  rewrite Hmem by lia. apply Hall; assumption.
Qed.

(** ** 5. Verified 1-Sync 2-GPU Direct P2P-Push AllGather Protocol ([W = 2])

    For [W = 2], each GPU [g] copies its own shard [g] and directly pushes it to peer
    [1 - g] via [CRemoteWrite (1 - g) g g], followed by a SINGLE sync boundary
    ([CGpuSettle kind 0 1], [CSysRelease ScopeSys 0 1], [CSysAcquire ScopeSys (1 - g) 0 1],
    [CExit]) that serves simultaneously as data-ready and exit bracket! *)

Definition ring_2gpu_prog_with_settle (kind : settle_scope) (shard : nat -> nat) (g : nat)
    : list coarse_op :=
  [CLocalPhase [] [g] (fun _ _ => shard g) false;
   CRemoteWrite (1 - g) g g;
   CGpuSettle kind 0 1;
   CSysRelease ScopeSys 0 1;
   CSysAcquire ScopeSys (1 - g) 0 1;
   CExit].

Definition ring_allgather_2gpu_protocol_with_settle (kind : settle_scope) (shard : nat -> nat)
    : mgpu_protocol :=
  mk_mgpu_protocol 2 2 1
    [ring_2gpu_prog_with_settle kind shard 0; ring_2gpu_prog_with_settle kind shard 1].

Definition ring_allgather_2gpu_protocol (shard : nat -> nat) : mgpu_protocol :=
  ring_allgather_2gpu_protocol_with_settle SettleGrid shard.

Theorem ring_allgather_2gpu_protocol_with_settle_ok : forall kind shard,
  mgpu_protocol_ok ring_rank (ring_allgather_2gpu_protocol_with_settle kind shard) = true.
Proof.
  intros kind shard. reflexivity.
Qed.

Theorem ring_allgather_2gpu_protocol_ok : forall shard,
  mgpu_protocol_ok ring_rank (ring_allgather_2gpu_protocol shard) = true.
Proof.
  intro shard. reflexivity.
Qed.

Theorem ring_allgather_2gpu_with_settle_no_async : forall kind shard,
  protocol_no_async (ring_allgather_2gpu_protocol_with_settle kind shard).
Proof.
  intros kind shard g Hg. cbn in Hg.
  destruct g as [|[|g']]; try lia; cbn [mp_prog ring_allgather_2gpu_protocol_with_settle nth];
    unfold ring_2gpu_prog_with_settle, ops_no_async; repeat constructor.
Qed.

Theorem ring_allgather_2gpu_no_async : forall shard,
  protocol_no_async (ring_allgather_2gpu_protocol shard).
Proof.
  intro shard. apply ring_allgather_2gpu_with_settle_no_async.
Qed.

Inductive r2_pc : Type :=
| R2Init | R2Push | R2Settle | R2Rel | R2Acq | R2Exit | R2Done.

Definition r2_rem (kind : settle_scope) (shard : nat -> nat) (g : nat) (pc : r2_pc)
    : list coarse_op :=
  match pc with
  | R2Init => ring_2gpu_prog_with_settle kind shard g
  | R2Push => [CRemoteWrite (1 - g) g g; CGpuSettle kind 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys (1 - g) 0 1; CExit]
  | R2Settle => [CGpuSettle kind 0 1; CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys (1 - g) 0 1; CExit]
  | R2Rel => [CSysRelease ScopeSys 0 1; CSysAcquire ScopeSys (1 - g) 0 1; CExit]
  | R2Acq => [CSysAcquire ScopeSys (1 - g) 0 1; CExit]
  | R2Exit => [CExit]
  | R2Done => []
  end.

Definition r2_wrote_self (pc : r2_pc) : Prop :=
  match pc with R2Init => False | _ => True end.

Definition r2_pushed_peer (pc : r2_pc) : Prop :=
  match pc with R2Init | R2Push => False | _ => True end.

Definition r2_inv (kind : settle_scope) (shard : nat -> nat) (st : coarse_state)
    (pcs : nat -> r2_pc) (rem : nat -> list coarse_op) : Prop :=
  (forall g, g < 2 -> rem g = r2_rem kind shard g (pcs g)) /\
  (forall g, g < 2 -> r2_wrote_self (pcs g) -> cs_mem st (sym_addr 2 g g) = shard g) /\
  (forall g, g < 2 -> r2_pushed_peer (pcs g) -> cs_mem st (sym_addr 2 (1 - g) g) = shard g).

Lemma r2_inv_init : forall kind shard m0,
  r2_inv kind shard (coarse_init m0) (fun _ => R2Init)
    (rem_init (ring_allgather_2gpu_protocol_with_settle kind shard)).
Proof.
  intros kind shard m0. unfold r2_inv. split.
  - intros g Hg. destruct g as [|[|g']]; try lia; reflexivity.
  - split; intros g Hg H; contradiction.
Qed.

Lemma r2_inv_step : forall kind shard st pcs rem g op st' rem',
  r2_inv kind shard st pcs rem ->
  cprog_step 2 2 (st, rem) (g, op) (st', rem') ->
  exists pcs', r2_inv kind shard st' pcs' rem'.
Proof.
  intros kind shard st pcs rem g op st' rem' [Hrem [Hself Hpeer]] Hstep.
  inversion Hstep as [? ? ? ? rest ? Hg Hrg Hcstep]; subst.
  pose proof (Hrem g Hg) as Hrg_eq. rewrite Hrg in Hrg_eq.
  unfold r2_inv.
  destruct (pcs g) eqn:Epc.
  - (* R2Init *)
    cbn [r2_rem ring_2gpu_prog_with_settle] in Hrg_eq.
    inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g R2Push).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem apply_local_writes] in *;
      split_eq_g g; cbn [r2_wrote_self r2_pushed_peer] in *;
      try reflexivity; try (apply Hrem; assumption); try contradiction.
    + apply mem_upd_eq.
    + rewrite mem_upd_neq by solve_sym_neq. apply Hself; assumption.
    + rewrite mem_upd_neq by solve_sym_neq. apply Hpeer; assumption.
  - (* R2Push *)
    cbn [r2_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    assert (Hval : cs_mem st (sym_addr 2 g g) = shard g)
      by (apply Hself; [exact Hg | rewrite Epc; exact I]).
    exists (pc_upd pcs g R2Settle).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
      split_eq_g g; cbn [r2_wrote_self r2_pushed_peer] in *;
      try reflexivity; try (apply Hrem; assumption).
    + rewrite mem_upd_neq by (unfold sym_addr; destruct g as [|[|]]; lia). exact Hval.
    + rewrite mem_upd_neq by (unfold sym_addr; destruct g as [|[|]]; lia). apply Hself; assumption.
    + rewrite mem_upd_eq. exact Hval.
    + rewrite mem_upd_neq by (unfold sym_addr; destruct g as [|[|]]; lia). apply Hpeer; assumption.
  - (* R2Settle *)
    cbn [r2_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g R2Rel).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
      split_eq_g g; try reflexivity; try (apply Hrem; assumption);
      try (apply Hself; [exact Hg | rewrite Epc; exact I]); try (apply Hself; assumption);
      try (apply Hpeer; [exact Hg | rewrite Epc; exact I]); try (apply Hpeer; assumption).
  - (* R2Rel *)
    cbn [r2_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g R2Acq).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
      split_eq_g g; try reflexivity; try (apply Hrem; assumption);
      try (apply Hself; [exact Hg | rewrite Epc; exact I]); try (apply Hself; assumption);
      try (apply Hpeer; [exact Hg | rewrite Epc; exact I]); try (apply Hpeer; assumption).
  - (* R2Acq *)
    cbn [r2_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g R2Exit).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
      split_eq_g g; try reflexivity; try (apply Hrem; assumption);
      try (apply Hself; [exact Hg | rewrite Epc; exact I]); try (apply Hself; assumption);
      try (apply Hpeer; [exact Hg | rewrite Epc; exact I]); try (apply Hpeer; assumption).
  - (* R2Exit *)
    cbn [r2_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g R2Done).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
      split_eq_g g; try reflexivity; try (apply Hrem; assumption);
      try (apply Hself; [exact Hg | rewrite Epc; exact I]); try (apply Hself; assumption);
      try (apply Hpeer; [exact Hg | rewrite Epc; exact I]); try (apply Hpeer; assumption).
  - (* R2Done *)
    cbn [r2_rem] in Hrg_eq. discriminate.
Qed.

Theorem ring_allgather_2gpu_correct_with_settle : forall kind shard m0 tr st_fin rem_fin,
  cprog_steps 2 2
    (coarse_init m0, rem_init (ring_allgather_2gpu_protocol_with_settle kind shard))
    tr (st_fin, rem_fin) ->
  protocol_done 2 rem_fin ->
  cs_fault st_fin = false /\
  (forall g c, g < 2 -> c < 2 ->
     cs_mem st_fin (sym_addr 2 g c) = shard c).
Proof.
  intros kind shard m0 tr st_fin rem_fin Hsteps Hdone.
  split.
  - eapply mgpu_protocol_fault_free; [apply ring_allgather_2gpu_protocol_with_settle_ok | exact Hsteps].
  - assert (Hinv : exists pcs, r2_inv kind shard st_fin pcs rem_fin).
    { eapply cprog_steps_inv with (Inv := fun s r => exists pcs, r2_inv kind shard s pcs r);
        [eexists; apply r2_inv_init
        | intros s r g op s' r' [pcs0 H0] Hs; eapply r2_inv_step; eassumption
        | exact Hsteps]. }
    destruct Hinv as [pcs [Hrem [Hself Hpeer]]].
    assert (Hall_done : forall g, g < 2 -> pcs g = R2Done).
    { intros g Hg. pose proof (Hrem g Hg) as Hrg. rewrite (Hdone g Hg) in Hrg.
      destruct (pcs g); cbn in Hrg; try discriminate; reflexivity. }
    intros g c Hg Hc.
    destruct (Nat.eq_dec c g) as [-> | Hne].
    + apply Hself; [exact Hg | rewrite (Hall_done g Hg); exact I].
    + replace g with (1 - c) by lia.
      apply Hpeer; [exact Hc | rewrite (Hall_done c Hc); exact I].
Qed.

Theorem ring_allgather_2gpu_correct : forall shard m0 tr st_fin rem_fin,
  cprog_steps 2 2
    (coarse_init m0, rem_init (ring_allgather_2gpu_protocol shard))
    tr (st_fin, rem_fin) ->
  protocol_done 2 rem_fin ->
  cs_fault st_fin = false /\
  (forall g c, g < 2 -> c < 2 ->
     cs_mem st_fin (sym_addr 2 g c) = shard c).
Proof.
  intros shard m0 tr st_fin rem_fin Hsteps Hdone.
  exact (ring_allgather_2gpu_correct_with_settle SettleGrid shard m0 tr st_fin rem_fin Hsteps Hdone).
Qed.

Theorem ring_allgather_2gpu_a100_device_refines_spec : forall device L shard m0 m_final,
  ml_world_size L = 2 ->
  ml_buf_slots L = 2 ->
  ml_num_channels L = 1 ->
  multigpu_signal_contract L ->
  a100_nvlink_sync_conformance device ->
  device L m0 (ring_allgather_2gpu_protocol shard) m_final ->
  forall g c, g < 2 -> c < 2 ->
    m_final (sym_addr 2 g c) = shard c.
Proof.
  intros device L shard m0 m_final HLW HLS HLC Hsig Hconf Hdev g c Hg Hc.
  destruct (Hconf L m0 (ring_allgather_2gpu_protocol shard) m_final HLW HLS HLC Hsig
              (mgpu_protocol_ok_implies_semantic_ok ring_rank _ (ring_allgather_2gpu_protocol_ok shard))
              (ring_allgather_2gpu_no_async shard) Hdev)
    as [tr [st_fin [rem_fin [Hsteps [Hdone Hmem]]]]].
  destruct (ring_allgather_2gpu_correct shard m0 tr st_fin rem_fin Hsteps Hdone) as [_ Hall].
  cbn [mp_world_size mp_buf_slots ring_allgather_2gpu_protocol ring_allgather_2gpu_protocol_with_settle] in Hmem.
  rewrite Hmem by lia. apply Hall; assumption.
Qed.
