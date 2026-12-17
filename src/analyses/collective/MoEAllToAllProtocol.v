(** * Verified Symbolic MoE Expert-Parallel AllToAll Dispatch Protocol (ALL [W >= 1])

    Standalone Layer 1 collective protocol built on [MultiGpuProtocolChecker]
    exercising [CRemoteWrite] (NVLink P2P / NVSHMEM push) with monotonic
    prefix-sum destination offsets and zero cross-GPU WAW push races:
    - World size [W >= 1], receive capacity [S >= 1], total buffer slots [S + W] per GPU,
      [C = 1] sync channel:
        - [[0 .. S - 1]]: receive buffer where source rank [s < W] pushes its dispatched
          token slice into contiguous interval [[offsets d s, offsets d s + lens d s)) on
          destination expert rank [d < W].
        - [[S .. S + W - 1]]: local send staging buffer where rank [g] stages
          [payload g d] in slot [S + d] before pushing to expert [d].
    - Phase 0 (local staging): GPU [g] writes [payload g d] into local slot [S + d]
      for [d = 0 .. W - 1].
    - Phase 1 (P2P push dispatch): for each destination expert [d = 0 .. W - 1] and
      each slice index [k = 0 .. lens d g - 1], GPU [g] executes
      [CRemoteWrite d (S + d) (offsets d g + k)].
    - Phase 2 (settle + release + acquire + exit):
      [CGpuSettle SettleGrid 0 1], [CSysRelease ScopeSys 0 1],
      [CSysAcquire ScopeSys p 0 1] for all [p = 0 .. W - 1], [CExit].

    Proves (zero custom axioms, zero [Admitted]):
    - [moe_alltoall_disjoint_slices] (strict pairwise disjointness of destination slices
      for all [s1 <> s2], eliminating cross-GPU WAW push races)
    - [moe_alltoall_protocol_ok] & [moe_alltoall_protocol_no_async]
    - [moe_alltoall_deadlock_free] & [moe_alltoall_terminates]
    - [moe_alltoall_correct_all_W] (every destination rank [d < W] receives every source
      rank [s]'s dispatched payload across [[offsets d s, offsets d s + lens d s)) under
      ALL interleavings)
    - [moe_alltoall_a100_device_refines_spec] *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Analyses.collective Require Import MultiGpuProtocolChecker.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Monotonic Prefix-Sum Offset Specification & Pairwise Disjointness *)

Definition moe_offsets_valid (W S : nat) (offsets lens : nat -> nat -> nat) : Prop :=
  forall d s, d < W -> s < W ->
    offsets d s + lens d s <= S /\
    (Datatypes.S s < W -> offsets d s + lens d s <= offsets d (Datatypes.S s)).

Lemma moe_offsets_monotone : forall W S offsets lens d s1 s2,
  moe_offsets_valid W S offsets lens ->
  d < W -> s1 < s2 -> s2 < W ->
  offsets d s1 + lens d s1 <= offsets d s2.
Proof.
  intros W S offsets lens d s1 s2 Hval Hd Hlt Hs2.
  assert (Hgen : forall diff, s1 + diff < W -> offsets d s1 + lens d s1 <= offsets d (Datatypes.S (s1 + diff)) \/
                              Datatypes.S (s1 + diff) >= W).
  { induction diff as [|diff IH]; intros Hrng.
    - replace (s1 + 0) with s1 by lia.
      destruct (Nat.lt_ge_cases (Datatypes.S s1) W) as [Hs1' | Hge]; [| right; lia].
      left. exact (proj2 (Hval d s1 Hd ltac:(lia)) Hs1').
    - destruct (Nat.lt_ge_cases (Datatypes.S (s1 + Datatypes.S diff)) W) as [Hlt' | Hge]; [| right; lia].
      left.
      destruct (IH ltac:(lia)) as [Hprev | Hcontra]; [| lia].
      destruct (Hval d (Datatypes.S (s1 + diff)) Hd ltac:(lia)) as [_ Hstep].
      replace (Datatypes.S (s1 + Datatypes.S diff)) with (Datatypes.S (Datatypes.S (s1 + diff))) by lia.
      specialize (Hstep ltac:(lia)). lia. }
  destruct (Hgen (s2 - s1 - 1) ltac:(lia)) as [Hle | Hcontra]; [| lia].
  replace (Datatypes.S (s1 + (s2 - s1 - 1))) with s2 in Hle by lia.
  exact Hle.
Qed.

Theorem moe_alltoall_disjoint_slices : forall W S offsets lens d s1 s2 k1 k2,
  moe_offsets_valid W S offsets lens ->
  d < W -> s1 < W -> s2 < W -> s1 <> s2 ->
  k1 < lens d s1 -> k2 < lens d s2 ->
  offsets d s1 + k1 <> offsets d s2 + k2.
Proof.
  intros W S offsets lens d s1 s2 k1 k2 Hval Hd Hs1 Hs2 Hneq Hk1 Hk2.
  destruct (Nat.lt_trichotomy s1 s2) as [Hlt | [-> | Hgt]]; [| contradiction |].
  - pose proof (moe_offsets_monotone W S offsets lens d s1 s2 Hval Hd Hlt Hs2). lia.
  - pose proof (moe_offsets_monotone W S offsets lens d s2 s1 Hval Hd Hgt Hs1). lia.
Qed.

Lemma moe_offset_in_bounds : forall W S offsets lens d s k,
  moe_offsets_valid W S offsets lens ->
  d < W -> s < W -> k < lens d s ->
  offsets d s + k < S.
Proof.
  intros W S offsets lens d s k Hval Hd Hs Hk.
  destruct (Hval d s Hd Hs) as [Hle _]. lia.
Qed.

(** ** 2. Protocol Definition *)

Definition moe_stage_ops (S : nat) (payload : nat -> nat -> nat) (g : nat) (W : nat) : list coarse_op :=
  map (fun d => CWriteLocal (S + d) (payload g d) false) (seq 0 W).

Definition moe_push_dst_ops (S : nat) (offsets lens : nat -> nat -> nat) (g d : nat) : list coarse_op :=
  map (fun k => CRemoteWrite d (S + d) (offsets d g + k)) (seq 0 (lens d g)).

Definition moe_push_ops (W S : nat) (offsets lens : nat -> nat -> nat) (g : nat) : list coarse_op :=
  concat (map (moe_push_dst_ops S offsets lens g) (seq 0 W)).

Definition moe_exit_tail (W : nat) : list coarse_op :=
  [CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1]
  ++ map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W)
  ++ [CExit].

Definition moe_prog (W S : nat) (offsets lens payload : nat -> nat -> nat) (g : nat) : list coarse_op :=
  moe_stage_ops S payload g W
  ++ moe_push_ops W S offsets lens g
  ++ moe_exit_tail W.

Definition moe_alltoall_protocol (W S : nat) (offsets lens payload : nat -> nat -> nat) : mgpu_protocol :=
  mk_mgpu_protocol W (S + W) 1 (map (moe_prog W S offsets lens payload) (seq 0 W)).

Definition moe_rank (_ _ _ : nat) : nat := 0.

Lemma moe_mp_prog : forall W S offsets lens payload g,
  g < W ->
  mp_prog (moe_alltoall_protocol W S offsets lens payload) g =
  moe_prog W S offsets lens payload g.
Proof.
  intros W S offsets lens payload g Hg. unfold mp_prog, moe_alltoall_protocol; cbn.
  rewrite nth_indep with (d' := moe_prog W S offsets lens payload 0)
    by (rewrite length_map, length_seq; exact Hg).
  rewrite map_nth, seq_nth by exact Hg. reflexivity.
Qed.

(** ** 3. Static Protocol Checker Verification, No-Async, Deadlock-Freedom & Termination *)

Lemma moe_has_release_0 : forall W S offsets lens payload p,
  has_release_ge_le_rank moe_rank p 0 1 0 (moe_prog W S offsets lens payload p) = true.
Proof.
  intros W S offsets lens payload p. unfold moe_prog, moe_exit_tail.
  rewrite !has_release_ge_le_rank_app. cbn.
  rewrite !Bool.orb_true_r. reflexivity.
Qed.

Lemma moe_has_acquire_exit : forall W S offsets lens payload g p,
  g < W ->
  has_acquire_before_exit g 0 1 (moe_prog W S offsets lens payload p) = true.
Proof.
  intros W S offsets lens payload g p Hg. unfold moe_prog, moe_exit_tail.
  rewrite !has_acquire_before_exit_app.
  - cbn [has_acquire_before_exit].
    rewrite has_acquire_in_seq by lia.
    rewrite !Bool.orb_true_l, !Bool.orb_true_r. reflexivity.
  - apply Forall_map, Forall_forall; intros; discriminate.
  - repeat (constructor; [discriminate |]); constructor.
  - unfold moe_push_ops. apply Forall_forall. intros op Hin.
    apply in_concat in Hin as [blk [Hblk Hop]].
    apply in_map_iff in Hblk as [d [<- _]].
    unfold moe_push_dst_ops in Hop. apply in_map_iff in Hop as [k [<- _]].
    discriminate.
  - unfold moe_stage_ops. apply Forall_map, Forall_forall; intros; discriminate.
Qed.

Lemma moe_peer_no_touch_recv : forall W S offsets lens payload g p off acq sig,
  off < S ->
  peer_no_touch_before_g_rel g off acq sig (moe_prog W S offsets lens payload p) = true.
Proof.
  intros W S offsets lens payload g p off acq sig Hoff.
  unfold moe_prog.
  apply peer_no_touch_before_g_rel_app_no_touch.
  - unfold moe_stage_ops. apply Forall_map, Forall_forall. intros d _.
    cbn [op_touches_local_off CWriteLocal existsb].
    destruct (Nat.eqb_spec off (S + d)); [lia | reflexivity].
  - apply peer_no_touch_before_g_rel_app_no_touch.
    + unfold moe_push_ops. apply Forall_forall. intros op Hin.
      apply in_concat in Hin as [blk [Hblk Hop]].
      apply in_map_iff in Hblk as [d [<- _]].
      unfold moe_push_dst_ops in Hop. apply in_map_iff in Hop as [k [<- _]].
      cbn [op_touches_local_off]. destruct (Nat.eqb_spec (S + d) off); [lia | reflexivity].
    + unfold moe_exit_tail.
      apply peer_no_touch_before_g_rel_app_no_touch; [repeat constructor |].
      apply peer_no_touch_before_g_rel_app_no_touch;
        [apply Forall_map, Forall_forall; intros; reflexivity |].
      cbn. reflexivity.
Qed.

Lemma moe_other_gpu_no_remote_write_target : forall W S offsets lens payload g q d k,
  moe_offsets_valid W S offsets lens ->
  g < W -> q < W -> d < W -> q <> g -> k < lens d g ->
  forallb (fun op => negb (op_remote_writes_target d (offsets d g + k) op))
          (moe_prog W S offsets lens payload q) = true.
Proof.
  intros W S offsets lens payload g q d k Hval Hg Hq Hd Hneq Hk.
  apply forallb_forall. intros op Hin.
  unfold moe_prog in Hin.
  apply in_app_or in Hin as [Hst | Hrest].
  - unfold moe_stage_ops in Hst. apply in_map_iff in Hst as [d0 [<- _]]. reflexivity.
  - apply in_app_or in Hrest as [Hp | Hex].
    + unfold moe_push_ops in Hp.
      apply in_concat in Hp as [blk [Hblk Hop]].
      apply in_map_iff in Hblk as [d0 [<- Hd0]]. apply in_seq in Hd0.
      unfold moe_push_dst_ops in Hop.
      apply in_map_iff in Hop as [k0 [<- Hk0]]. apply in_seq in Hk0.
      cbn [op_remote_writes_target].
      destruct (Nat.eqb_spec d0 d) as [-> | Hne_d]; [| reflexivity].
      cbn [andb].
      destruct (Nat.eqb_spec (offsets d q + k0) (offsets d g + k)) as [Heq | _]; [| reflexivity].
      exfalso.
      eapply (moe_alltoall_disjoint_slices W S offsets lens d q g k0 k Hval Hd Hq Hg Hneq);
        try lia; exact Heq.
    + unfold moe_exit_tail in Hex.
      apply in_app_or in Hex as [H1 | H2].
      * cbn [In] in H1. intuition (subst; reflexivity).
      * apply in_app_or in H2 as [H2a | H2b].
        -- apply in_map_iff in H2a as [p [<- _]]. reflexivity.
        -- cbn [In] in H2b. intuition (subst; reflexivity).
Qed.

Lemma check_moe_stage : forall W S offsets lens payload g start len set0 ep0 rk acq rest,
  start + len <= W ->
  check_gpu_ops (moe_alltoall_protocol W S offsets lens payload) moe_rank g
    (mk_gpu_check_state false set0 ep0 rk acq false)
    (map (fun d => CWriteLocal (S + d) (payload g d) false) (seq start len) ++ rest) =
  check_gpu_ops (moe_alltoall_protocol W S offsets lens payload) moe_rank g
    (mk_gpu_check_state false (if len =? 0 then set0 else fun _ => false) ep0 rk acq false)
    rest.
Proof.
  intros W S offsets lens payload g start len. revert start.
  induction len as [|len IH]; intros start set0 ep0 rk acq rest Hle; [reflexivity |].
  cbn [seq map app CWriteLocal check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       forallb andb negb orb mp_buf_slots moe_alltoall_protocol].
  destruct (Nat.ltb_spec (S + start) (S + W)); [| lia].
  cbn [andb].
  rewrite IH by lia. destruct len; reflexivity.
Qed.

Lemma check_moe_push_dst : forall W S offsets lens payload g d start len set0 ep0 rk acq rest,
  moe_offsets_valid W S offsets lens ->
  g < W -> d < W -> start + len <= lens d g ->
  In (0, 1) (suffix_releases rest) ->
  check_gpu_ops (moe_alltoall_protocol W S offsets lens payload) moe_rank g
    (mk_gpu_check_state false set0 ep0 rk acq false)
    (map (fun k => CRemoteWrite d (S + d) (offsets d g + k)) (seq start len) ++ rest) =
  check_gpu_ops (moe_alltoall_protocol W S offsets lens payload) moe_rank g
    (mk_gpu_check_state false (if len =? 0 then set0 else fun _ => false) ep0 rk acq false)
    rest.
Proof.
  intros W S offsets lens payload g d start len. revert start.
  induction len as [|len IH]; intros start set0 ep0 rk acq rest Hval Hg Hd Hle Hrel; [reflexivity |].
  cbn [seq map app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       andb negb mp_world_size mp_buf_slots moe_alltoall_protocol].
  destruct (Nat.ltb_spec d W); [| lia].
  destruct (Nat.ltb_spec (S + d) (S + W)); [| lia].
  assert (Hoff_lt : offsets d g + start < S)
    by (apply (moe_offset_in_bounds W S offsets lens d g start Hval Hd Hg); lia).
  destruct (Nat.ltb_spec (offsets d g + start) (S + W)); [| lia].
  assert (Hpush_ok :
    (if d =? g then true
     else
       peer_no_touch_before_g_rel g (offsets d g + start) (acq d) ep0
         (mp_prog (moe_alltoall_protocol W S offsets lens payload) d) &&
       forallb (fun q =>
         if q =? g then true
         else forallb (fun op => negb (op_remote_writes_target d (offsets d g + start) op))
                      (mp_prog (moe_alltoall_protocol W S offsets lens payload) q))
         (seq 0 W)) = true).
  { destruct (Nat.eqb_spec d g) as [-> | Hneq]; [reflexivity |].
    rewrite moe_mp_prog by exact Hd.
    rewrite (moe_peer_no_touch_recv W S offsets lens payload g d (offsets d g + start) (acq d) ep0 Hoff_lt).
    cbn [andb].
    apply forallb_forall. intros q Hq. apply in_seq in Hq.
    destruct (Nat.eqb_spec q g) as [-> | Hqg]; [reflexivity |].
    rewrite moe_mp_prog by lia.
    eapply moe_other_gpu_no_remote_write_target; try lia; exact Hval. }
  rewrite Hpush_ok.
  assert (Hmix : forallb (fun q =>
    if q =? g then true
    else peer_no_remote_read_before_g_rel g d (offsets d g + start) (acq q) ep0
           (mp_prog (moe_alltoall_protocol W S offsets lens payload) q)) (seq 0 W) = true).
  { apply forallb_forall. intros q Hq. apply in_seq in Hq.
    destruct (Nat.eqb_spec q g); [reflexivity |].
    rewrite moe_mp_prog by lia. apply peer_no_remote_read_before_g_rel_no_reads.
    unfold moe_prog, moe_stage_ops, moe_push_ops, moe_exit_tail.
    repeat (apply Forall_app; split);
      try (apply Forall_map, Forall_forall; intros; reflexivity);
      try repeat constructor.
    apply Forall_forall. intros op Hin.
    apply in_concat in Hin as [blk [Hblk Hop]].
    apply in_map_iff in Hblk as [d0 [<- _]].
    unfold moe_push_dst_ops in Hop. apply in_map_iff in Hop as [k0 [<- _]]. reflexivity. }
  rewrite Hmix.
  assert (Hbr :
    existsb (fun '(ch, ep) =>
      has_acquire_before_exit g ch ep (mp_prog (moe_alltoall_protocol W S offsets lens payload) d))
      (suffix_releases (map (fun k => CRemoteWrite d (S + d) (offsets d g + k)) (seq (Datatypes.S start) len) ++ rest)) = true).
  { rewrite suffix_releases_app, existsb_app.
    apply Bool.orb_true_iff. right.
    apply existsb_exists. exists (0, 1). split; [exact Hrel |].
    rewrite moe_mp_prog by exact Hd.
    apply moe_has_acquire_exit; exact Hg. }
  rewrite Hbr. cbn [andb].
  rewrite IH by (try lia; exact Hval || exact Hrel).
  destruct len; reflexivity.
Qed.

Lemma check_moe_push_all : forall W S offsets lens payload g start len set0 ep0 rk acq rest,
  moe_offsets_valid W S offsets lens ->
  g < W -> start + len <= W ->
  In (0, 1) (suffix_releases rest) ->
  exists set',
    check_gpu_ops (moe_alltoall_protocol W S offsets lens payload) moe_rank g
      (mk_gpu_check_state false set0 ep0 rk acq false)
      (concat (map (moe_push_dst_ops S offsets lens g) (seq start len)) ++ rest) =
    check_gpu_ops (moe_alltoall_protocol W S offsets lens payload) moe_rank g
      (mk_gpu_check_state false set' ep0 rk acq false)
      rest.
Proof.
  intros W S offsets lens payload g start len. revert start.
  induction len as [|len IH]; intros start set0 ep0 rk acq rest Hval Hg Hle Hrel.
  - exists set0. reflexivity.
  - cbn [seq map concat]. rewrite <- app_assoc.
    unfold moe_push_dst_ops at 1.
    assert (Hrel' : In (0, 1) (suffix_releases
      (concat (map (moe_push_dst_ops S offsets lens g) (seq (Datatypes.S start) len)) ++ rest))).
    { rewrite suffix_releases_app. apply in_or_app. right. exact Hrel. }
    rewrite (check_moe_push_dst W S offsets lens payload g start 0 (lens start g)
               set0 ep0 rk acq _ Hval Hg ltac:(lia) ltac:(lia) Hrel').
    apply IH; lia || assumption.
Qed.

Theorem moe_alltoall_protocol_ok : forall W S offsets lens payload,
  1 <= W -> 1 <= S ->
  moe_offsets_valid W S offsets lens ->
  mgpu_protocol_ok moe_rank (moe_alltoall_protocol W S offsets lens payload) = true.
Proof.
  intros W S offsets lens payload HW HS Hval.
  unfold mgpu_protocol_ok.
  cbn [mp_world_size mp_buf_slots mp_num_channels mp_progs moe_alltoall_protocol].
  rewrite length_map, length_seq, Nat.eqb_refl.
  destruct (Nat.leb_spec 1 W); [| lia].
  destruct (Nat.leb_spec 1 (S + W)); [| lia].
  cbn [andb].
  apply forallb_forall. intros g Hg. apply in_seq in Hg.
  rewrite moe_mp_prog by lia.
  unfold moe_prog, moe_stage_ops, moe_push_ops.
  unfold gcs_init.
  rewrite (check_moe_stage W S offsets lens payload g 0 W _ _ _ _ _ ltac:(lia)).
  assert (Hrel_exit : In (0, 1) (suffix_releases (moe_exit_tail W))).
  { unfold moe_exit_tail. cbn. left. reflexivity. }
  destruct (check_moe_push_all W S offsets lens payload g 0 W
              (if W =? 0 then fun _ => true else fun _ => false)
              (fun _ => 0) 0 (fun _ _ => 0) (moe_exit_tail W)
              Hval ltac:(lia) ltac:(lia) Hrel_exit)
    as [set' Hpush].
  rewrite Hpush.
  unfold moe_exit_tail.
  cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       scope_cross_gpu_validb andb negb mp_world_size mp_buf_slots mp_num_channels
       moe_alltoall_protocol].
  unfold bool_upd1. change (moe_rank g 0 1) with 0. cbn [Nat.eqb Nat.ltb Nat.leb andb].
  destruct (check_ts_acquires (moe_alltoall_protocol W S offsets lens payload) moe_rank g 0 1 0 0 W
              (fun x => if x =? 0 then true else set' x) (nat_upd1 (fun _ => 0) 0 1) 0 (fun _ _ => 0) [CExit])
    as [rk' [acq' [_ [_ Hacq]]]].
  - cbn. lia.
  - cbn. lia.
  - lia.
  - intros p Hp. split; [reflexivity |].
    rewrite moe_mp_prog by lia. apply moe_has_release_0.
  - rewrite Hacq. reflexivity.
Qed.

Theorem moe_alltoall_protocol_no_async : forall W S offsets lens payload,
  protocol_no_async (moe_alltoall_protocol W S offsets lens payload).
Proof.
  intros W S offsets lens payload g Hg.
  cbn [mp_world_size moe_alltoall_protocol] in Hg.
  rewrite moe_mp_prog by exact Hg.
  unfold moe_prog, ops_no_async.
  apply Forall_app; split.
  - unfold moe_stage_ops. apply Forall_map, Forall_forall; intros; exact I.
  - apply Forall_app; split.
    + unfold moe_push_ops. apply Forall_forall. intros op Hin.
      apply in_concat in Hin as [blk [Hblk Hop]].
      apply in_map_iff in Hblk as [d [<- _]].
      unfold moe_push_dst_ops in Hop. apply in_map_iff in Hop as [k [<- _]].
      exact I.
    + unfold moe_exit_tail.
      apply Forall_app; split; [repeat constructor |].
      apply Forall_app; split; [apply Forall_map, Forall_forall; intros; exact I | repeat constructor].
Qed.

Theorem moe_alltoall_deadlock_free : forall W S offsets lens payload m0 tr st rem,
  1 <= W -> 1 <= S ->
  moe_offsets_valid W S offsets lens ->
  cprog_steps W (S + W)
    (coarse_init m0, rem_init (moe_alltoall_protocol W S offsets lens payload)) tr (st, rem) ->
  protocol_done W rem \/
  exists g op st' rem', cprog_step W (S + W) (st, rem) (g, op) (st', rem').
Proof.
  intros W S offsets lens payload m0 tr st rem HW HS Hval Hsteps.
  exact (mgpu_protocol_deadlock_free moe_rank (moe_alltoall_protocol W S offsets lens payload) m0 tr st rem
           (moe_alltoall_protocol_ok W S offsets lens payload HW HS Hval) Hsteps).
Qed.

Theorem moe_alltoall_terminates : forall W S offsets lens payload m0,
  1 <= W -> 1 <= S ->
  moe_offsets_valid W S offsets lens ->
  exists tr st_fin rem_fin,
    cprog_steps W (S + W)
      (coarse_init m0, rem_init (moe_alltoall_protocol W S offsets lens payload)) tr (st_fin, rem_fin) /\
    protocol_done W rem_fin /\
    cs_fault st_fin = false.
Proof.
  intros W S offsets lens payload m0 HW HS Hval.
  exact (mgpu_protocol_terminates moe_rank (moe_alltoall_protocol W S offsets lens payload) m0
           (moe_alltoall_protocol_ok W S offsets lens payload HW HS Hval)).
Qed.

(** ** 4. Functional Correctness Across ALL Interleavings (ALL [W >= 1]) *)

Inductive moe_pc : Type :=
| MStage (d : nat)
| MPush (d k : nat)
| MSettle
| MRel
| MAcq (p : nat)
| MExit
| MDone.

Definition moe_pc_wf (W : nat) (lens : nat -> nat -> nat) (g : nat) (pc : moe_pc) : Prop :=
  match pc with
  | MStage d => d < W
  | MPush d k => d < W /\ k <= lens d g
  | MAcq p => p < W
  | MSettle | MRel | MExit | MDone => True
  end.

Definition moe_push_from (W S : nat) (offsets lens : nat -> nat -> nat) (g d k : nat) : list coarse_op :=
  map (fun i => CRemoteWrite d (S + d) (offsets d g + i)) (seq k (lens d g - k))
  ++ concat (map (moe_push_dst_ops S offsets lens g) (seq (Datatypes.S d) (W - Datatypes.S d)))
  ++ moe_exit_tail W.

Definition moe_rem (W S : nat) (offsets lens payload : nat -> nat -> nat) (g : nat) (pc : moe_pc)
    : list coarse_op :=
  match pc with
  | MStage d =>
      map (fun i => CWriteLocal (S + i) (payload g i) false) (seq d (W - d))
      ++ moe_push_ops W S offsets lens g
      ++ moe_exit_tail W
  | MPush d k => moe_push_from W S offsets lens g d k
  | MSettle => moe_exit_tail W
  | MRel => CSysRelease ScopeSys 0 1 :: map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit]
  | MAcq p => map (fun q => CSysAcquire ScopeSys q 0 1) (seq p (W - p)) ++ [CExit]
  | MExit => [CExit]
  | MDone => []
  end.

Definition moe_staged (d : nat) (pc : moe_pc) : Prop :=
  match pc with
  | MStage d' => d < d'
  | MPush _ _ | MSettle | MRel | MAcq _ | MExit | MDone => True
  end.

Definition moe_pushed (d k : nat) (pc : moe_pc) : Prop :=
  match pc with
  | MStage _ => False
  | MPush d' k' => d < d' \/ (d = d' /\ k < k')
  | MSettle | MRel | MAcq _ | MExit | MDone => True
  end.

Definition moe_inv (W S : nat) (offsets lens payload : nat -> nat -> nat)
    (st : coarse_state) (pcs : nat -> moe_pc) (rem : nat -> list coarse_op) : Prop :=
  (forall g, g < W -> moe_pc_wf W lens g (pcs g) /\ rem g = moe_rem W S offsets lens payload g (pcs g)) /\
  (forall g d, g < W -> d < W -> moe_staged d (pcs g) ->
     cs_mem st (sym_addr (S + W) g (S + d)) = payload g d) /\
  (forall g d k, g < W -> d < W -> k < lens d g -> moe_pushed d k (pcs g) ->
     cs_mem st (sym_addr (S + W) d (offsets d g + k)) = payload g d).

Lemma moe_push_from_advance : forall W S offsets lens g d,
  d < W ->
  moe_push_from W S offsets lens g d (lens d g) =
  if Datatypes.S d <? W then moe_push_from W S offsets lens g (Datatypes.S d) 0
  else moe_exit_tail W.
Proof.
  intros W S offsets lens g d Hd. unfold moe_push_from.
  rewrite Nat.sub_diag. cbn [seq map app].
  destruct (Nat.ltb_spec (Datatypes.S d) W) as [Hlt | Hge].
  - rewrite seq_split_head by exact Hlt.
    cbn [map concat]. rewrite <- app_assoc.
    unfold moe_push_dst_ops at 1. rewrite Nat.sub_0_r. reflexivity.
  - replace (W - Datatypes.S d) with 0 by lia. reflexivity.
Qed.

Lemma moe_inv_init : forall W S offsets lens payload m0,
  1 <= W ->
  moe_inv W S offsets lens payload (coarse_init m0) (fun _ => MStage 0)
    (rem_init (moe_alltoall_protocol W S offsets lens payload)).
Proof.
  intros W S offsets lens payload m0 HW.
  unfold moe_inv. split_and.
  - intros g Hg. split; [cbn; lia |].
    unfold rem_init. rewrite moe_mp_prog by exact Hg.
    cbn [moe_rem]. unfold moe_prog, moe_stage_ops. rewrite Nat.sub_0_r. reflexivity.
  - intros g d Hg Hd Hst. cbn in Hst. lia.
  - intros g d k Hg Hd Hk Hp. cbn in Hp. contradiction.
Qed.

Lemma moe_find_push_step_full : forall W S offsets lens g d k op rest,
  d < W -> k <= lens d g ->
  moe_push_from W S offsets lens g d k = op :: rest ->
  (exists d' k', (d < d' \/ (d = d' /\ k <= k')) /\ d' < W /\ k' < lens d' g /\
     (forall d0 k0, (d < d0 < d' /\ k0 < lens d0 g) -> False) /\
     (d = d' -> k' = k) /\
     (d < d' -> k = lens d g /\ k' = 0) /\
     op = CRemoteWrite d' (S + d') (offsets d' g + k') /\
     rest = moe_push_from W S offsets lens g d' (Datatypes.S k')) \/
  (k = lens d g /\
   (forall d0, d < d0 < W -> lens d0 g = 0) /\
   op = CGpuSettle SettleGrid 0 1 /\
   rest = CSysRelease ScopeSys 0 1 :: map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit]).
Proof.
  intros W S offsets lens g d k op rest Hd Hk Heq.
  destruct (Nat.lt_ge_cases k (lens d g)) as [Hlt | Hge].
  - unfold moe_push_from in Heq. rewrite seq_split_head in Heq by exact Hlt.
    cbn [map app] in Heq. inversion Heq; subst op rest.
    left. exists d, k. split_and; try lia; try reflexivity.
  - assert (Hk_eq : k = lens d g) by lia. subst k.
    assert (Hgen : forall rem_d d0 op0 rest0,
      d0 + rem_d = W ->
      concat (map (moe_push_dst_ops S offsets lens g) (seq d0 rem_d)) ++ moe_exit_tail W = op0 :: rest0 ->
      (exists d', d0 <= d' /\ d' < W /\ 0 < lens d' g /\
         (forall d1, d0 <= d1 < d' -> lens d1 g = 0) /\
         op0 = CRemoteWrite d' (S + d') (offsets d' g + 0) /\
         rest0 = moe_push_from W S offsets lens g d' 1) \/
      ((forall d1, d0 <= d1 < W -> lens d1 g = 0) /\
       op0 = CGpuSettle SettleGrid 0 1 /\
       rest0 = CSysRelease ScopeSys 0 1 :: map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit])).
    { induction rem_d as [|rem_d IH]; intros d0 op0 rest0 Hsum E0.
      - right. cbn [seq map concat app] in E0. unfold moe_exit_tail in E0. cbn [app] in E0.
        inversion E0; subst. split_and; [intros; lia | reflexivity | reflexivity].
      - cbn [seq map concat] in E0. rewrite <- app_assoc in E0.
        unfold moe_push_dst_ops at 1 in E0.
        destruct (lens d0 g) as [|l0] eqn:El0.
        + cbn [seq map app] in E0.
          destruct (IH (Datatypes.S d0) op0 rest0 ltac:(lia) E0)
            as [[d' [Hd'1 [Hd'2 [Hl' [Hzero [Hop Hrest]]]]]] | [Hzero [Hop Hrest]]].
          * left. exists d'. split_and; try lia; try assumption.
            intros d1 Hd1. destruct (Nat.eqb_spec d1 d0) as [-> | Hne]; [exact El0 | apply Hzero; lia].
          * right. split_and; try assumption.
            intros d1 Hd1. destruct (Nat.eqb_spec d1 d0) as [-> | Hne]; [exact El0 | apply Hzero; lia].
        + cbn [seq map app] in E0. inversion E0; subst op0 rest0.
          left. exists d0. split_and; try lia; try reflexivity.
          unfold moe_push_from. rewrite El0.
          replace (Datatypes.S l0 - 1) with l0 by lia.
          replace (W - Datatypes.S d0) with rem_d by lia. reflexivity. }
    unfold moe_push_from in Heq. rewrite Nat.sub_diag in Heq. cbn [seq map app] in Heq.
    destruct (Hgen (W - Datatypes.S d) (Datatypes.S d) op rest ltac:(lia) Heq)
      as [[d' [Hd'1 [Hd'2 [Hl' [Hzero [Hop Hrest]]]]]] | [Hzero [Hop Hrest]]].
    + left. exists d', 0. split_and; try lia; try assumption.
      intros d0 k0 [H1 H2]. specialize (Hzero d0 ltac:(lia)). lia.
    + right. split_and; try reflexivity; try assumption.
Qed.

Lemma moe_inv_step : forall W S offsets lens payload st pcs rem g op st' rem',
  1 <= W -> 1 <= S ->
  moe_offsets_valid W S offsets lens ->
  moe_inv W S offsets lens payload st pcs rem ->
  cprog_step W (S + W) (st, rem) (g, op) (st', rem') ->
  exists pcs', moe_inv W S offsets lens payload st' pcs' rem'.
Proof.
  intros W S offsets lens payload st pcs rem g op st' rem' HW HS Hval [Hrem [Hstg Hpsh]] Hstep.
  inversion Hstep as [? ? ? ? rest ? Hg Hrg Hcstep]; subst.
  destruct (Hrem g Hg) as [Hwf Hrg_eq]. rewrite Hrg in Hrg_eq.
  unfold moe_inv.
  destruct (pcs g) eqn:Epc.
  - (* MStage d *)
    cbn [moe_pc_wf] in Hwf.
    cbn [moe_rem] in Hrg_eq. rewrite seq_split_head in Hrg_eq by exact Hwf.
    cbn [map app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (if Datatypes.S d <? W then MStage (Datatypes.S d) else MPush 0 0)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem apply_local_writes] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption).
    + destruct (Nat.ltb_spec (Datatypes.S d) W).
      * split; [cbn; lia | reflexivity].
      * split; [cbn; lia | cbn [moe_rem]; unfold moe_push_ops, moe_push_from;
          replace (W - Datatypes.S d) with 0 by lia; cbn [seq map app];
          replace (seq 0 W) with (seq 0 (W - 0)) by (f_equal; lia);
          rewrite seq_split_head by lia; cbn [map concat];
          rewrite <- app_assoc; unfold moe_push_dst_ops at 1; rewrite Nat.sub_0_r; reflexivity].
    + destruct (Nat.eqb_spec d0 d) as [-> | Hne].
      * rewrite mem_upd_eq. reflexivity.
      * rewrite mem_upd_neq by solve_sym_neq.
        apply Hstg; [exact Hg | assumption | rewrite Epc; destruct (Nat.ltb_spec (Datatypes.S d) W); cbn in *; lia].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hstg; assumption.
    + destruct (Nat.ltb_spec (Datatypes.S d) W); cbn in *; [contradiction | lia].
    + assert (Hoff_lt : offsets d0 g0 + k < S)
        by (eapply moe_offset_in_bounds; [exact Hval | assumption | assumption | assumption]).
      rewrite mem_upd_neq by solve_sym_neq. apply Hpsh; assumption.
  - (* MPush d k *)
    destruct Hwf as [Hd_lt Hk_le].
    cbn [moe_rem] in Hrg_eq.
    destruct (moe_find_push_step_full W S offsets lens g d k op rest Hd_lt Hk_le (eq_sym Hrg_eq))
      as [[d' [k' [Hord [Hd' [Hk' [Hzero [Hsame [Hadv [Hop Hrest]]]]]]]]]
         | [Hk_eq [Hzero [Hop Hrest]]]].
    + subst op rest. inversion Hcstep; subst.
      assert (Hval_src : cs_mem st (sym_addr (S + W) g (S + d')) = payload g d')
        by (apply Hstg; [exact Hg | exact Hd' | rewrite Epc; exact I]).
      assert (Hoff_lt' : offsets d' g + k' < S)
        by (eapply moe_offset_in_bounds; [exact Hval | exact Hd' | exact Hg | exact Hk']).
      exists (pc_upd pcs g (MPush d' (Datatypes.S k'))).
      split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
        repeat match goal with
        | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
        | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
        end;
        try (apply Hrem; assumption).
      * split; [cbn; lia | reflexivity].
      * rewrite mem_upd_neq by solve_sym_neq. apply Hstg; [exact Hg | assumption | rewrite Epc; exact I].
      * rewrite mem_upd_neq by solve_sym_neq. apply Hstg; assumption.
      * assert (Hoff_lt0 : offsets d0 g + k0 < S)
          by (eapply moe_offset_in_bounds; [exact Hval | assumption | exact Hg | assumption]).
        destruct (Nat.eqb_spec d0 d') as [-> | Hne_d].
        -- destruct (Nat.eqb_spec k0 k') as [-> | Hne_k].
           ++ rewrite mem_upd_eq. exact Hval_src.
           ++ rewrite mem_upd_neq by (intro Heq; apply sym_addr_injective in Heq; [destruct Heq; lia | lia | lia]).
              apply Hpsh; [exact Hg | assumption | assumption | rewrite Epc; cbn in *].
              destruct Hord as [Hlt | [-> Hle]].
              ** destruct (Hadv Hlt) as [_ Hk'0]. lia.
              ** specialize (Hsame eq_refl). lia.
        -- rewrite mem_upd_neq by solve_sym_neq.
           apply Hpsh; [exact Hg | assumption | assumption | rewrite Epc; cbn in *].
           destruct Hord as [Hlt | [-> Hle]].
           ++ destruct (Hadv Hlt) as [Hk_end Hk'0].
              destruct (Nat.lt_trichotomy d0 d) as [Hlt1 | [-> | Hgt2]].
              ** left; exact Hlt1.
              ** right; split; [reflexivity | lia].
              ** exfalso. apply (Hzero d0 k0). split; [lia | assumption].
           ++ match goal with H : d0 < d' \/ _ |- _ => destruct H as [Hlt_d | [-> _]] end;
                [left; exact Hlt_d | contradiction].
      * assert (Hoff_lt0 : offsets d0 g0 + k0 < S)
          by (eapply moe_offset_in_bounds; [exact Hval | assumption | assumption | assumption]).
        rewrite mem_upd_neq.
        -- apply Hpsh; assumption.
        -- intro Heq. apply sym_addr_injective in Heq; [| lia | lia].
           destruct Heq as [-> Hoff_eq].
           eapply (moe_alltoall_disjoint_slices W S offsets lens d' g0 g k0 k' Hval Hd');
             assumption.
    + subst op rest. inversion Hcstep; subst.
      exists (pc_upd pcs g MRel).
      split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
        repeat match goal with
        | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
        | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
        end;
        try (split; [exact I | reflexivity]); try (apply Hrem; assumption).
      * apply Hstg; [exact Hg | assumption | rewrite Epc; exact I].
      * apply Hstg; assumption.
      * apply Hpsh; [exact Hg | assumption | assumption | rewrite Epc; cbn].
        destruct (Nat.lt_trichotomy d0 d) as [Hlt1 | [-> | Hgt2]].
        -- left; exact Hlt1.
        -- right; split; [reflexivity | lia].
        -- exfalso. specialize (Hzero d0 ltac:(lia)). lia.
      * apply Hpsh; assumption.
  - (* MSettle *)
    cbn [moe_rem] in Hrg_eq. unfold moe_exit_tail in Hrg_eq. cbn [app] in Hrg_eq.
    inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g MRel).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hstg; [exact Hg | assumption | rewrite Epc; exact I]);
      try (apply Hstg; assumption);
      try (apply Hpsh; [exact Hg | assumption | assumption | rewrite Epc; exact I]);
      try (apply Hpsh; assumption).
  - (* MRel *)
    cbn [moe_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (MAcq 0)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | cbn [moe_rem]; rewrite Nat.sub_0_r; reflexivity]);
      try (apply Hrem; assumption);
      try (apply Hstg; [exact Hg | assumption | rewrite Epc; exact I]);
      try (apply Hstg; assumption);
      try (apply Hpsh; [exact Hg | assumption | assumption | rewrite Epc; exact I]);
      try (apply Hpsh; assumption).
  - (* MAcq p *)
    cbn [moe_rem] in Hrg_eq. rewrite seq_split_head in Hrg_eq by exact Hwf.
    cbn [map app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (if Datatypes.S p <? W then MAcq (Datatypes.S p) else MExit)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption);
      try (apply Hstg; [exact Hg | assumption | rewrite Epc; exact I]);
      try (apply Hstg; assumption);
      try (apply Hpsh; [exact Hg | assumption | assumption | rewrite Epc; exact I]);
      try (apply Hpsh; assumption).
    destruct (Nat.ltb_spec (Datatypes.S p) W).
    + split; [cbn; lia | reflexivity].
    + split; [exact I | replace (W - Datatypes.S p) with 0 by lia; reflexivity].
  - (* MExit *)
    cbn [moe_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g MDone).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hstg; [exact Hg | assumption | rewrite Epc; exact I]);
      try (apply Hstg; assumption);
      try (apply Hpsh; [exact Hg | assumption | assumption | rewrite Epc; exact I]);
      try (apply Hpsh; assumption).
  - (* MDone *)
    cbn [moe_rem] in Hrg_eq. discriminate.
Qed.

Theorem moe_alltoall_correct_all_W : forall W S offsets lens payload m0 tr st_fin rem_fin,
  1 <= W -> 1 <= S ->
  moe_offsets_valid W S offsets lens ->
  cprog_steps W (S + W)
    (coarse_init m0, rem_init (moe_alltoall_protocol W S offsets lens payload))
    tr (st_fin, rem_fin) ->
  protocol_done W rem_fin ->
  cs_fault st_fin = false /\
  (forall d s k, d < W -> s < W -> k < lens d s ->
     cs_mem st_fin (sym_addr (S + W) d (offsets d s + k)) = payload s d).
Proof.
  intros W S offsets lens payload m0 tr st_fin rem_fin HW HS Hval Hsteps Hdone.
  split.
  - eapply mgpu_protocol_fault_free;
      [apply moe_alltoall_protocol_ok; [exact HW | exact HS | exact Hval] | exact Hsteps].
  - assert (Hinv : exists pcs, moe_inv W S offsets lens payload st_fin pcs rem_fin).
    { eapply cprog_steps_inv with (Inv := fun s r => exists pcs, moe_inv W S offsets lens payload s pcs r);
        [eexists; apply moe_inv_init; exact HW
        | intros s r g op s' r' [pcs0 H0] Hs; eapply moe_inv_step; eassumption
        | exact Hsteps]. }
    destruct Hinv as [pcs [Hrem [_ Hpsh]]].
    intros d s k Hd Hs Hk.
    apply Hpsh; [exact Hs | exact Hd | exact Hk |].
    destruct (Hrem s Hs) as [Hwf Hrg].
    rewrite (Hdone s Hs) in Hrg.
    destruct (pcs s) eqn:Epcs; cbn in Hwf, Hrg; try discriminate; try exact I.
    + rewrite seq_split_head in Hrg by exact Hwf. cbn in Hrg. discriminate.
    + exfalso.
      assert (Hne : moe_push_from W S offsets lens s d0 k0 <> []).
      { unfold moe_push_from, moe_exit_tail. intro Hnil.
        apply app_eq_nil in Hnil as [_ Hnil].
        apply app_eq_nil in Hnil as [_ Hnil]. discriminate. }
      apply Hne. symmetry. exact Hrg.
Qed.

(** Corollary at base offset [offsets d s] whenever [1 <= lens d s]: *)
Theorem moe_alltoall_base_offset_correct : forall W S offsets lens payload m0 tr st_fin rem_fin,
  1 <= W -> 1 <= S ->
  moe_offsets_valid W S offsets lens ->
  cprog_steps W (S + W)
    (coarse_init m0, rem_init (moe_alltoall_protocol W S offsets lens payload))
    tr (st_fin, rem_fin) ->
  protocol_done W rem_fin ->
  forall d s, d < W -> s < W -> 1 <= lens d s ->
    cs_mem st_fin (sym_addr (S + W) d (offsets d s)) = payload s d.
Proof.
  intros W S offsets lens payload m0 tr st_fin rem_fin HW HS Hval Hsteps Hdone d s Hd Hs Hlen.
  destruct (moe_alltoall_correct_all_W W S offsets lens payload m0 tr st_fin rem_fin HW HS Hval Hsteps Hdone)
    as [_ Hall].
  replace (offsets d s) with (offsets d s + 0) by lia.
  apply Hall; [exact Hd | exact Hs | lia].
Qed.

(** End-to-End Device Refinement Theorem under A100 generic [.sys] clause: *)
Theorem moe_alltoall_a100_device_refines_spec : forall device L W S offsets lens payload m0 m_final,
  1 <= W -> 1 <= S ->
  moe_offsets_valid W S offsets lens ->
  ml_world_size L = W ->
  ml_buf_slots L = S + W ->
  ml_num_channels L = 1 ->
  multigpu_signal_contract L ->
  a100_nvlink_sync_conformance device ->
  device L m0 (moe_alltoall_protocol W S offsets lens payload) m_final ->
  forall d s k, d < W -> s < W -> k < lens d s ->
    m_final (sym_addr (S + W) d (offsets d s + k)) = payload s d.
Proof.
  intros device L W S offsets lens payload m0 m_final HW HS Hval HLW HLS HLC Hsig Hconf Hdev d s k Hd Hs Hk.
  destruct (Hconf L m0 (moe_alltoall_protocol W S offsets lens payload) m_final HLW HLS HLC Hsig
              (mgpu_protocol_ok_implies_semantic_ok moe_rank _
                (moe_alltoall_protocol_ok W S offsets lens payload HW HS Hval))
              (moe_alltoall_protocol_no_async W S offsets lens payload) Hdev)
    as [tr [st_fin [rem_fin [Hsteps [Hdone Hmem]]]]].
  destruct (moe_alltoall_correct_all_W W S offsets lens payload m0 tr st_fin rem_fin HW HS Hval Hsteps Hdone)
    as [_ Hall].
  assert (Hoff_lt : offsets d s + k < S)
    by (eapply moe_offset_in_bounds; eassumption).
  cbn [mp_world_size mp_buf_slots moe_alltoall_protocol] in Hmem.
  rewrite Hmem by lia. apply Hall; assumption.
Qed.
