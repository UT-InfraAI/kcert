(** * Verified Symbolic Two-Shot NVLink AllReduce Protocol (ALL [W >= 1])

    Standalone Layer 1 collective protocol built on [MultiGpuProtocolChecker]:
    - Phase 0 uses a SINGLE atomic [CLocalPhase] writing all [W] local chunks at once
      (zero per-store interleaving!), followed by [SettleGrid] + [ScopeSys] release/acquire.
    - Phase 1 reduces chunk [g] from all [W] peers into [(g, W + g)] via [CRemoteAdd].
    - Phase 2 gathers all other peers' reduced chunks [(c, W + c)] for [c <> g] via
      [CRemoteCopy], skipping the redundant self-copy so [(g, W + g)] is strictly
      read-only across all peers after epoch 2, then closes with a collective exit bracket.

    Proves (zero custom axioms, zero [Admitted]):
    - [twoshot_protocol_ok] & [twoshot_protocol_no_async]
    - [twoshot_allreduce_deadlock_free] & [twoshot_allreduce_terminates]
    - [twoshot_allreduce_correct_all_W] (exact sum across ALL interleavings, ALL [W >= 1])
    - [twoshot_a100_device_refines_allreduce] (end-to-end under A100 generic [.sys] clause). *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Analyses.collective Require Import MultiGpuProtocolChecker.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Protocol Definition *)

Definition ts_phase0 (W : nat) (val : nat -> nat -> nat) (g : nat) : list coarse_op :=
  [CLocalPhase [] (seq 0 W) (fun _ c => val g c) false;
   CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1]
  ++ map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W).

Definition ts_phase1 (W g : nat) : list coarse_op :=
  [CWriteLocal (W + g) 0 false]
  ++ map (fun p => CRemoteAdd p g (W + g) (W + g)) (seq 0 W)
  ++ [CGpuSettle SettleGrid 0 2; CSysRelease ScopeSys 0 2]
  ++ map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W).

Definition ts_phase2 (W g : nat) : list coarse_op :=
  map (fun c => CRemoteCopy c (W + c) (W + c)) (filter (fun c => negb (c =? g)) (seq 0 W))
  ++ [CGpuSettle SettleGrid 0 3; CSysRelease ScopeSys 0 3]
  ++ map (fun p => CSysAcquire ScopeSys p 0 3) (seq 0 W)
  ++ [CExit].

Definition ts_prog (W : nat) (val : nat -> nat -> nat) (g : nat) : list coarse_op :=
  ts_phase0 W val g ++ ts_phase1 W g ++ ts_phase2 W g.

Definition twoshot_allreduce_protocol (W : nat) (val : nat -> nat -> nat) : mgpu_protocol :=
  mk_mgpu_protocol W (2 * W) 1 (map (ts_prog W val) (seq 0 W)).

Definition ts_rank (_ _ ep : nat) : nat := ep - 1.

Lemma twoshot_mp_prog : forall W val g,
  g < W -> mp_prog (twoshot_allreduce_protocol W val) g = ts_prog W val g.
Proof.
  intros W val g Hg. unfold mp_prog, twoshot_allreduce_protocol; cbn.
  rewrite nth_indep with (d' := ts_prog W val 0) by (rewrite length_map, length_seq; exact Hg).
  rewrite map_nth, seq_nth by exact Hg. reflexivity.
Qed.

(** ** 2. Static Protocol Checker Verification, Deadlock-Freedom & Termination *)

Lemma twoshot_has_acquire_ep3 : forall W val g p,
  g < W -> p < W ->
  has_acquire_before_exit g 0 3 (ts_prog W val p) = true.
Proof.
  intros W val g p Hg Hp. unfold ts_prog, ts_phase0, ts_phase1, ts_phase2.
  rewrite !app_assoc.
  rewrite has_acquire_before_exit_app.
  - rewrite has_acquire_before_exit_app.
    + rewrite has_acquire_in_seq by lia. rewrite !Bool.orb_true_r. reflexivity.
    + repeat (apply Forall_app; split);
        try (apply Forall_map, Forall_forall; intros; discriminate);
        repeat constructor; discriminate.
  - repeat (apply Forall_app; split);
      try (apply Forall_map, Forall_forall; intros; discriminate);
      repeat constructor; discriminate.
Qed.

Lemma twoshot_has_release_rank : forall W val p ep,
  1 <= ep <= 3 ->
  has_release_ge_le_rank ts_rank p 0 ep (ts_rank p 0 ep) (ts_prog W val p) = true.
Proof.
  intros W val p ep Hep. unfold ts_prog, ts_phase0, ts_phase1, ts_phase2, ts_rank.
  rewrite !has_release_ge_le_rank_app.
  destruct (Nat.eq_dec ep 1) as [-> | ?]; [cbn; repeat (rewrite Bool.orb_true_r || rewrite Bool.orb_true_l); reflexivity |].
  destruct (Nat.eq_dec ep 2) as [-> | ?]; [cbn; repeat (rewrite Bool.orb_true_r || rewrite Bool.orb_true_l); reflexivity |].
  assert (ep = 3) by lia. subst. cbn. repeat (rewrite Bool.orb_true_r || rewrite Bool.orb_true_l). reflexivity.
Qed.

Lemma twoshot_peer_writes_ep1 : forall W val p off acq_p,
  off < W -> 1 <= acq_p 0 ->
  peer_writes_ordered_before off acq_p (ts_prog W val p) = true.
Proof.
  intros W val p off acq_p Hoff Hacq.
  unfold ts_prog, ts_phase0, ts_phase1, ts_phase2.
  set (l1 := [CLocalPhase [] (seq 0 W) (fun _ c => val p c) false]).
  set (l2 := [CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1] ++
             map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++
             ([CWriteLocal (W + p) 0 false] ++
              map (fun q => CRemoteAdd q p (W + p) (W + p)) (seq 0 W) ++
              [CGpuSettle SettleGrid 0 2; CSysRelease ScopeSys 0 2] ++
              map (fun q => CSysAcquire ScopeSys q 0 2) (seq 0 W)) ++
             map (fun c => CRemoteCopy c (W + c) (W + c)) (filter (fun c => negb (c =? p)) (seq 0 W)) ++
             [CGpuSettle SettleGrid 0 3; CSysRelease ScopeSys 0 3] ++
             map (fun q => CSysAcquire ScopeSys q 0 3) (seq 0 W) ++ [CExit]).
  transitivity (peer_writes_ordered_before off acq_p (l1 ++ l2));
    [f_equal; subst l1 l2; rewrite <- !app_assoc; reflexivity |].
  apply peer_writes_ordered_before_app_intro.
  - intros op _ _. subst l2. cbn [app suffix_releases scope_cross_gpu_validb existsb].
    destruct (Nat.leb_spec 1 (acq_p 0)); [reflexivity | lia].
  - subst l2. apply peer_writes_ordered_before_no_writes.
    repeat (apply Forall_app; split);
      try (apply Forall_map, Forall_forall; intros x Hx; cbn; try reflexivity;
           destruct (Nat.eqb_spec (W + p) off); try lia;
           destruct (Nat.eqb_spec (W + x) off); try lia; reflexivity);
      repeat constructor; cbn; try reflexivity;
      destruct (Nat.eqb_spec off (W + p)); [lia | reflexivity].
Qed.

Lemma twoshot_peer_writes_ep2 : forall W val p acq_p,
  p < W -> 2 <= acq_p 0 ->
  peer_writes_ordered_before (W + p) acq_p (ts_prog W val p) = true.
Proof.
  intros W val p acq_p Hp Hacq.
  unfold ts_prog, ts_phase0, ts_phase1, ts_phase2.
  set (l1 := [CLocalPhase [] (seq 0 W) (fun _ c => val p c) false;
              CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1] ++
             map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++
             [CWriteLocal (W + p) 0 false] ++
             map (fun q => CRemoteAdd q p (W + p) (W + p)) (seq 0 W)).
  set (l2 := [CGpuSettle SettleGrid 0 2; CSysRelease ScopeSys 0 2] ++
             map (fun q => CSysAcquire ScopeSys q 0 2) (seq 0 W) ++
             map (fun c => CRemoteCopy c (W + c) (W + c)) (filter (fun c => negb (c =? p)) (seq 0 W)) ++
             [CGpuSettle SettleGrid 0 3; CSysRelease ScopeSys 0 3] ++
             map (fun q => CSysAcquire ScopeSys q 0 3) (seq 0 W) ++ [CExit]).
  transitivity (peer_writes_ordered_before (W + p) acq_p (l1 ++ l2));
    [f_equal; subst l1 l2; rewrite <- !app_assoc; reflexivity |].
  apply peer_writes_ordered_before_app_intro.
  - intros op _ _. subst l2. cbn [app suffix_releases scope_cross_gpu_validb existsb].
    destruct (Nat.leb_spec 2 (acq_p 0)); [reflexivity | lia].
  - subst l2. apply peer_writes_ordered_before_no_writes.
    repeat (apply Forall_app; split);
      try (repeat constructor; fail);
      apply Forall_map, Forall_forall; intros x Hx; cbn; try reflexivity;
      apply filter_In in Hx as [_ Hne]; apply Bool.negb_true_iff in Hne;
      apply Nat.eqb_neq in Hne; destruct (Nat.eqb_spec (W + x) (W + p)); [lia | reflexivity].
Qed.

Theorem twoshot_protocol_ok : forall W val,
  1 <= W ->
  mgpu_protocol_ok ts_rank (twoshot_allreduce_protocol W val) = true.
Proof.
  intros W val HW.
  unfold mgpu_protocol_ok.
  set (P := twoshot_allreduce_protocol W val).
  assert (HWp : mp_world_size P = W) by reflexivity.
  assert (HSp : mp_buf_slots P = 2 * W) by reflexivity.
  assert (HCp : mp_num_channels P = 1) by reflexivity.
  assert (Hmp : forall p, p < W -> mp_prog P p = ts_prog W val p) by (intros p Hp; apply twoshot_mp_prog; exact Hp).
  change (mp_world_size P) with W; change (mp_buf_slots P) with (2 * W);
    change (mp_num_channels P) with 1; change (mp_progs P) with (map (ts_prog W val) (seq 0 W)).
  rewrite length_map, length_seq, Nat.eqb_refl.
  destruct (Nat.leb_spec 1 W); [| lia].
  destruct (Nat.leb_spec 1 (2 * W)); [| lia].
  cbn [Nat.leb andb]. apply forallb_forall. intros g Hg. apply in_seq in Hg.
  rewrite Hmp by lia.
  unfold ts_prog, ts_phase0, ts_phase1, ts_phase2, CWriteLocal, gcs_init.
  rewrite <- !app_assoc.
  cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb forallb ts_rank].
  rewrite forallb_lt_seq by (rewrite HSp; lia).
  cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb Nat.ltb Nat.leb Nat.eqb ts_rank].
  match goal with
  | |- context[check_gpu_ops P ts_rank g (mk_gpu_check_state false ?set0 ?ep0 ?rk0 ?acq0 false) (_ ++ ?rst)] =>
    destruct (check_ts_acquires P ts_rank g 0 1 0 0 W set0 ep0 rk0 acq0 rst
                ltac:(rewrite HWp; lia) ltac:(rewrite HCp; lia) ltac:(lia))
      as [rk1 [acq1 [Hrk1 [Hacq1 ->]]]]
  end.
  { intros p Hp. rewrite Hmp by lia. split; [reflexivity | apply twoshot_has_release_rank; lia]. }
  cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq orb negb andb forallb].
  destruct (Nat.ltb_spec (W + g) (mp_buf_slots P)); [| rewrite HSp in *; lia]. cbn [andb].
  rewrite check_ts_remote_adds.
  - cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
         scope_cross_gpu_validb bool_upd1 nat_upd1 negb andb Nat.ltb Nat.leb Nat.eqb ts_rank].
    assert (Hrk1_val : rk1 = 1) by (rewrite Hrk1; destruct W; [lia | reflexivity]). subst rk1.
    cbn [Nat.leb andb].
    match goal with
    | |- context[check_gpu_ops P ts_rank g (mk_gpu_check_state false ?set0 ?ep0 ?rk0 ?acq0 false) (_ ++ ?rst)] =>
      destruct (check_ts_acquires P ts_rank g 0 2 1 0 W set0 ep0 rk0 acq0 rst
                  ltac:(rewrite HWp; lia) ltac:(rewrite HCp; lia) ltac:(lia))
        as [rk2 [acq2 [Hrk2 [Hacq2 ->]]]]
    end.
    { intros p Hp. rewrite Hmp by lia. split; [reflexivity | apply twoshot_has_release_rank; lia]. }
    assert (Hrk2_val : rk2 = 2) by (rewrite Hrk2; destruct W; [lia | reflexivity]). subst rk2.
    rewrite check_ts_remote_copies_list.
    + cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
           scope_cross_gpu_validb bool_upd1 nat_upd1 negb andb Nat.ltb Nat.leb Nat.eqb ts_rank].
      match goal with
      | |- context[check_gpu_ops P ts_rank g (mk_gpu_check_state false ?set0 ?ep0 ?rk0 ?acq0 false) (_ ++ ?rst)] =>
        destruct (check_ts_acquires P ts_rank g 0 3 2 0 W set0 ep0 rk0 acq0 rst
                    ltac:(rewrite HWp; lia) ltac:(rewrite HCp; lia) ltac:(lia))
          as [rk3 [acq3 [_ [_ ->]]]]
      end.
      { intros p Hp. rewrite Hmp by lia. split; [reflexivity | apply twoshot_has_release_rank; lia]. }
      rewrite HCp, Hrk1_val, Hrk2_val. cbn [app check_gpu_ops gcs_exited gcs_dirty_async negb andb ts_rank Nat.leb]. reflexivity.
    + apply Forall_forall. intros c Hc. apply filter_In in Hc as [Hc _]. apply in_seq in Hc.
      repeat split; [rewrite HWp; lia | rewrite HSp; lia | | |].
      * intros _. rewrite Hmp by lia. apply twoshot_peer_writes_ep2; [lia |].
        rewrite Hacq2. destruct (Nat.leb_spec 0 c); destruct (Nat.ltb_spec c (0 + W)); cbn; lia.
      * intros q Hq _. rewrite Hmp by (rewrite HWp in *; lia).
        apply peer_push_writes_ordered_before_no_writes.
        unfold ts_prog, ts_phase0, ts_phase1, ts_phase2.
        repeat (apply Forall_app; split);
          try (apply Forall_map, Forall_forall; intros; reflexivity);
          repeat constructor.
      * cbn [app suffix_releases scope_cross_gpu_validb existsb].
        rewrite Hmp by lia. rewrite twoshot_has_acquire_ep3 by lia. reflexivity.
  - rewrite HWp; lia.
  - rewrite HSp; lia.
  - rewrite HSp; lia.
  - rewrite HSp; lia.
  - intros p Hp. split; [| split].
    + intros _. rewrite Hmp by lia. apply twoshot_peer_writes_ep1; [lia |].
      rewrite Hacq1. destruct (Nat.leb_spec 0 p); destruct (Nat.ltb_spec p (0 + W)); cbn; lia.
    + intros q Hq _. rewrite Hmp by (rewrite HWp in *; lia).
      apply peer_push_writes_ordered_before_no_writes.
      unfold ts_prog, ts_phase0, ts_phase1, ts_phase2.
      repeat (apply Forall_app; split);
        try (apply Forall_map, Forall_forall; intros; reflexivity);
        repeat constructor.
    + cbn [app suffix_releases scope_cross_gpu_validb existsb].
      rewrite !suffix_releases_app, !existsb_app.
      cbn [app suffix_releases scope_cross_gpu_validb existsb].
      rewrite Hmp by lia. rewrite twoshot_has_acquire_ep3 by lia.
      repeat (rewrite Bool.orb_true_r || rewrite Bool.orb_true_l). reflexivity.
Qed.

Theorem twoshot_protocol_no_async : forall W val,
  protocol_no_async (twoshot_allreduce_protocol W val).
Proof.
  intros W val g Hg. cbn in Hg. rewrite twoshot_mp_prog by exact Hg.
  unfold ts_prog, ts_phase0, ts_phase1, ts_phase2, ops_no_async.
  repeat (apply Forall_app; split);
    try (apply Forall_map, Forall_forall; intros; exact I);
    repeat constructor.
Qed.

Theorem twoshot_allreduce_deadlock_free : forall W val m0 tr st rem,
  1 <= W ->
  cprog_steps W (2 * W) (coarse_init m0, rem_init (twoshot_allreduce_protocol W val)) tr (st, rem) ->
  protocol_done W rem \/
  exists g op st' rem', cprog_step W (2 * W) (st, rem) (g, op) (st', rem').
Proof.
  intros W val m0 tr st rem HW Hsteps.
  exact (mgpu_protocol_deadlock_free ts_rank (twoshot_allreduce_protocol W val) m0 tr st rem
           (twoshot_protocol_ok W val HW) Hsteps).
Qed.

Theorem twoshot_allreduce_terminates : forall W val m0,
  1 <= W ->
  exists tr st_fin rem_fin,
    cprog_steps W (2 * W) (coarse_init m0, rem_init (twoshot_allreduce_protocol W val)) tr (st_fin, rem_fin) /\
    protocol_done W rem_fin /\
    cs_fault st_fin = false.
Proof.
  intros W val m0 HW.
  exact (mgpu_protocol_terminates ts_rank (twoshot_allreduce_protocol W val) m0
           (twoshot_protocol_ok W val HW)).
Qed.

(** ** 3. Exact Value Correctness Across ALL Interleavings (ALL [W >= 1]) *)

Inductive ts_pc : Type :=
| TsInit
| TsSettle1 | TsRel1 | TsAcq1 (k : nat)
| TsZeroOut | TsRedAdd (k : nat)
| TsSettle2 | TsRel2 | TsAcq2 (k : nat)
| TsGather (todo : list nat)
| TsSettle3 | TsRel3 | TsAcq3 (k : nat)
| TsExit | TsDone.

Definition ts_rem (W : nat) (val : nat -> nat -> nat) (g : nat) (pc : ts_pc) : list coarse_op :=
  match pc with
  | TsInit =>
      [CLocalPhase [] (seq 0 W) (fun _ c => val g c) false;
       CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1]
      ++ map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W)
      ++ ts_phase1 W g ++ ts_phase2 W g
  | TsSettle1 =>
      [CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1]
      ++ map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W)
      ++ ts_phase1 W g ++ ts_phase2 W g
  | TsRel1 =>
      [CSysRelease ScopeSys 0 1]
      ++ map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W)
      ++ ts_phase1 W g ++ ts_phase2 W g
  | TsAcq1 k =>
      map (fun p => CSysAcquire ScopeSys p 0 1) (seq k (W - k))
      ++ ts_phase1 W g ++ ts_phase2 W g
  | TsZeroOut => ts_phase1 W g ++ ts_phase2 W g
  | TsRedAdd k =>
      map (fun p => CRemoteAdd p g (W + g) (W + g)) (seq k (W - k))
      ++ [CGpuSettle SettleGrid 0 2; CSysRelease ScopeSys 0 2]
      ++ map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W)
      ++ ts_phase2 W g
  | TsSettle2 =>
      [CGpuSettle SettleGrid 0 2; CSysRelease ScopeSys 0 2]
      ++ map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W)
      ++ ts_phase2 W g
  | TsRel2 =>
      [CSysRelease ScopeSys 0 2]
      ++ map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W)
      ++ ts_phase2 W g
  | TsAcq2 k =>
      map (fun p => CSysAcquire ScopeSys p 0 2) (seq k (W - k))
      ++ ts_phase2 W g
  | TsGather todo =>
      map (fun c => CRemoteCopy c (W + c) (W + c)) todo
      ++ [CGpuSettle SettleGrid 0 3; CSysRelease ScopeSys 0 3]
      ++ map (fun p => CSysAcquire ScopeSys p 0 3) (seq 0 W)
      ++ [CExit]
  | TsSettle3 =>
      [CGpuSettle SettleGrid 0 3; CSysRelease ScopeSys 0 3]
      ++ map (fun p => CSysAcquire ScopeSys p 0 3) (seq 0 W)
      ++ [CExit]
  | TsRel3 =>
      [CSysRelease ScopeSys 0 3]
      ++ map (fun p => CSysAcquire ScopeSys p 0 3) (seq 0 W)
      ++ [CExit]
  | TsAcq3 k =>
      map (fun p => CSysAcquire ScopeSys p 0 3) (seq k (W - k))
      ++ [CExit]
  | TsExit => [CExit]
  | TsDone => []
  end.

Definition ts_pc_wf (W g : nat) (pc : ts_pc) : Prop :=
  match pc with
  | TsAcq1 k | TsRedAdd k | TsAcq2 k | TsAcq3 k => k < W
  | TsGather todo => Forall (fun c => c < W /\ c <> g) todo
  | _ => True
  end.

Definition ts_inputs_ready (pc : ts_pc) : Prop :=
  match pc with TsInit => False | _ => True end.
Definition ts_released1 (pc : ts_pc) : Prop :=
  match pc with TsInit | TsSettle1 | TsRel1 => False | _ => True end.
Definition ts_acquired1 (pc : ts_pc) (p : nat) : Prop :=
  match pc with TsInit | TsSettle1 | TsRel1 => False | TsAcq1 k => p < k | _ => True end.
Definition ts_reduced_ready (pc : ts_pc) : Prop :=
  match pc with TsSettle2 | TsRel2 | TsAcq2 _ | TsGather _ | TsSettle3 | TsRel3 | TsAcq3 _ | TsExit | TsDone => True | _ => False end.
Definition ts_released2 (pc : ts_pc) : Prop :=
  match pc with TsAcq2 _ | TsGather _ | TsSettle3 | TsRel3 | TsAcq3 _ | TsExit | TsDone => True | _ => False end.
Definition ts_acquired2 (pc : ts_pc) (p : nat) : Prop :=
  match pc with TsAcq2 k => p < k | TsGather _ | TsSettle3 | TsRel3 | TsAcq3 _ | TsExit | TsDone => True | _ => False end.
Definition ts_gathered_ready (pc : ts_pc) (c : nat) : Prop :=
  match pc with
  | TsGather todo => ~ In c todo
  | TsSettle3 | TsRel3 | TsAcq3 _ | TsExit | TsDone => True
  | _ => False
  end.

Definition ts_inv (W : nat) (val : nat -> nat -> nat) (st : coarse_state)
    (pcs : nat -> ts_pc) (rem : nat -> list coarse_op) : Prop :=
  (forall g, g < W -> ts_pc_wf W g (pcs g) /\ rem g = ts_rem W val g (pcs g)) /\
  (forall g c, g < W -> c < W -> ts_inputs_ready (pcs g) ->
     cs_mem st (sym_addr (2 * W) g c) = val g c) /\
  (forall g, g < W -> 1 <= cs_sig st g 0 -> ts_released1 (pcs g)) /\
  (forall g p, g < W -> p < W -> ts_acquired1 (pcs g) p -> 1 <= cs_sig st p 0) /\
  (forall g k, g < W -> pcs g = TsRedAdd k ->
     cs_mem st (sym_addr (2 * W) g (W + g)) = list_sum (map (fun p => val p g) (seq 0 k))) /\
  (forall g, g < W -> ts_reduced_ready (pcs g) ->
     cs_mem st (sym_addr (2 * W) g (W + g)) = list_sum (map (fun p => val p g) (seq 0 W))) /\
  (forall g, g < W -> 2 <= cs_sig st g 0 -> ts_released2 (pcs g)) /\
  (forall g p, g < W -> p < W -> ts_acquired2 (pcs g) p -> 2 <= cs_sig st p 0) /\
  (forall g c, g < W -> c < W -> ts_gathered_ready (pcs g) c ->
     cs_mem st (sym_addr (2 * W) g (W + c)) = list_sum (map (fun p => val p c) (seq 0 W))).

Lemma ts_inv_init : forall W val m0,
  1 <= W ->
  ts_inv W val (coarse_init m0) (fun _ => TsInit) (rem_init (twoshot_allreduce_protocol W val)).
Proof.
  intros W val m0 HW. unfold ts_inv. split.
  - intros g Hg. split; [exact I |].
    unfold rem_init. rewrite twoshot_mp_prog by exact Hg.
    unfold ts_prog, ts_phase0, ts_rem. rewrite !app_assoc. reflexivity.
  - repeat split; intros; cbn in *; try lia; try contradiction; try discriminate.
Qed.

Lemma ts_inv_step : forall W val st pcs rem g op st' rem',
  1 <= W ->
  ts_inv W val st pcs rem ->
  cprog_step W (2 * W) (st, rem) (g, op) (st', rem') ->
  exists pcs', ts_inv W val st' pcs' rem'.
Proof.
  intros W val st pcs rem g op st' rem' HW
    [Hrem [Hin [Hrel1 [Hacq1 [Hredk [Hred [Hrel2 [Hacq2 Hgath]]]]]]]] Hstep.
  inversion Hstep as [? ? ? ? rest ? H2 H3 H6]; subst.
  destruct (Hrem g H2) as [Hwf Hrg].
  rewrite H3 in Hrg. unfold ts_inv.
  destruct (pcs g) eqn:Epc; cbn in Hwf.
  - (* TsInit — SINGLE atomic [CLocalPhase] writing all [W] local slots at once! *)
    cbn [ts_rem app] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g TsSettle1).
    assert (Hws_wf : Forall (fun o => o < 2 * W) (seq 0 W))
      by (apply Forall_forall; intros o Ho; apply in_seq in Ho; lia).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; try (apply Hrem; assumption).
    + split; [exact I | reflexivity].
    + apply apply_local_writes_in_nodup; [exact Hws_wf | apply NoDup_seq | apply in_seq; lia].
    + rewrite apply_local_writes_other_gpu by (assumption || lia). apply Hin; assumption.
    + exfalso. pose proof (Hrel1 g H2 H0). rewrite Epc in H1; exact H1.
    + apply Hrel1; assumption.
    + contradiction.
    + eapply Hacq1; [.. | eassumption]; assumption.
    + discriminate.
    + rewrite apply_local_writes_other_gpu by (assumption || lia). apply Hredk; assumption.
    + contradiction.
    + rewrite apply_local_writes_other_gpu by (assumption || lia). apply Hred; assumption.
    + exfalso. pose proof (Hrel2 g H2 H0). rewrite Epc in H1; exact H1.
    + apply Hrel2; assumption.
    + contradiction.
    + eapply Hacq2; [.. | eassumption]; assumption.
    + contradiction.
    + rewrite apply_local_writes_other_gpu by (assumption || lia). apply Hgath; assumption.
  - (* TsSettle1 *)
    cbn [ts_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g TsRel1).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try (exfalso; pose proof (Hrel1 g H2 H0); rewrite Epc in H1; exact H1); try (apply Hrel1; assumption);
      try (exfalso; pose proof (Hrel2 g H2 H0); rewrite Epc in H1; exact H1); try (apply Hrel2; assumption);
      try contradiction; try discriminate;
      try (eapply Hacq1; [.. | eassumption]; assumption); try (apply Hredk; assumption);
      try (apply Hred; assumption); try (eapply Hacq2; [.. | eassumption]; assumption); try (apply Hgath; assumption).
  - (* TsRel1 *)
    cbn [ts_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g (TsAcq1 0)).
    split_and; intros; unfold pc_upd, rem_upd, nat_upd2 in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; cbn in *;
      try (split; [lia | rewrite Nat.sub_0_r; reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try exact I; try lia; try contradiction; try discriminate;
      try (apply Hrel1; assumption); try (eapply Hacq1; [.. | eassumption]; assumption);
      try (pose proof (Hacq1 g0 g H H0 H1); lia); try (apply Hredk; assumption); try (apply Hred; assumption);
      try (exfalso; pose proof (Hrel2 g H2 ltac:(lia)); rewrite Epc in H1; exact H1);
      try (apply Hrel2; assumption); try (eapply Hacq2; [.. | eassumption]; assumption);
      try (pose proof (Hacq2 g0 g H H0 H1); lia); try (apply Hgath; assumption).
  - (* TsAcq1 k *)
    cbn [ts_rem] in Hrg. rewrite seq_split_head in Hrg by exact Hwf. cbn [map app] in Hrg.
    inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g (if S k <? W then TsAcq1 (S k) else TsZeroOut)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption); try (apply Hin; [assumption | assumption | rewrite Epc; exact I]);
      try (apply Hin; assumption); try (apply Hrel1; assumption);
      try (eapply Hacq1; [.. | eassumption]; assumption); try (apply Hredk; assumption);
      try (apply Hred; assumption); try (apply Hrel2; assumption);
      try (eapply Hacq2; [.. | eassumption]; assumption); try (apply Hgath; assumption).
    + destruct (Nat.ltb_spec (S k) W); [split; [cbn; lia | reflexivity] | split; [exact I | replace (W - S k) with 0 by lia; reflexivity]].
    + destruct (Nat.ltb_spec (S k) W); exact I.
    + destruct (Nat.eqb_spec p k) as [-> | ?]; [assumption |].
      apply (Hacq1 g p H H0). rewrite Epc; cbn. destruct (Nat.ltb_spec (S k) W); cbn in *; lia.
    + destruct (Nat.ltb_spec (S k) W); discriminate.
    + destruct (Nat.ltb_spec (S k) W); cbn in *; contradiction.
    + exfalso. pose proof (Hrel2 g H2 H0). rewrite Epc in H1; exact H1.
    + destruct (Nat.ltb_spec (S k) W); cbn in *; contradiction.
    + destruct (Nat.ltb_spec (S k) W); cbn in *; contradiction.
  - (* TsZeroOut *)
    cbn [ts_rem] in Hrg. unfold ts_phase1, CWriteLocal in Hrg. cbn [app] in Hrg.
    inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g (TsRedAdd 0)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig apply_local_writes] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | cbn [ts_rem]; rewrite Nat.sub_0_r, <- !app_assoc; reflexivity]);
      cbn in *; try (apply Hrem; assumption);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hin; [assumption | assumption | rewrite Epc; exact I]);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hin; assumption);
      try exact I; try contradiction; try (apply Hrel1; assumption);
      try (apply (Hacq1 g p H H0); rewrite Epc; exact I); try (eapply Hacq1; [.. | eassumption]; assumption);
      try (inversion H0; subst; apply mem_upd_eq);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hredk; assumption);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hred; assumption);
      try (exfalso; pose proof (Hrel2 g H2 H0); rewrite Epc in H1; exact H1);
      try (apply Hrel2; assumption); try (eapply Hacq2; [.. | eassumption]; assumption);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hgath; assumption).
  - (* TsRedAdd k *)
    cbn [ts_rem] in Hrg. rewrite seq_split_head in Hrg by exact Hwf. cbn [map app] in Hrg.
    inversion Hrg; subst op rest. inversion H6; subst.
    assert (Hk_sig : 1 <= cs_sig st k 0) by (apply (Hacq1 g k H2 Hwf); rewrite Epc; exact I).
    assert (Hk_val : cs_mem st (sym_addr (2 * W) k g) = val k g).
    { apply Hin; [exact Hwf | exact H2 | pose proof (Hrel1 k Hwf Hk_sig); destruct (pcs k); cbn in *; try contradiction; exact I]. }
    assert (Hg_acc : cs_mem st (sym_addr (2 * W) g (W + g)) = list_sum (map (fun p => val p g) (seq 0 k)))
      by (apply Hredk; [exact H2 | exact Epc]).
    exists (pc_upd pcs g (if S k <? W then TsRedAdd (S k) else TsSettle2)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; try (apply Hrem; assumption).
    + destruct (Nat.ltb_spec (S k) W); [split; [cbn; lia | reflexivity] | split; [exact I | replace (W - S k) with 0 by lia; reflexivity]].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hin; [assumption | assumption | rewrite Epc; exact I].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hin; assumption.
    + destruct (Nat.ltb_spec (S k) W); exact I.
    + apply Hrel1; assumption.
    + apply (Hacq1 g p H H0). rewrite Epc; exact I.
    + eapply Hacq1; [.. | eassumption]; assumption.
    + destruct (Nat.ltb_spec (S k) W); [inversion H0; subst | discriminate].
      rewrite mem_upd_eq, Hg_acc, Hk_val, list_sum_map_seq_S. reflexivity.
    + rewrite mem_upd_neq by solve_sym_neq. apply Hredk; assumption.
    + destruct (Nat.ltb_spec (S k) W); [cbn in *; contradiction |].
      assert (W = S k) by lia. subst W. rewrite mem_upd_eq, Hg_acc, Hk_val, list_sum_map_seq_S. reflexivity.
    + rewrite mem_upd_neq by solve_sym_neq. apply Hred; assumption.
    + exfalso. pose proof (Hrel2 g H2 H0). rewrite Epc in H1; exact H1.
    + apply Hrel2; assumption.
    + destruct (Nat.ltb_spec (S k) W); cbn in *; contradiction.
    + eapply Hacq2; [.. | eassumption]; assumption.
    + destruct (Nat.ltb_spec (S k) W); cbn in *; contradiction.
    + rewrite mem_upd_neq by solve_sym_neq. apply Hgath; assumption.
  - (* TsSettle2 *)
    cbn [ts_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g TsRel2).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try exact I; try contradiction; try discriminate;
      try (apply Hrel1; assumption); try (apply (Hacq1 g p H H0); rewrite Epc; exact I);
      try (eapply Hacq1; [.. | eassumption]; assumption); try (apply Hredk; assumption);
      try (apply Hred; [exact H2 | rewrite Epc; exact I]); try (apply Hred; assumption);
      try (exfalso; pose proof (Hrel2 g H2 H0); rewrite Epc in H1; exact H1); try (apply Hrel2; assumption);
      try (eapply Hacq2; [.. | eassumption]; assumption); try (apply Hgath; assumption).
  - (* TsRel2 *)
    cbn [ts_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g (TsAcq2 0)).
    split_and; intros; unfold pc_upd, rem_upd, nat_upd2 in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; cbn in *;
      try (split; [lia | rewrite Nat.sub_0_r; reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try exact I; try lia; try contradiction; try discriminate;
      try (apply Hrel1; assumption); try (apply (Hacq1 g p H H0); rewrite Epc; exact I);
      try (pose proof (Hacq1 g0 g H H0 H1); lia); try (eapply Hacq1; [.. | eassumption]; assumption);
      try (apply Hredk; assumption); try (apply Hred; [exact H2 | rewrite Epc; exact I]);
      try (apply Hred; assumption); try (apply Hrel2; assumption);
      try (eapply Hacq2; [.. | eassumption]; assumption);
      try (pose proof (Hacq2 g0 g H H0 H1); lia); try (apply Hgath; assumption).
  - (* TsAcq2 k *)
    cbn [ts_rem] in Hrg. rewrite seq_split_head in Hrg by exact Hwf. cbn [map app] in Hrg.
    inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g (if S k <? W then TsAcq2 (S k) else TsGather (filter (fun c => negb (c =? g)) (seq 0 W)))).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption); try (apply Hin; [assumption | assumption | rewrite Epc; exact I]);
      try (apply Hin; assumption); try (destruct (Nat.ltb_spec (S k) W); exact I);
      try (apply Hrel1; assumption); try (apply (Hacq1 g p H H0); rewrite Epc; exact I);
      try (eapply Hacq1; [.. | eassumption]; assumption); try (destruct (Nat.ltb_spec (S k) W); discriminate);
      try (apply Hredk; assumption); try (apply Hred; [exact H2 | rewrite Epc; exact I]);
      try (apply Hred; assumption); try (apply Hrel2; assumption);
      try (eapply Hacq2; [.. | eassumption]; assumption); try (apply Hgath; assumption).
    + destruct (Nat.ltb_spec (S k) W); [split; [cbn; lia | reflexivity] |].
      split; [cbn; apply Forall_forall; intros c Hc; apply filter_In in Hc as [Hs Hne];
              apply in_seq in Hs; apply Bool.negb_true_iff in Hne; apply Nat.eqb_neq in Hne; lia
             | replace (W - S k) with 0 by lia; reflexivity].
    + destruct (Nat.eqb_spec p k) as [-> | ?]; [assumption |].
      apply (Hacq2 g p H H0). rewrite Epc; cbn. destruct (Nat.ltb_spec (S k) W); cbn in *; lia.
    + destruct (Nat.ltb_spec (S k) W); [cbn in *; contradiction |].
      cbn [ts_gathered_ready] in *.
      assert (Hc_eq : c = g).
      { destruct (Nat.eq_dec c g); [assumption | exfalso; apply H1, filter_In; split;
          [apply in_seq; lia | apply Bool.negb_true_iff, Nat.eqb_neq; exact n]]. }
      subst c. apply Hred; [exact H2 | rewrite Epc; exact I].
  - (* TsGather todo *)
    destruct todo as [|c0 rest_todo].
    + cbn [ts_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
      exists (pc_upd pcs g TsRel3).
      split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
        repeat match goal with
        | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
        | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
        end;
        try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
        try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
        try exact I; try discriminate; try (apply Hrel1; assumption);
        try (eapply Hacq1; [exact H2 | assumption | rewrite Epc; exact I]);
        try (eapply Hacq1; [.. | eassumption]; assumption); try (apply Hredk; assumption);
        try (apply Hred; [exact H2 | rewrite Epc; exact I]); try (apply Hred; assumption);
        try (apply Hrel2; assumption);
        try (eapply Hacq2; [exact H2 | assumption | rewrite Epc; exact I]);
        try (eapply Hacq2; [.. | eassumption]; assumption);
        try (apply Hgath; [exact H2 | assumption | rewrite Epc; cbn; auto]); try (apply Hgath; assumption).
    + inversion Hwf as [| ? ? [Hc0 Hc0_ne] Hrest_wf]; subst.
      cbn [ts_rem map app] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
      assert (Hc0_sig : 2 <= cs_sig st c0 0) by (apply (Hacq2 g c0 H2 Hc0); rewrite Epc; exact I).
      assert (Hc0_sum : cs_mem st (sym_addr (2 * W) c0 (W + c0)) = list_sum (map (fun p => val p c0) (seq 0 W))).
      { apply Hred; [exact Hc0 | pose proof (Hrel2 c0 Hc0 Hc0_sig); destruct (pcs c0); cbn in *; try contradiction; exact I]. }
      exists (pc_upd pcs g (TsGather rest_todo)).
      split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
        repeat match goal with
        | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
        | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
        end;
        try (split; [exact Hrest_wf | reflexivity]); try (apply Hrem; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hin; [assumption | assumption | rewrite Epc; exact I]);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hin; assumption);
        try exact I; try discriminate; try (apply Hrel1; assumption);
        try (eapply Hacq1; [exact H2 | assumption | rewrite Epc; exact I]);
        try (eapply Hacq1; [.. | eassumption]; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hredk; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hred; [exact H2 | rewrite Epc; exact I]);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hred; assumption);
        try (apply Hrel2; assumption);
        try (eapply Hacq2; [exact H2 | assumption | rewrite Epc; exact I]);
        try (eapply Hacq2; [.. | eassumption]; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hgath; assumption).
      destruct (Nat.eqb_spec c c0) as [-> | Hcc0]; [rewrite mem_upd_eq; exact Hc0_sum |].
      rewrite mem_upd_neq by solve_sym_neq.
      apply Hgath; [exact H2 | assumption | rewrite Epc; cbn; intros [? | ?]; congruence || contradiction].
  - (* TsSettle3 *)
    cbn [ts_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g TsRel3).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try exact I; try discriminate; try (apply Hrel1; assumption);
      try (eapply Hacq1; [exact H2 | assumption | rewrite Epc; exact I]);
      try (eapply Hacq1; [.. | eassumption]; assumption); try (apply Hredk; assumption);
      try (apply Hred; [exact H2 | rewrite Epc; exact I]); try (apply Hred; assumption);
      try (apply Hrel2; assumption);
      try (eapply Hacq2; [exact H2 | assumption | rewrite Epc; exact I]);
      try (eapply Hacq2; [.. | eassumption]; assumption);
      try (apply Hgath; [exact H2 | assumption | rewrite Epc; exact I]); try (apply Hgath; assumption).
  - (* TsRel3 *)
    cbn [ts_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g (TsAcq3 0)).
    split_and; intros; unfold pc_upd, rem_upd, nat_upd2 in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; cbn in *;
      try (split; [lia | rewrite Nat.sub_0_r; reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try exact I; try lia; try discriminate; try (apply Hrel1; assumption);
      try (eapply Hacq1; [exact H2 | assumption | rewrite Epc; exact I]);
      try (pose proof (Hacq1 g0 g H H0 H1); lia); try (eapply Hacq1; [.. | eassumption]; assumption);
      try (apply Hredk; assumption); try (apply Hred; [exact H2 | rewrite Epc; exact I]);
      try (apply Hred; assumption); try (apply Hrel2; assumption);
      try (eapply Hacq2; [exact H2 | assumption | rewrite Epc; exact I]);
      try (pose proof (Hacq2 g0 g H H0 H1); lia); try (eapply Hacq2; [.. | eassumption]; assumption);
      try (apply Hgath; [exact H2 | assumption | rewrite Epc; exact I]); try (apply Hgath; assumption).
  - (* TsAcq3 k *)
    cbn [ts_rem] in Hrg. rewrite seq_split_head in Hrg by exact Hwf. cbn [map app] in Hrg.
    inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g (if S k <? W then TsAcq3 (S k) else TsExit)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption); try (apply Hin; [assumption | assumption | rewrite Epc; exact I]);
      try (apply Hin; assumption); try (destruct (Nat.ltb_spec (S k) W); exact I);
      try (apply Hrel1; assumption); try (eapply Hacq1; [exact H2 | assumption | rewrite Epc; exact I]);
      try (eapply Hacq1; [.. | eassumption]; assumption); try (destruct (Nat.ltb_spec (S k) W); discriminate);
      try (apply Hredk; assumption); try (apply Hred; [exact H2 | rewrite Epc; exact I]);
      try (apply Hred; assumption); try (apply Hrel2; assumption);
      try (eapply Hacq2; [exact H2 | assumption | rewrite Epc; exact I]);
      try (eapply Hacq2; [.. | eassumption]; assumption);
      try (apply Hgath; [exact H2 | assumption | rewrite Epc; exact I]); try (apply Hgath; assumption).
    destruct (Nat.ltb_spec (S k) W); [split; [cbn; lia | reflexivity] | split; [exact I | replace (W - S k) with 0 by lia; reflexivity]].
  - (* TsExit *)
    cbn [ts_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g TsDone).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try exact I; try discriminate; try (apply Hrel1; assumption);
      try (eapply Hacq1; [exact H2 | assumption | rewrite Epc; exact I]);
      try (eapply Hacq1; [.. | eassumption]; assumption); try (apply Hredk; assumption);
      try (apply Hred; [exact H2 | rewrite Epc; exact I]); try (apply Hred; assumption);
      try (apply Hrel2; assumption);
      try (eapply Hacq2; [exact H2 | assumption | rewrite Epc; exact I]);
      try (eapply Hacq2; [.. | eassumption]; assumption);
      try (apply Hgath; [exact H2 | assumption | rewrite Epc; exact I]); try (apply Hgath; assumption).
  - (* TsDone *)
    cbn [ts_rem] in Hrg. discriminate.
Qed.

Theorem twoshot_allreduce_correct_all_W : forall W val m0 tr st_fin rem_fin,
  1 <= W ->
  cprog_steps W (2 * W)
    (coarse_init m0, rem_init (twoshot_allreduce_protocol W val))
    tr (st_fin, rem_fin) ->
  protocol_done W rem_fin ->
  cs_fault st_fin = false /\
  (forall g c, g < W -> c < W ->
     cs_mem st_fin (sym_addr (2 * W) g (W + c)) =
     list_sum (map (fun p => val p c) (seq 0 W))).
Proof.
  intros W val m0 tr st_fin rem_fin HW Hsteps Hdone.
  split.
  - eapply mgpu_protocol_fault_free; [apply twoshot_protocol_ok; exact HW | exact Hsteps].
  - assert (Hinv : exists pcs, ts_inv W val st_fin pcs rem_fin).
    { eapply cprog_steps_inv with (Inv := fun s r => exists pcs, ts_inv W val s pcs r);
        [eexists; apply ts_inv_init; exact HW
        | intros s r g op s' r' [pcs0 H0] Hs; eapply ts_inv_step; eassumption
        | exact Hsteps]. }
    destruct Hinv as [pcs [Hrem [_ [_ [_ [_ [_ [_ [_ Hgath]]]]]]]]].
    intros g c Hg Hc. apply Hgath; [exact Hg | exact Hc |].
    destruct (Hrem g Hg) as [Hwf Hrg]. rewrite (Hdone g Hg) in Hrg.
    destruct (pcs g); cbn in Hwf, Hrg; try discriminate;
      try (rewrite seq_split_head in Hrg by exact Hwf; cbn in Hrg; discriminate);
      try (destruct todo; cbn in Hrg; discriminate);
      exact I.
Qed.

(** End-to-End Device Refinement Theorem for Two-Shot AllReduce on A100:
    Composes [a100_nvlink_sync_conformance] (generic [.sys] clause ONLY — zero TMA premise!)
    + [mgpu_protocol_ok_implies_semantic_ok] + [twoshot_protocol_ok]
    + [twoshot_protocol_no_async] + [twoshot_allreduce_correct_all_W]. *)
Theorem twoshot_a100_device_refines_allreduce : forall device L W val m0 m_final,
  1 <= W ->
  ml_world_size L = W ->
  ml_buf_slots L = 2 * W ->
  ml_num_channels L = 1 ->
  multigpu_signal_contract L ->
  a100_nvlink_sync_conformance device ->
  device L m0 (twoshot_allreduce_protocol W val) m_final ->
  forall g c, g < W -> c < W ->
    m_final (sym_addr (2 * W) g (W + c)) =
    list_sum (map (fun p => val p c) (seq 0 W)).
Proof.
  intros device L W val m0 m_final HW HLW HLS HLC Hsig Hconf Hdev g c Hg Hc.
  destruct (Hconf L m0 (twoshot_allreduce_protocol W val) m_final HLW HLS HLC Hsig
              (mgpu_protocol_ok_implies_semantic_ok ts_rank _ (twoshot_protocol_ok W val HW))
              (twoshot_protocol_no_async W val) Hdev)
    as [tr [st_fin [rem_fin [Hsteps [Hdone Hmem]]]]].
  destruct (twoshot_allreduce_correct_all_W W val m0 tr st_fin rem_fin HW Hsteps Hdone) as [_ Hsum].
  cbn [mp_world_size mp_buf_slots twoshot_allreduce_protocol] in Hmem. rewrite Hmem by lia. apply Hsum; assumption.
Qed.

(** ** 4. Verified 2-Sync NVLink P2P-Push Two-Shot AllReduce Protocol (ALL [W >= 1])

    Eliminates the Phase-0 local staging copy and the 3rd sync boundary by pushing
    non-owned shards directly to peers' symmetric staging buffers via [CRemoteWrite]:
    - Buffer slots [3 * W] per GPU:
      - [[0 .. W - 1]]: local input shards (read-only after Phase 0 init)
      - [[W .. 2 * W - 1]]: per-peer incoming staging slots (peer [p] pushes shard [g] to [(g, W + p)])
      - [[2 * W .. 3 * W - 1]]: final output buffer (peer [c] pushes reduced shard [c] to [(g, 2 * W + c)])
    - Phase 0: populate local input slots [[0 .. W - 1]], push non-owned shard [p] directly
      to [(p, W + g)] via [CRemoteWrite p p (W + g)] for all [p <> g], settle + Sync 1 (epoch 1).
    - Phase 1: 100% local reduction of own shard [g] + received staging slots [W + q] ([q <> g])
      into [(g, 2 * W + g)], push reduced shard to all peers [(p, 2 * W + g)] via
      [CRemoteWrite p (2 * W + g) (2 * W + g)], settle + Sync 2 (epoch 2, combined exit bracket), [CExit]. *)

Definition ts_push_reduce_reads (W g : nat) : list nat :=
  g :: map (fun q => W + q) (filter (fun q => negb (q =? g)) (seq 0 W)).

Definition ts_push_phase0 (kind : settle_scope) (W : nat) (val : nat -> nat -> nat) (g : nat)
    : list coarse_op :=
  [CLocalPhase [] (seq 0 W) (fun _ c => val g c) false]
  ++ map (fun p => CRemoteWrite p p (W + g)) (filter (fun p => negb (p =? g)) (seq 0 W))
  ++ [CGpuSettle kind 0 1; CSysRelease ScopeSys 0 1]
  ++ map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W).

Definition ts_push_phase1 (kind : settle_scope) (W g : nat) : list coarse_op :=
  [CLocalPhase (ts_push_reduce_reads W g) [2 * W + g]
     (fun lv _ => list_sum (map (fun q => if q =? g then lv g else lv (W + q)) (seq 0 W)))
     false]
  ++ map (fun p => CRemoteWrite p (2 * W + g) (2 * W + g)) (filter (fun p => negb (p =? g)) (seq 0 W))
  ++ [CGpuSettle kind 0 2; CSysRelease ScopeSys 0 2]
  ++ map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W)
  ++ [CExit].

Definition ts_push_prog (kind : settle_scope) (W : nat) (val : nat -> nat -> nat) (g : nat)
    : list coarse_op :=
  ts_push_phase0 kind W val g ++ ts_push_phase1 kind W g.

Definition twoshot_push_protocol_with_settle (kind : settle_scope) (W : nat)
    (val : nat -> nat -> nat) : mgpu_protocol :=
  mk_mgpu_protocol W (3 * W) 1 (map (ts_push_prog kind W val) (seq 0 W)).

Definition twoshot_push_protocol (W : nat) (val : nat -> nat -> nat) : mgpu_protocol :=
  twoshot_push_protocol_with_settle SettleGrid W val.

Lemma twoshot_push_mp_prog : forall kind W val g,
  g < W -> mp_prog (twoshot_push_protocol_with_settle kind W val) g = ts_push_prog kind W val g.
Proof.
  intros kind W val g Hg. unfold mp_prog, twoshot_push_protocol_with_settle; cbn.
  rewrite nth_indep with (d' := ts_push_prog kind W val 0) by (rewrite length_map, length_seq; exact Hg).
  rewrite map_nth, seq_nth by exact Hg. reflexivity.
Qed.

Lemma check_ts_remote_writes_list : forall P rank g lo_fn do_fn l set0 ep rk acq rest,
  Forall (fun p => p < mp_world_size P /\ lo_fn p < mp_buf_slots P /\ do_fn p < mp_buf_slots P /\
    (p <> g ->
       peer_no_touch_before_g_rel g (do_fn p) (acq p) ep (mp_prog P p) = true /\
       forallb (fun q =>
         if q =? g then true
         else forallb (fun op0 => negb (op_remote_writes_target p (do_fn p) op0)) (mp_prog P q))
         (seq 0 (mp_world_size P)) = true) /\
    (forall q, q < mp_world_size P -> q <> g ->
       peer_no_remote_read_before_g_rel g p (do_fn p) (acq q) ep (mp_prog P q) = true) /\
    existsb (fun '(ch, e) => has_acquire_before_exit g ch e (mp_prog P p)) (suffix_releases rest) = true) l ->
  check_gpu_ops P rank g (mk_gpu_check_state false set0 ep rk acq false)
    (map (fun p => CRemoteWrite p (lo_fn p) (do_fn p)) l ++ rest) =
  check_gpu_ops P rank g
    (mk_gpu_check_state false (match l with [] => set0 | _ => fun _ => false end) ep rk acq false) rest.
Proof.
  intros P rank g lo_fn do_fn l. induction l as [|p r IH]; intros set0 ep rk acq rest Hall; [reflexivity |].
  inversion Hall as [| ? ? [Hp [Hlo [Hdo [Hdrf [Hmix Hbr]]]]] Hrest]; subst.
  cbn [map app check_gpu_ops gcs_exited gcs_dirty_async gcs_ep gcs_rank gcs_acq negb andb].
  destruct (Nat.ltb_spec p (mp_world_size P)); [| lia].
  destruct (Nat.ltb_spec (lo_fn p) (mp_buf_slots P)); [| lia].
  destruct (Nat.ltb_spec (do_fn p) (mp_buf_slots P)); [| lia].
  rewrite suffix_releases_app, existsb_app, Hbr, Bool.orb_true_r.
  assert (Hd : (if p =? g then true
                else peer_no_touch_before_g_rel g (do_fn p) (acq p) ep (mp_prog P p) &&
                     forallb (fun q =>
                       if q =? g then true
                       else forallb (fun op0 => negb (op_remote_writes_target p (do_fn p) op0)) (mp_prog P q))
                       (seq 0 (mp_world_size P))) = true).
  { destruct (Nat.eqb_spec p g); [reflexivity |].
    destruct (Hdrf n) as [Hnt Hwaw]. rewrite Hnt, Hwaw. reflexivity. }
  assert (Hm : forallb (fun q => if q =? g then true
                        else peer_no_remote_read_before_g_rel g p (do_fn p) (acq q) ep (mp_prog P q))
                       (seq 0 (mp_world_size P)) = true).
  { apply forallb_forall. intros q Hq. apply in_seq in Hq.
    destruct (Nat.eqb_spec q g); [reflexivity | apply Hmix; lia]. }
  rewrite Hd, Hm. cbn [andb].
  rewrite IH by exact Hrest. destruct r; reflexivity.
Qed.

Lemma twoshot_push_has_acquire_ep2 : forall kind W val g p,
  g < W -> p < W ->
  has_acquire_before_exit g 0 2 (ts_push_prog kind W val p) = true.
Proof.
  intros kind W val g p Hg Hp. unfold ts_push_prog, ts_push_phase0, ts_push_phase1.
  rewrite !app_assoc.
  rewrite has_acquire_before_exit_app.
  - rewrite has_acquire_before_exit_app.
    + rewrite has_acquire_in_seq by lia. rewrite !Bool.orb_true_r. reflexivity.
    + repeat (apply Forall_app; split);
        try (apply Forall_map, Forall_forall; intros; discriminate);
        repeat constructor; discriminate.
  - repeat (apply Forall_app; split);
      try (apply Forall_map, Forall_forall; intros; discriminate);
      repeat constructor; discriminate.
Qed.

Lemma twoshot_push_has_release_rank : forall kind W val p ep,
  1 <= ep <= 2 ->
  has_release_ge_le_rank ts_rank p 0 ep (ts_rank p 0 ep) (ts_push_prog kind W val p) = true.
Proof.
  intros kind W val p ep Hep. unfold ts_push_prog, ts_push_phase0, ts_push_phase1, ts_rank.
  rewrite !has_release_ge_le_rank_app.
  destruct (Nat.eq_dec ep 1) as [-> | ?];
    [cbn; repeat (rewrite Bool.orb_true_r || rewrite Bool.orb_true_l); reflexivity |].
  assert (ep = 2) by lia. subst. cbn.
  repeat (rewrite Bool.orb_true_r || rewrite Bool.orb_true_l). reflexivity.
Qed.

Lemma peer_no_touch_acquire_in_seq : forall g off acq sig ch ep start len rest,
  start <= g < start + len ->
  sig ch < ep ->
  peer_no_touch_before_g_rel g off acq sig
    (map (fun q => CSysAcquire ScopeSys q ch ep) (seq start len) ++ rest) = true.
Proof.
  intros g off acq sig ch ep start len. revert start.
  induction len as [|len IH]; intros start rest Hrng Hlt; [lia |].
  cbn [seq map app peer_no_touch_before_g_rel scope_cross_gpu_validb].
  destruct (Nat.eqb_spec start g) as [-> | Hne].
  - destruct (Nat.ltb_spec (sig ch) ep); [reflexivity | lia].
  - cbn [andb]. apply IH; lia.
Qed.

Lemma existsb_eq_false : forall {A : Type} (f : A -> bool) (l : list A),
  (forall x, In x l -> f x = false) -> existsb f l = false.
Proof.
  intros A f l H. induction l as [|a r IH]; [reflexivity |].
  cbn. rewrite (H a (or_introl eq_refl)), IH; [reflexivity | intros x Hx; apply H; right; exact Hx].
Qed.

Lemma twoshot_push_peer_no_touch_stg : forall kind W val g p acq_p,
  g < W -> p < W ->
  peer_no_touch_before_g_rel g (W + g) acq_p (fun _ => 0) (ts_push_prog kind W val p) = true.
Proof.
  intros kind W val g p acq_p Hg Hp.
  unfold ts_push_prog, ts_push_phase0. rewrite <- !app_assoc.
  apply peer_no_touch_before_g_rel_app_no_touch.
  - repeat constructor. cbn [op_touches_local_off existsb orb].
    apply existsb_eq_false; intros x Hx; apply in_seq in Hx; apply Nat.eqb_neq; lia.
  - apply peer_no_touch_before_g_rel_app_no_touch.
    + apply Forall_map, Forall_forall. intros q Hq. apply filter_In in Hq as [Hq _].
      apply in_seq in Hq. cbn [op_touches_local_off]. apply Nat.eqb_neq; lia.
    + apply peer_no_touch_before_g_rel_app_no_touch; [repeat constructor |].
      apply peer_no_touch_acquire_in_seq; lia.
Qed.

Lemma twoshot_push_peer_no_touch_out : forall kind W val g p acq_p sig_g,
  g < W -> p < W -> p <> g ->
  peer_no_touch_before_g_rel g (2 * W + g) acq_p sig_g (ts_push_prog kind W val p) = true.
Proof.
  intros kind W val g p acq_p sig_g Hg Hp Hne.
  assert (Hall : Forall (fun op => op_touches_local_off (2 * W + g) op = false) (ts_push_prog kind W val p)).
  { unfold ts_push_prog, ts_push_phase0, ts_push_phase1, ts_push_reduce_reads.
    repeat (apply Forall_app; split);
      try (apply Forall_map, Forall_forall; intros q Hq; cbn [op_touches_local_off];
           try reflexivity;
           try (apply filter_In in Hq as [Hq _]; apply in_seq in Hq; apply Nat.eqb_neq; lia);
           apply Nat.eqb_neq; lia);
      try (repeat constructor; fail).
    - constructor; [| constructor]. cbn [op_touches_local_off existsb orb].
      apply existsb_eq_false; intros x Hx; apply in_seq in Hx; apply Nat.eqb_neq; lia.
    - constructor; [| constructor]. cbn [op_touches_local_off existsb orb].
      destruct (Nat.eqb_spec (2 * W + g) p); [lia |].
      destruct (Nat.eqb_spec (2 * W + g) (2 * W + p)); [lia |].
      cbn [orb]. rewrite Bool.orb_false_r.
      apply existsb_eq_false; intros x Hx.
      apply in_map_iff in Hx as [q [<- Hq]]. apply filter_In in Hq as [Hq _].
      apply in_seq in Hq. apply Nat.eqb_neq; lia. }
  rewrite <- (app_nil_r (ts_push_prog kind W val p)).
  apply peer_no_touch_before_g_rel_app_no_touch; [exact Hall | reflexivity].
Qed.

Lemma twoshot_push_waw_disjoint : forall kind W val g p dst_off,
  g < W -> p < W ->
  (dst_off = W + g \/ dst_off = 2 * W + g) ->
  forallb (fun q =>
    if q =? g then true
    else forallb (fun op0 => negb (op_remote_writes_target p dst_off op0))
                 (mp_prog (twoshot_push_protocol_with_settle kind W val) q))
    (seq 0 W) = true.
Proof.
  intros kind W val g p dst_off Hg Hp Hdst.
  apply forallb_forall. intros q Hq. apply in_seq in Hq.
  destruct (Nat.eqb_spec q g) as [-> | Hneq]; [reflexivity |].
  rewrite twoshot_push_mp_prog by lia.
  apply forallb_forall. intros op Hin.
  unfold ts_push_prog, ts_push_phase0, ts_push_phase1 in Hin.
  repeat (apply in_app_or in Hin; destruct Hin as [Hin | Hin]);
    try (cbn [In] in Hin; intuition (subst; reflexivity));
    apply in_map_iff in Hin as [x [<- _]]; cbn [op_remote_writes_target negb];
    try reflexivity;
    destruct (Nat.eqb_spec x p); try reflexivity;
    destruct (Nat.eqb_spec (W + q) dst_off); try lia; try reflexivity;
    destruct (Nat.eqb_spec (2 * W + q) dst_off); try lia; reflexivity.
Qed.

Theorem twoshot_push_protocol_with_settle_ok : forall kind W val,
  1 <= W ->
  mgpu_protocol_ok ts_rank (twoshot_push_protocol_with_settle kind W val) = true.
Proof.
  intros kind W val HW.
  unfold mgpu_protocol_ok.
  set (P := twoshot_push_protocol_with_settle kind W val).
  assert (HWp : mp_world_size P = W) by reflexivity.
  assert (HSp : mp_buf_slots P = 3 * W) by reflexivity.
  assert (HCp : mp_num_channels P = 1) by reflexivity.
  assert (Hmp : forall p, p < W -> mp_prog P p = ts_push_prog kind W val p)
    by (intros p Hp; apply twoshot_push_mp_prog; exact Hp).
  change (mp_world_size P) with W; change (mp_buf_slots P) with (3 * W);
    change (mp_num_channels P) with 1; change (mp_progs P) with (map (ts_push_prog kind W val) (seq 0 W)).
  rewrite length_map, length_seq, Nat.eqb_refl.
  destruct (Nat.leb_spec 1 W); [| lia].
  destruct (Nat.leb_spec 1 (3 * W)); [| lia].
  cbn [Nat.leb andb]. apply forallb_forall. intros g Hg. apply in_seq in Hg.
  rewrite Hmp by lia.
  unfold ts_push_prog, ts_push_phase0, ts_push_phase1, gcs_init.
  rewrite <- !app_assoc.
  cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb forallb ts_rank].
  rewrite forallb_lt_seq by (rewrite HSp; lia).
  cbn [andb].
  rewrite (check_ts_remote_writes_list P ts_rank g (fun p => p) (fun _ => W + g)).
  - cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
         scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb Nat.ltb Nat.leb Nat.eqb ts_rank].
    match goal with
    | |- context[check_gpu_ops P ts_rank g (mk_gpu_check_state false ?set0 ?ep0 ?rk0 ?acq0 false) (_ ++ ?rst)] =>
      destruct (check_ts_acquires P ts_rank g 0 1 0 0 W set0 ep0 rk0 acq0 rst
                  ltac:(rewrite HWp; lia) ltac:(rewrite HCp; lia) ltac:(lia))
        as [rk1 [acq1 [Hrk1 [Hacq1 ->]]]]
    end.
    { intros p Hp. rewrite Hmp by lia. split; [reflexivity | apply twoshot_push_has_release_rank; lia]. }
    assert (Hrk1_val : rk1 = 1) by (rewrite Hrk1; destruct W; [lia | reflexivity]). subst rk1.
    cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
         orb negb andb forallb].
    assert (Hreads_lt : forallb (fun o => o <? mp_buf_slots P) (ts_push_reduce_reads W g) = true).
    { unfold ts_push_reduce_reads. cbn [forallb].
      destruct (Nat.ltb_spec g (mp_buf_slots P)); [| rewrite HSp in *; lia].
      apply forallb_forall. intros o Ho. apply in_map_iff in Ho as [q [<- Hq]].
      apply filter_In in Hq as [Hq _]. apply in_seq in Hq. rewrite HSp. apply Nat.ltb_lt; lia. }
    rewrite Hreads_lt.
    destruct (Nat.ltb_spec (2 * W + g) (mp_buf_slots P)); [| rewrite HSp in *; lia].
    cbn [andb].
    rewrite (check_ts_remote_writes_list P ts_rank g (fun _ => 2 * W + g) (fun _ => 2 * W + g)).
    + cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
           scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb Nat.ltb Nat.leb Nat.eqb ts_rank].
      match goal with
      | |- context[check_gpu_ops P ts_rank g (mk_gpu_check_state false ?set0 ?ep0 ?rk0 ?acq0 false) (_ ++ ?rst)] =>
        destruct (check_ts_acquires P ts_rank g 0 2 1 0 W set0 ep0 rk0 acq0 rst
                    ltac:(rewrite HWp; lia) ltac:(rewrite HCp; lia) ltac:(lia))
          as [rk2 [acq2 [_ [_ ->]]]]
      end.
      { intros p Hp. rewrite Hmp by lia. split; [reflexivity | apply twoshot_push_has_release_rank; lia]. }
      rewrite HCp, Hrk1_val. cbn [app check_gpu_ops gcs_exited gcs_dirty_async negb andb ts_rank Nat.leb]. reflexivity.
    + apply Forall_forall. intros p Hp. apply filter_In in Hp as [Hp Hne].
      apply in_seq in Hp. apply Bool.negb_true_iff, Nat.eqb_neq in Hne.
      split_and; [rewrite HWp; lia | rewrite HSp; lia | rewrite HSp; lia | | |].
      * intros _. split.
        -- rewrite Hmp by lia. apply twoshot_push_peer_no_touch_out; lia.
        -- rewrite HWp. apply twoshot_push_waw_disjoint; [lia | lia | right; reflexivity].
      * intros q Hq _. rewrite Hmp by (rewrite HWp in *; lia).
        apply peer_no_remote_read_before_g_rel_no_reads.
        unfold ts_push_prog, ts_push_phase0, ts_push_phase1.
        repeat (apply Forall_app; split);
          try (apply Forall_map, Forall_forall; intros; reflexivity);
          repeat constructor.
      * cbn [app suffix_releases scope_cross_gpu_validb existsb].
        rewrite Hmp by lia. rewrite twoshot_push_has_acquire_ep2 by lia. reflexivity.
  - apply Forall_forall. intros p Hp. apply filter_In in Hp as [Hp Hne].
    apply in_seq in Hp. apply Bool.negb_true_iff, Nat.eqb_neq in Hne.
    split_and; [rewrite HWp; lia | rewrite HSp; lia | rewrite HSp; lia | | |].
    + intros _. split.
      * rewrite Hmp by lia. apply twoshot_push_peer_no_touch_stg; lia.
      * rewrite HWp. apply twoshot_push_waw_disjoint; [lia | lia | left; reflexivity].
    + intros q Hq _. rewrite Hmp by (rewrite HWp in *; lia).
      apply peer_no_remote_read_before_g_rel_no_reads.
      unfold ts_push_prog, ts_push_phase0, ts_push_phase1.
      repeat (apply Forall_app; split);
        try (apply Forall_map, Forall_forall; intros; reflexivity);
        repeat constructor.
    + repeat (try rewrite !suffix_releases_app; try rewrite !existsb_app;
              cbn [app suffix_releases scope_cross_gpu_validb existsb]).
      rewrite Hmp by lia. rewrite twoshot_push_has_acquire_ep2 by lia.
      repeat (rewrite Bool.orb_true_r || rewrite Bool.orb_true_l). reflexivity.
Qed.

Theorem twoshot_push_protocol_ok : forall W val,
  1 <= W ->
  mgpu_protocol_ok ts_rank (twoshot_push_protocol W val) = true.
Proof.
  intros W val HW. apply twoshot_push_protocol_with_settle_ok; exact HW.
Qed.

Theorem twoshot_push_protocol_with_settle_no_async : forall kind W val,
  protocol_no_async (twoshot_push_protocol_with_settle kind W val).
Proof.
  intros kind W val g Hg. cbn in Hg. rewrite twoshot_push_mp_prog by exact Hg.
  unfold ts_push_prog, ts_push_phase0, ts_push_phase1, ops_no_async.
  repeat (apply Forall_app; split);
    try (apply Forall_map, Forall_forall; intros; exact I);
    repeat constructor.
Qed.

Theorem twoshot_push_protocol_no_async : forall W val,
  protocol_no_async (twoshot_push_protocol W val).
Proof.
  intros W val. apply twoshot_push_protocol_with_settle_no_async.
Qed.

(** ** 5. Exact Value Correctness of 2-Sync P2P-Push Two-Shot AllReduce (ALL [W >= 1]) *)

Inductive tsp_pc : Type :=
| TspInit
| TspPush0 (todo : list nat)
| TspSettle1 | TspRel1 | TspAcq1 (k : nat)
| TspReduce
| TspPush1 (todo : list nat)
| TspSettle2 | TspRel2 | TspAcq2 (k : nat)
| TspExit | TspDone.

Definition tsp_rem (kind : settle_scope) (W : nat) (val : nat -> nat -> nat) (g : nat) (pc : tsp_pc)
    : list coarse_op :=
  match pc with
  | TspInit =>
      [CLocalPhase [] (seq 0 W) (fun _ c => val g c) false]
      ++ map (fun p => CRemoteWrite p p (W + g)) (filter (fun p => negb (p =? g)) (seq 0 W))
      ++ [CGpuSettle kind 0 1; CSysRelease ScopeSys 0 1]
      ++ map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W)
      ++ ts_push_phase1 kind W g
  | TspPush0 todo =>
      map (fun p => CRemoteWrite p p (W + g)) todo
      ++ [CGpuSettle kind 0 1; CSysRelease ScopeSys 0 1]
      ++ map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W)
      ++ ts_push_phase1 kind W g
  | TspSettle1 =>
      [CGpuSettle kind 0 1; CSysRelease ScopeSys 0 1]
      ++ map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W)
      ++ ts_push_phase1 kind W g
  | TspRel1 =>
      [CSysRelease ScopeSys 0 1]
      ++ map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W)
      ++ ts_push_phase1 kind W g
  | TspAcq1 k =>
      map (fun p => CSysAcquire ScopeSys p 0 1) (seq k (W - k))
      ++ ts_push_phase1 kind W g
  | TspReduce => ts_push_phase1 kind W g
  | TspPush1 todo =>
      map (fun p => CRemoteWrite p (2 * W + g) (2 * W + g)) todo
      ++ [CGpuSettle kind 0 2; CSysRelease ScopeSys 0 2]
      ++ map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W)
      ++ [CExit]
  | TspSettle2 =>
      [CGpuSettle kind 0 2; CSysRelease ScopeSys 0 2]
      ++ map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W)
      ++ [CExit]
  | TspRel2 =>
      [CSysRelease ScopeSys 0 2]
      ++ map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W)
      ++ [CExit]
  | TspAcq2 k =>
      map (fun p => CSysAcquire ScopeSys p 0 2) (seq k (W - k))
      ++ [CExit]
  | TspExit => [CExit]
  | TspDone => []
  end.

Definition tsp_pc_wf (W g : nat) (pc : tsp_pc) : Prop :=
  match pc with
  | TspAcq1 k | TspAcq2 k => k < W
  | TspPush0 todo | TspPush1 todo => Forall (fun p => p < W /\ p <> g) todo
  | _ => True
  end.

Definition tsp_inputs_ready (pc : tsp_pc) : Prop :=
  match pc with TspInit => False | _ => True end.

Definition tsp_pushed0 (pc : tsp_pc) (p : nat) : Prop :=
  match pc with
  | TspInit => False
  | TspPush0 todo => ~ In p todo
  | _ => True
  end.

Definition tsp_released1 (pc : tsp_pc) : Prop :=
  match pc with TspInit | TspPush0 _ | TspSettle1 | TspRel1 => False | _ => True end.

Definition tsp_acquired1 (pc : tsp_pc) (p : nat) : Prop :=
  match pc with
  | TspInit | TspPush0 _ | TspSettle1 | TspRel1 => False
  | TspAcq1 k => p < k
  | _ => True
  end.

Definition tsp_reduced_ready (pc : tsp_pc) : Prop :=
  match pc with
  | TspPush1 _ | TspSettle2 | TspRel2 | TspAcq2 _ | TspExit | TspDone => True
  | _ => False
  end.

Definition tsp_pushed1 (pc : tsp_pc) (p : nat) : Prop :=
  match pc with
  | TspPush1 todo => ~ In p todo
  | TspSettle2 | TspRel2 | TspAcq2 _ | TspExit | TspDone => True
  | _ => False
  end.

Definition tsp_inv (kind : settle_scope) (W : nat) (val : nat -> nat -> nat) (st : coarse_state)
    (pcs : nat -> tsp_pc) (rem : nat -> list coarse_op) : Prop :=
  (forall g, g < W -> tsp_pc_wf W g (pcs g) /\ rem g = tsp_rem kind W val g (pcs g)) /\
  (forall g c, g < W -> c < W -> tsp_inputs_ready (pcs g) ->
     cs_mem st (sym_addr (3 * W) g c) = val g c) /\
  (forall g p, g < W -> p < W -> p <> g -> tsp_pushed0 (pcs g) p ->
     cs_mem st (sym_addr (3 * W) p (W + g)) = val g p) /\
  (forall g, g < W -> 1 <= cs_sig st g 0 -> tsp_released1 (pcs g)) /\
  (forall g p, g < W -> p < W -> tsp_acquired1 (pcs g) p -> 1 <= cs_sig st p 0) /\
  (forall g, g < W -> tsp_reduced_ready (pcs g) ->
     cs_mem st (sym_addr (3 * W) g (2 * W + g)) = list_sum (map (fun q => val q g) (seq 0 W))) /\
  (forall g p, g < W -> p < W -> p <> g -> tsp_pushed1 (pcs g) p ->
     cs_mem st (sym_addr (3 * W) p (2 * W + g)) = list_sum (map (fun q => val q g) (seq 0 W))).

Lemma tsp_inv_init : forall kind W val m0,
  1 <= W ->
  tsp_inv kind W val (coarse_init m0) (fun _ => TspInit)
    (rem_init (twoshot_push_protocol_with_settle kind W val)).
Proof.
  intros kind W val m0 HW. unfold tsp_inv. split.
  - intros g Hg. split; [exact I |].
    unfold rem_init. rewrite twoshot_push_mp_prog by exact Hg.
    unfold ts_push_prog, ts_push_phase0, tsp_rem. rewrite !app_assoc. reflexivity.
  - repeat split; intros; cbn in *; try lia; contradiction.
Qed.

Lemma tsp_inv_step : forall kind W val st pcs rem g op st' rem',
  1 <= W ->
  tsp_inv kind W val st pcs rem ->
  cprog_step W (3 * W) (st, rem) (g, op) (st', rem') ->
  exists pcs', tsp_inv kind W val st' pcs' rem'.
Proof.
  intros kind W val st pcs rem g op st' rem' HW
    [Hrem [Hin [Hp0 [Hrel1 [Hacq1 [Hred Hp1]]]]]] Hstep.
  inversion Hstep as [? ? ? ? rest ? Hg Hrg Hcstep]; subst.
  destruct (Hrem g Hg) as [Hwf Hrg_eq].
  rewrite Hrg in Hrg_eq. unfold tsp_inv.
  destruct (pcs g) eqn:Epc; cbn in Hwf.
  - (* TspInit *)
    cbn [tsp_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (TspPush0 (filter (fun p => negb (p =? g)) (seq 0 W)))).
    assert (Hws_wf : Forall (fun o => o < 3 * W) (seq 0 W))
      by (apply Forall_forall; intros o Ho; apply in_seq in Ho; lia).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; try (apply Hrem; assumption).
    + split; [cbn; apply Forall_forall; intros p Hp; apply filter_In in Hp as [Hs Hne];
              apply in_seq in Hs; apply Bool.negb_true_iff, Nat.eqb_neq in Hne; lia
             | reflexivity].
    + apply apply_local_writes_in_nodup; [exact Hws_wf | apply NoDup_seq | apply in_seq; lia].
    + rewrite apply_local_writes_other_gpu by (assumption || lia). apply Hin; assumption.
    + exfalso. apply H2, filter_In; split; [apply in_seq; lia | apply Bool.negb_true_iff, Nat.eqb_neq; exact H1].
    + destruct (Nat.eqb_spec p g) as [-> | ?].
      * rewrite apply_local_writes_notin; [apply Hp0; assumption | exact Hws_wf | lia | intro Hx; apply in_seq in Hx; lia].
      * rewrite apply_local_writes_other_gpu by (assumption || lia). apply Hp0; assumption.
    + exfalso. pose proof (Hrel1 g Hg H0). rewrite Epc in H1; exact H1.
    + apply Hrel1; assumption.
    + contradiction.
    + eapply Hacq1; [.. | eassumption]; assumption.
    + contradiction.
    + rewrite apply_local_writes_other_gpu by (assumption || lia). apply Hred; assumption.
    + contradiction.
    + destruct (Nat.eqb_spec p g) as [-> | ?].
      * rewrite apply_local_writes_notin; [apply Hp1; assumption | exact Hws_wf | lia | intro Hx; apply in_seq in Hx; lia].
      * rewrite apply_local_writes_other_gpu by (assumption || lia). apply Hp1; assumption.
  - (* TspPush0 todo *)
    destruct todo as [|p0 rest_todo].
    + cbn [tsp_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
      exists (pc_upd pcs g TspRel1).
      split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
        repeat match goal with
        | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
        | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
        end;
        try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
        try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
        try (apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; cbn; auto]); try (apply Hp0; assumption);
        try (exfalso; pose proof (Hrel1 g Hg H0); rewrite Epc in H1; exact H1); try (apply Hrel1; assumption);
        try contradiction; try (eapply Hacq1; [.. | eassumption]; assumption);
        try (apply Hred; assumption); try (apply Hp1; assumption).
    + inversion Hwf as [| ? ? [Hp0_lt Hp0_ne] Hrest_wf]; subst.
      cbn [tsp_rem map app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
      assert (Hval : cs_mem st (sym_addr (3 * W) g p0) = val g p0)
        by (apply Hin; [exact Hg | exact Hp0_lt | rewrite Epc; exact I]).
      exists (pc_upd pcs g (TspPush0 rest_todo)).
      split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
        repeat match goal with
        | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
        | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
        end;
        try (split; [exact Hrest_wf | reflexivity]); try (apply Hrem; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hin; [assumption | assumption | rewrite Epc; exact I]);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hin; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hp0; assumption);
        try (exfalso; pose proof (Hrel1 g Hg H0); rewrite Epc in H1; exact H1); try (apply Hrel1; assumption);
        try contradiction; try (eapply Hacq1; [.. | eassumption]; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hred; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hp1; assumption).
      destruct (Nat.eqb_spec p p0) as [-> | Hpp0]; [rewrite mem_upd_eq; exact Hval |].
      rewrite mem_upd_neq by solve_sym_neq.
      apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; cbn; intros [? | ?]; congruence || contradiction].
  - (* TspSettle1 *)
    cbn [tsp_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g TspRel1).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try (apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp0; assumption);
      try (exfalso; pose proof (Hrel1 g Hg H0); rewrite Epc in H1; exact H1); try (apply Hrel1; assumption);
      try contradiction; try (eapply Hacq1; [.. | eassumption]; assumption);
      try (apply Hred; assumption); try (apply Hp1; assumption).
  - (* TspRel1 *)
    cbn [tsp_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (TspAcq1 0)).
    split_and; intros; unfold pc_upd, rem_upd, nat_upd2 in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; cbn in *;
      try (split; [lia | rewrite Nat.sub_0_r; reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try (apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp0; assumption);
      try exact I; try lia; try contradiction;
      try (apply Hrel1; assumption); try (eapply Hacq1; [.. | eassumption]; assumption);
      try (pose proof (Hacq1 g0 g H H0 H1); lia);
      try (apply Hred; assumption); try (apply Hp1; assumption).
  - (* TspAcq1 k *)
    cbn [tsp_rem] in Hrg_eq. rewrite seq_split_head in Hrg_eq by exact Hwf. cbn [map app] in Hrg_eq.
    inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (if S k <? W then TspAcq1 (S k) else TspReduce)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try (apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp0; assumption);
      try (apply Hrel1; assumption); try (eapply Hacq1; [.. | eassumption]; assumption);
      try (apply Hred; assumption); try (apply Hp1; assumption).
    + destruct (Nat.ltb_spec (S k) W); [split; [cbn; lia | reflexivity] | split; [exact I | replace (W - S k) with 0 by lia; reflexivity]].
    + destruct (Nat.ltb_spec (S k) W); exact I.
    + destruct (Nat.eqb_spec p k) as [-> | ?]; [assumption |].
      apply (Hacq1 g p H H0). rewrite Epc; cbn. destruct (Nat.ltb_spec (S k) W); cbn in *; lia.
    + destruct (Nat.ltb_spec (S k) W); cbn in *; contradiction.
    + destruct (Nat.ltb_spec (S k) W); cbn in *; contradiction.
  - (* TspReduce *)
    cbn [tsp_rem] in Hrg_eq. unfold ts_push_phase1 in Hrg_eq. cbn [app] in Hrg_eq.
    inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (TspPush1 (filter (fun p => negb (p =? g)) (seq 0 W)))).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig apply_local_writes] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; try (apply Hrem; assumption).
    + split; [cbn; apply Forall_forall; intros p Hp; apply filter_In in Hp as [Hs Hne];
              apply in_seq in Hs; apply Bool.negb_true_iff, Nat.eqb_neq in Hne; lia
             | cbn [tsp_rem]; reflexivity].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hin; [exact Hg | assumption | rewrite Epc; exact I].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hin; assumption.
    + rewrite mem_upd_neq by solve_sym_neq. apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; exact I].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hp0; assumption.
    + exact I.
    + apply Hrel1; assumption.
    + apply (Hacq1 g p Hg H0). rewrite Epc; exact I.
    + eapply Hacq1; [.. | eassumption]; assumption.
    + rewrite mem_upd_eq. unfold local_view. f_equal. apply map_ext_in. intros q Hq. apply in_seq in Hq.
      destruct (Nat.eqb_spec q g) as [-> | Hneq].
      * unfold ts_push_reduce_reads. cbn [existsb]. rewrite Nat.eqb_refl.
        apply Hin; [exact Hg | exact Hg | rewrite Epc; exact I].
      * assert (Hex : existsb (Nat.eqb (W + q)) (ts_push_reduce_reads W g) = true).
        { apply existsb_exists. exists (W + q). split; [| apply Nat.eqb_refl].
          unfold ts_push_reduce_reads. right. apply in_map_iff. exists q. split; [reflexivity |].
          apply filter_In; split; [apply in_seq; lia | apply Bool.negb_true_iff, Nat.eqb_neq; exact Hneq]. }
        rewrite Hex.
        assert (Hq_sig : 1 <= cs_sig st q 0) by (apply (Hacq1 g q Hg ltac:(lia)); rewrite Epc; exact I).
        assert (Hq_rel : tsp_released1 (pcs q)) by (apply Hrel1; [lia | exact Hq_sig]).
        apply Hp0; [lia | exact Hg | lia | destruct (pcs q); cbn in *; try contradiction; exact I].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hred; assumption.
    + exfalso. apply H2, filter_In; split; [apply in_seq; lia | apply Bool.negb_true_iff, Nat.eqb_neq; exact H1].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hp1; assumption.
  - (* TspPush1 todo *)
    destruct todo as [|p0 rest_todo].
    + cbn [tsp_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
      exists (pc_upd pcs g TspRel2).
      split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
        repeat match goal with
        | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
        | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
        end;
        try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
        try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
        try (apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp0; assumption);
        try exact I; try (apply Hrel1; assumption);
        try (eapply Hacq1; [exact Hg | assumption | rewrite Epc; exact I]); try (eapply Hacq1; [.. | eassumption]; assumption);
        try (apply Hred; [exact Hg | rewrite Epc; exact I]); try (apply Hred; assumption);
        try (apply Hp1; [exact Hg | assumption | assumption | rewrite Epc; cbn; auto]); try (apply Hp1; assumption).
    + inversion Hwf as [| ? ? [Hp0_lt Hp0_ne] Hrest_wf]; subst.
      cbn [tsp_rem map app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
      assert (Hsum : cs_mem st (sym_addr (3 * W) g (2 * W + g)) = list_sum (map (fun q => val q g) (seq 0 W)))
        by (apply Hred; [exact Hg | rewrite Epc; exact I]).
      exists (pc_upd pcs g (TspPush1 rest_todo)).
      split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
        repeat match goal with
        | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
        | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
        end;
        try (split; [exact Hrest_wf | reflexivity]); try (apply Hrem; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hin; [assumption | assumption | rewrite Epc; exact I]);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hin; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; exact I]);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hp0; assumption);
        try exact I; try (apply Hrel1; assumption);
        try (eapply Hacq1; [exact Hg | assumption | rewrite Epc; exact I]); try (eapply Hacq1; [.. | eassumption]; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hred; [exact Hg | rewrite Epc; exact I]);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hred; assumption);
        try (rewrite mem_upd_neq by solve_sym_neq; apply Hp1; assumption).
      destruct (Nat.eqb_spec p p0) as [-> | Hpp0]; [rewrite mem_upd_eq; exact Hsum |].
      rewrite mem_upd_neq by solve_sym_neq.
      apply Hp1; [exact Hg | assumption | assumption | rewrite Epc; cbn; intros [? | ?]; congruence || contradiction].
  - (* TspSettle2 *)
    cbn [tsp_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g TspRel2).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try (apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp0; assumption);
      try exact I; try (apply Hrel1; assumption);
      try (eapply Hacq1; [exact Hg | assumption | rewrite Epc; exact I]); try (eapply Hacq1; [.. | eassumption]; assumption);
      try (apply Hred; [exact Hg | rewrite Epc; exact I]); try (apply Hred; assumption);
      try (apply Hp1; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp1; assumption).
  - (* TspRel2 *)
    cbn [tsp_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (TspAcq2 0)).
    split_and; intros; unfold pc_upd, rem_upd, nat_upd2 in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; cbn in *;
      try (split; [lia | rewrite Nat.sub_0_r; reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try (apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp0; assumption);
      try exact I; try lia; try (apply Hrel1; assumption);
      try (apply (Hacq1 g p Hg H0); rewrite Epc; exact I);
      try (pose proof (Hacq1 g0 g H H0 H1); lia); try (eapply Hacq1; [.. | eassumption]; assumption);
      try (apply Hred; [exact Hg | rewrite Epc; exact I]); try (apply Hred; assumption);
      try (apply Hp1; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp1; assumption).
  - (* TspAcq2 k *)
    cbn [tsp_rem] in Hrg_eq. rewrite seq_split_head in Hrg_eq by exact Hwf. cbn [map app] in Hrg_eq.
    inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (if S k <? W then TspAcq2 (S k) else TspExit)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try (apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp0; assumption);
      try (destruct (Nat.ltb_spec (S k) W); exact I); try (apply Hrel1; assumption);
      try (eapply Hacq1; [exact Hg | assumption | rewrite Epc; exact I]); try (eapply Hacq1; [.. | eassumption]; assumption);
      try (apply Hred; [exact Hg | rewrite Epc; exact I]); try (apply Hred; assumption);
      try (apply Hp1; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp1; assumption).
    destruct (Nat.ltb_spec (S k) W); [split; [cbn; lia | reflexivity] | split; [exact I | replace (W - S k) with 0 by lia; reflexivity]].
  - (* TspExit *)
    cbn [tsp_rem app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g TspDone).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption);
      try (apply Hin; [assumption | assumption | rewrite Epc; exact I]); try (apply Hin; assumption);
      try (apply Hp0; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp0; assumption);
      try exact I; try (apply Hrel1; assumption);
      try (eapply Hacq1; [exact Hg | assumption | rewrite Epc; exact I]); try (eapply Hacq1; [.. | eassumption]; assumption);
      try (apply Hred; [exact Hg | rewrite Epc; exact I]); try (apply Hred; assumption);
      try (apply Hp1; [exact Hg | assumption | assumption | rewrite Epc; exact I]); try (apply Hp1; assumption).
  - (* TspDone *)
    cbn [tsp_rem] in Hrg_eq. discriminate.
Qed.

Theorem twoshot_push_allreduce_correct_with_settle : forall kind W val m0 tr st_fin rem_fin,
  1 <= W ->
  cprog_steps W (3 * W)
    (coarse_init m0, rem_init (twoshot_push_protocol_with_settle kind W val))
    tr (st_fin, rem_fin) ->
  protocol_done W rem_fin ->
  cs_fault st_fin = false /\
  (forall g c, g < W -> c < W ->
     cs_mem st_fin (sym_addr (3 * W) g (2 * W + c)) =
     list_sum (map (fun p => val p c) (seq 0 W))).
Proof.
  intros kind W val m0 tr st_fin rem_fin HW Hsteps Hdone.
  split.
  - eapply mgpu_protocol_fault_free; [apply twoshot_push_protocol_with_settle_ok; exact HW | exact Hsteps].
  - assert (Hinv : exists pcs, tsp_inv kind W val st_fin pcs rem_fin).
    { eapply cprog_steps_inv with (Inv := fun s r => exists pcs, tsp_inv kind W val s pcs r);
        [eexists; apply tsp_inv_init; exact HW
        | intros s r g op s' r' [pcs0 H0] Hs; eapply tsp_inv_step; eassumption
        | exact Hsteps]. }
    destruct Hinv as [pcs [Hrem [_ [_ [_ [_ [Hred Hp1]]]]]]].
    assert (Hall_done : forall g, g < W -> pcs g = TspDone).
    { intros g Hg. destruct (Hrem g Hg) as [Hwf Hrg]. rewrite (Hdone g Hg) in Hrg.
      destruct (pcs g); cbn in Hwf, Hrg; try discriminate;
        try (rewrite seq_split_head in Hrg by exact Hwf; cbn in Hrg; discriminate);
        try (destruct todo; cbn in Hrg; discriminate);
        reflexivity. }
    intros g c Hg Hc.
    destruct (Nat.eq_dec c g) as [-> | Hne].
    + apply Hred; [exact Hg | rewrite (Hall_done g Hg); exact I].
    + apply Hp1; [exact Hc | exact Hg | lia | rewrite (Hall_done c Hc); exact I].
Qed.

Theorem twoshot_push_allreduce_correct_all_W : forall W val m0 tr st_fin rem_fin,
  1 <= W ->
  cprog_steps W (3 * W)
    (coarse_init m0, rem_init (twoshot_push_protocol W val))
    tr (st_fin, rem_fin) ->
  protocol_done W rem_fin ->
  cs_fault st_fin = false /\
  (forall g c, g < W -> c < W ->
     cs_mem st_fin (sym_addr (3 * W) g (2 * W + c)) =
     list_sum (map (fun p => val p c) (seq 0 W))).
Proof.
  intros W val m0 tr st_fin rem_fin HW Hsteps Hdone.
  exact (twoshot_push_allreduce_correct_with_settle SettleGrid W val m0 tr st_fin rem_fin HW Hsteps Hdone).
Qed.

Theorem twoshot_push_a100_device_refines_allreduce : forall device L W val m0 m_final,
  1 <= W ->
  ml_world_size L = W ->
  ml_buf_slots L = 3 * W ->
  ml_num_channels L = 1 ->
  multigpu_signal_contract L ->
  a100_nvlink_sync_conformance device ->
  device L m0 (twoshot_push_protocol W val) m_final ->
  forall g c, g < W -> c < W ->
    m_final (sym_addr (3 * W) g (2 * W + c)) =
    list_sum (map (fun p => val p c) (seq 0 W)).
Proof.
  intros device L W val m0 m_final HW HLW HLS HLC Hsig Hconf Hdev g c Hg Hc.
  destruct (Hconf L m0 (twoshot_push_protocol W val) m_final HLW HLS HLC Hsig
              (mgpu_protocol_ok_implies_semantic_ok ts_rank _ (twoshot_push_protocol_ok W val HW))
              (twoshot_push_protocol_no_async W val) Hdev)
    as [tr [st_fin [rem_fin [Hsteps [Hdone Hmem]]]]].
  destruct (twoshot_push_allreduce_correct_all_W W val m0 tr st_fin rem_fin HW Hsteps Hdone) as [_ Hsum].
  cbn [mp_world_size mp_buf_slots twoshot_push_protocol twoshot_push_protocol_with_settle] in Hmem.
  rewrite Hmem by lia. apply Hsum; assumption.
Qed.
