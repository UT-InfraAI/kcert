(** * Verified Symbolic Tile-Pipelined GEMM + ReduceScatter Protocol (ALL [W, T >= 1])

    Standalone Layer 1 collective protocol built on [MultiGpuProtocolChecker]:
    Uses [3 * T] buffer slots per GPU:
    - [[0 .. T - 1]]: read-only local input tiles (pre-populated in [m0])
    - [[T .. 2 * T - 1]]: locally computed tiles written by an async [CLocalPhase]
      that reads GPU [g]'s local input slot [t] via [local_view], followed by
      [CAsyncDrain] + [CGpuSettle SettleCta t 1] + [CSysRelease ScopeSys t 1]
    - [[2 * T .. 3 * T - 1]]: reduced output shards on owner [t mod W]

    Proves (zero custom axioms, zero [Admitted]):
    - [pipelined_gemm_rs_protocol_ok]
    - [pipelined_gemm_rs_deadlock_free] & [pipelined_gemm_rs_terminates]
    - [pipelined_gemm_rs_correct_all_WT] (exact sum across ALL interleavings, ALL [W, T >= 1])
    - [pipelined_gemm_rs_h100_device_refines_spec] (end-to-end under Hopper TMA clause). *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Analyses.collective Require Import MultiGpuProtocolChecker.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Protocol Definition *)

Definition tile_block (W T : nat) (gemm_fn : nat -> nat -> nat -> nat) (g t : nat) : list coarse_op :=
  [CLocalPhase [t] [T + t] (fun lm _ => gemm_fn g t (lm t)) true;
   CAsyncDrain;
   CGpuSettle SettleCta t 1;
   CSysRelease ScopeSys t 1]
  ++ (if t mod W =? g then
        map (fun p => CSysAcquire ScopeSys p t 1) (seq 0 W)
        ++ [CWriteLocal (2 * T + t) 0 false]
        ++ map (fun p => CRemoteAdd p (T + t) (2 * T + t) (2 * T + t)) (seq 0 W)
      else []).

Definition grs_exit_tail (W T : nat) : list coarse_op :=
  [CGpuSettle SettleGrid T 1; CSysRelease ScopeSys T 1]
  ++ map (fun p => CSysAcquire ScopeSys p T 1) (seq 0 W)
  ++ [CExit].

Definition grs_prog (W T : nat) (gemm_fn : nat -> nat -> nat -> nat) (g : nat) : list coarse_op :=
  concat (map (tile_block W T gemm_fn g) (seq 0 T)) ++ grs_exit_tail W T.

Definition pipelined_gemm_rs_protocol (W T : nat) (gemm_fn : nat -> nat -> nat -> nat) : mgpu_protocol :=
  mk_mgpu_protocol W (3 * T) (T + 1) (map (grs_prog W T gemm_fn) (seq 0 W)).

Definition grs_rank (_ ch _ : nat) : nat := ch.

Lemma grs_mp_prog : forall W T gemm_fn g,
  g < W -> mp_prog (pipelined_gemm_rs_protocol W T gemm_fn) g = grs_prog W T gemm_fn g.
Proof.
  intros W T gemm_fn g Hg. unfold mp_prog, pipelined_gemm_rs_protocol; cbn.
  rewrite nth_indep with (d' := grs_prog W T gemm_fn 0) by (rewrite length_map, length_seq; exact Hg).
  rewrite map_nth, seq_nth by exact Hg. reflexivity.
Qed.

(** ** 2. Static Protocol Checker Verification, Deadlock-Freedom & Termination *)

Lemma grs_has_acquire_exit : forall W T gemm_fn g p,
  g < W -> p < W ->
  has_acquire_before_exit g T 1 (grs_prog W T gemm_fn p) = true.
Proof.
  intros W T gemm_fn g p Hg Hp. unfold grs_prog, grs_exit_tail.
  rewrite has_acquire_before_exit_app.
  - cbn. rewrite has_acquire_before_exit_app; [| apply Forall_map, Forall_forall; intros; discriminate].
    rewrite has_acquire_in_seq by lia. rewrite !Bool.orb_true_r. reflexivity.
  - apply Forall_forall. intros op Hin. apply in_concat in Hin as [blk [Hblk Hop]].
    apply in_map_iff in Hblk as [t [<- Ht]]. unfold tile_block in Hop.
    apply in_app_or in Hop as [Hp1 | Hp2].
    + cbn [In] in Hp1. intuition (subst; discriminate).
    + destruct (t mod W =? p); [| contradiction].
      repeat match goal with H : In op (_ ++ _) |- _ => apply in_app_or in H; destruct H as [H | H] end;
      match goal with
      | H : In op (map _ _) |- _ => apply in_map_iff in H as [x [<- _]]; discriminate
      | H : In op _ |- _ => cbn [In] in H; intuition (subst; discriminate)
      end.
Qed.

Lemma grs_has_release_tile : forall W T gemm_fn p t,
  t < T ->
  has_release_ge_le_rank grs_rank p t 1 t (grs_prog W T gemm_fn p) = true.
Proof.
  intros W T gemm_fn p t Ht. unfold grs_prog. rewrite has_release_ge_le_rank_app.
  assert (Hgen : forall start len, start <= t < start + len ->
    has_release_ge_le_rank grs_rank p t 1 t (concat (map (tile_block W T gemm_fn p) (seq start len))) = true).
  { intros start len. revert start. induction len as [|len IH]; intros start Hrng; [lia |].
    cbn [seq map concat]. rewrite has_release_ge_le_rank_app.
    destruct (Nat.eqb_spec start t) as [-> | Hne].
    - unfold tile_block, grs_rank. rewrite has_release_ge_le_rank_app. cbn.
      rewrite Nat.eqb_refl, Nat.leb_refl. reflexivity.
    - rewrite IH by lia. apply Bool.orb_true_r. }
  rewrite Hgen by lia. reflexivity.
Qed.

Lemma grs_has_release_exit : forall W T gemm_fn p,
  has_release_ge_le_rank grs_rank p T 1 T (grs_prog W T gemm_fn p) = true.
Proof.
  intros W T gemm_fn p. unfold grs_prog, grs_exit_tail, grs_rank.
  rewrite has_release_ge_le_rank_app. cbn. rewrite Nat.eqb_refl, Nat.leb_refl, Bool.orb_true_r. reflexivity.
Qed.

Lemma grs_peer_writes_tile : forall W T gemm_fn p t acq_p,
  t < T -> 1 <= acq_p t ->
  peer_writes_ordered_before (T + t) acq_p (grs_prog W T gemm_fn p) = true.
Proof.
  intros W T gemm_fn p t acq_p Ht Hacq.
  unfold grs_prog.
  assert (Hno_in_blk : forall t0, t0 <> t ->
    Forall (fun op => op_writes_off (T + t) op = false) (tile_block W T gemm_fn p t0)).
  { intros t0 Hneq. unfold tile_block. apply Forall_app; split.
    - repeat constructor; cbn [op_writes_off existsb]; destruct (Nat.eqb_spec (T + t) (T + t0)); [lia | reflexivity].
    - destruct (t0 mod W =? p); [| constructor].
      apply Forall_app; split; [apply Forall_map, Forall_forall; intros; reflexivity |].
      constructor; [cbn [op_writes_off CWriteLocal existsb]; destruct (Nat.eqb_spec (T + t) (2 * T + t0)); [lia | reflexivity] |].
      apply Forall_map, Forall_forall; intros; cbn [op_writes_off]; destruct (Nat.eqb_spec (2 * T + t0) (T + t)); [lia | reflexivity]. }
  assert (Hno_concat : forall start len, (t < start \/ start + len <= t) ->
    Forall (fun op => op_writes_off (T + t) op = false) (concat (map (tile_block W T gemm_fn p) (seq start len)))).
  { intros start len Hout. apply Forall_forall. intros op Hin.
    apply in_concat in Hin as [blk [Hblk Hop]]. apply in_map_iff in Hblk as [t0 [<- Ht0]].
    apply in_seq in Ht0. exact (proj1 (Forall_forall _ _) (Hno_in_blk t0 ltac:(lia)) op Hop). }
  assert (Hseq_split : seq 0 T = seq 0 t ++ t :: seq (S t) (T - S t)).
  { transitivity (seq 0 (t + (T - t))); [f_equal; lia |].
    rewrite seq_app, seq_split_head by lia. reflexivity. }
  rewrite Hseq_split, map_app, concat_app. cbn [map concat].
  rewrite <- !app_assoc.
  apply peer_writes_ordered_before_app_intro.
  - intros op Hin Hw. exfalso.
    assert (H0t := Hno_concat 0 t (or_intror (Nat.le_refl t))).
    rewrite (proj1 (Forall_forall _ _) H0t op Hin) in Hw. discriminate.
  - unfold tile_block at 1. rewrite <- !app_assoc.
    cbn [app peer_writes_ordered_before op_writes_off existsb].
    rewrite Nat.eqb_refl. cbn [app suffix_releases scope_cross_gpu_validb existsb].
    destruct (Nat.leb_spec 1 (acq_p t)); [cbn [andb] | lia].
    apply peer_writes_ordered_before_no_writes.
    repeat (apply Forall_app; split).
    + destruct (t mod W =? p); [| constructor].
      apply Forall_app; split; [apply Forall_map, Forall_forall; intros; reflexivity |].
      constructor; [cbn [op_writes_off CWriteLocal existsb]; destruct (Nat.eqb_spec (T + t) (2 * T + t)); [lia | reflexivity] |].
      apply Forall_map, Forall_forall; intros; cbn [op_writes_off]; destruct (Nat.eqb_spec (2 * T + t) (T + t)); [lia | reflexivity].
    + apply Hno_concat. left; lia.
    + repeat constructor.
    + apply Forall_map, Forall_forall; intros; reflexivity.
    + repeat constructor.
Qed.

Theorem pipelined_gemm_rs_protocol_ok : forall W T gemm_fn,
  1 <= W -> 1 <= T ->
  mgpu_protocol_ok grs_rank (pipelined_gemm_rs_protocol W T gemm_fn) = true.
Proof.
  intros W T gemm_fn HW HT.
  unfold mgpu_protocol_ok.
  set (P := pipelined_gemm_rs_protocol W T gemm_fn).
  assert (HWp : mp_world_size P = W) by reflexivity.
  assert (HSp : mp_buf_slots P = 3 * T) by reflexivity.
  assert (HCp : mp_num_channels P = T + 1) by reflexivity.
  assert (Hmp : forall p, p < W -> mp_prog P p = grs_prog W T gemm_fn p) by (intros p Hp; apply grs_mp_prog; exact Hp).
  change (mp_world_size P) with W; change (mp_buf_slots P) with (3 * T);
    change (mp_num_channels P) with (T + 1); change (mp_progs P) with (map (grs_prog W T gemm_fn) (seq 0 W)).
  rewrite length_map, length_seq, Nat.eqb_refl.
  destruct (Nat.leb_spec 1 W); [| lia].
  destruct (Nat.leb_spec 1 (3 * T)); [| lia].
  destruct (Nat.leb_spec 1 (T + 1)); [| lia].
  cbn [andb]. apply forallb_forall. intros g Hg. apply in_seq in Hg.
  rewrite Hmp by lia.
  assert (Htiles : forall start len set0 ep rk acq,
    start + len <= T ->
    rk <= start ->
    (forall t, start <= t < start + len -> ep t = 0) ->
    exists set' ep' rk' acq',
      rk' <= start + len /\
      (forall t, start + len <= t -> ep' t = ep t) /\
      check_gpu_ops P grs_rank g (mk_gpu_check_state false set0 ep rk acq false)
        (concat (map (tile_block W T gemm_fn g) (seq start len)) ++ grs_exit_tail W T) =
      check_gpu_ops P grs_rank g (mk_gpu_check_state false set' ep' rk' acq' false) (grs_exit_tail W T)).
  { intros start len. revert start. induction len as [|len IH]; intros start set0 ep rk acq Hle Hrk Hep.
    - exists set0, ep, rk, acq. split; [lia | split; [intros; reflexivity | reflexivity]].
    - cbn [seq map concat]. rewrite <- app_assoc. unfold tile_block at 1. rewrite <- !app_assoc.
      cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
           scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb forallb grs_rank].
      destruct (Nat.ltb_spec start (mp_buf_slots P)); [| rewrite HSp in *; lia].
      destruct (Nat.ltb_spec (T + start) (mp_buf_slots P)); [| rewrite HSp in *; lia].
      cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
           scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb Nat.ltb grs_rank].
      destruct (Nat.ltb_spec start (mp_num_channels P)); [| rewrite HCp in *; lia].
      cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
           scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb Nat.ltb grs_rank].
      unfold bool_upd1. rewrite Hep by lia. rewrite Nat.eqb_refl.
      change (grs_rank g start 1) with start.
      destruct (Nat.leb_spec rk start); [| lia].
      cbn [Nat.ltb Nat.leb andb].
      destruct (start mod W =? g).
      + rewrite <- !app_assoc.
        match goal with
        | |- context[check_gpu_ops P grs_rank g (mk_gpu_check_state false ?s0 ?e0 ?r0 ?a0 false) (_ ++ ?rst)] =>
          destruct (check_ts_acquires P grs_rank g start 1 start 0 W s0 e0 r0 a0 rst
                      ltac:(rewrite HWp; lia) ltac:(rewrite HCp; lia) ltac:(lia))
            as [rk1 [acq1 [Hrk1 [Hacq1 ->]]]]
        end.
        { intros p Hp. rewrite Hmp by lia. split; [reflexivity | apply grs_has_release_tile; lia]. }
        unfold CWriteLocal.
        cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_ep gcs_rank gcs_acq orb negb andb forallb].
        destruct (Nat.ltb_spec (2 * T + start) (mp_buf_slots P)); [| rewrite HSp in *; lia]. cbn [andb].
        rewrite check_ts_remote_adds.
        * match goal with
          | |- context[check_gpu_ops P grs_rank g (mk_gpu_check_state false ?s0 ?e0 ?r0 ?a0 false) _] =>
            destruct (IH (S start) s0 e0 r0 a0 ltac:(lia))
              as [s' [ep' [rk' [acq' [Hrk' [Hep' Heq]]]]]]
          end.
          -- rewrite Hrk1. unfold grs_rank. destruct W; [lia | cbn [Nat.eqb]; lia].
          -- intros t Ht. unfold nat_upd1. destruct (Nat.eqb_spec t start); [lia | apply Hep; lia].
          -- exists s', ep', rk', acq'. split; [lia | split; [| exact Heq]].
             intros t Ht. rewrite Hep' by lia. unfold nat_upd1. destruct (Nat.eqb_spec t start); [lia | reflexivity].
        * rewrite HWp; lia.
        * rewrite HSp; lia.
        * rewrite HSp; lia.
        * rewrite HSp; lia.
        * intros p Hp. split; [| split].
          -- intros _. rewrite Hmp by lia. apply grs_peer_writes_tile; [lia |].
             rewrite Hacq1. destruct (Nat.leb_spec 0 p); destruct (Nat.ltb_spec p (0 + W)); rewrite Nat.eqb_refl; cbn; lia.
          -- intros q Hq _. rewrite Hmp by (rewrite HWp in *; lia).
             apply peer_push_writes_ordered_before_no_writes.
             unfold grs_prog, grs_exit_tail. apply Forall_app; split.
             ++ apply Forall_forall. intros op Hin.
                apply in_concat in Hin as [blk [Hblk Hop]].
                apply in_map_iff in Hblk as [t0 [<- _]].
                unfold tile_block in Hop. apply in_app_or in Hop as [Hp1 | Hp2].
                ** cbn [In] in Hp1. destruct Hp1 as [<- | [<- | [<- | [<- | []]]]]; reflexivity.
                ** destruct (t0 mod W =? q); [| contradiction].
                   apply in_app_or in Hp2 as [Ha1 | Ha2].
                   --- apply in_map_iff in Ha1 as [x [<- _]]. reflexivity.
                   --- destruct Ha2 as [<- | Ha3]; [reflexivity |].
                       apply in_map_iff in Ha3 as [x [<- _]]. reflexivity.
             ++ repeat (apply Forall_app; split);
                  try (apply Forall_map, Forall_forall; intros; reflexivity);
                  repeat constructor.
          -- rewrite suffix_releases_app, existsb_app.
             unfold grs_exit_tail. cbn [app suffix_releases scope_cross_gpu_validb existsb].
             rewrite Hmp by lia. rewrite grs_has_acquire_exit by lia.
             rewrite Bool.orb_true_r. reflexivity.
      + cbn [app].
        match goal with
        | |- context[check_gpu_ops P grs_rank g (mk_gpu_check_state false ?s0 ?e0 ?r0 ?a0 false) _] =>
          destruct (IH (S start) s0 e0 r0 a0 ltac:(lia) ltac:(lia))
            as [s' [ep' [rk' [acq' [Hrk' [Hep' Heq]]]]]]
        end.
        * intros t Ht. unfold nat_upd1. destruct (Nat.eqb_spec t start); [lia | apply Hep; lia].
        * exists s', ep', rk', acq'. split; [lia | split; [| exact Heq]].
          intros t Ht. rewrite Hep' by lia. unfold nat_upd1. destruct (Nat.eqb_spec t start); [lia | reflexivity]. }
  unfold grs_prog, gcs_init.
  destruct (Htiles 0 T (fun _ => true) (fun _ => 0) 0 (fun _ _ => 0) ltac:(lia) ltac:(lia) (fun _ _ => eq_refl))
    as [s' [ep' [rk' [acq' [Hrk' [Hep' ->]]]]]].
  unfold grs_exit_tail.
  cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       scope_cross_gpu_validb bool_upd1 nat_upd1 negb andb grs_rank].
  destruct (Nat.ltb_spec T (mp_num_channels P)); [| rewrite HCp in *; lia].
  cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       scope_cross_gpu_validb bool_upd1 nat_upd1 orb negb andb Nat.ltb grs_rank].
  unfold bool_upd1. rewrite Hep' by lia. rewrite Nat.eqb_refl.
  change (grs_rank g T 1) with T.
  destruct (Nat.leb_spec rk' T); [| lia].
  cbn [Nat.ltb Nat.leb andb].
  match goal with
  | |- context[check_gpu_ops P grs_rank g (mk_gpu_check_state false ?s0 ?e0 ?r0 ?a0 false) (_ ++ ?rst)] =>
    destruct (check_ts_acquires P grs_rank g T 1 T 0 W s0 e0 r0 a0 rst
                ltac:(rewrite HWp; lia) ltac:(rewrite HCp; lia) ltac:(lia))
      as [rke [acqe [_ [_ ->]]]]
  end.
  { intros p Hp. rewrite Hmp by lia. split; [reflexivity | apply grs_has_release_exit]. }
  cbn [app check_gpu_ops gcs_exited gcs_dirty_async negb andb]. reflexivity.
Qed.

Theorem pipelined_gemm_rs_deadlock_free : forall W T gemm_fn m0 tr st rem,
  1 <= W -> 1 <= T ->
  cprog_steps W (3 * T) (coarse_init m0, rem_init (pipelined_gemm_rs_protocol W T gemm_fn)) tr (st, rem) ->
  protocol_done W rem \/
  exists g op st' rem', cprog_step W (3 * T) (st, rem) (g, op) (st', rem').
Proof.
  intros W T gemm_fn m0 tr st rem HW HT Hsteps.
  exact (mgpu_protocol_deadlock_free grs_rank (pipelined_gemm_rs_protocol W T gemm_fn) m0 tr st rem
           (pipelined_gemm_rs_protocol_ok W T gemm_fn HW HT) Hsteps).
Qed.

Theorem pipelined_gemm_rs_terminates : forall W T gemm_fn m0,
  1 <= W -> 1 <= T ->
  exists tr st_fin rem_fin,
    cprog_steps W (3 * T) (coarse_init m0, rem_init (pipelined_gemm_rs_protocol W T gemm_fn)) tr (st_fin, rem_fin) /\
    protocol_done W rem_fin /\
    cs_fault st_fin = false.
Proof.
  intros W T gemm_fn m0 HW HT.
  exact (mgpu_protocol_terminates grs_rank (pipelined_gemm_rs_protocol W T gemm_fn) m0
           (pipelined_gemm_rs_protocol_ok W T gemm_fn HW HT)).
Qed.

(** ** 3. Exact Value Correctness Across ALL Interleavings (ALL [W, T >= 1]) *)

Inductive grs_pc : Type :=
| GProdWrite (t : nat) | GProdFence (t : nat) | GProdSettle (t : nat) | GProdRel (t : nat)
| GConsAcq (t k : nat) | GConsInit (t : nat) | GConsAdd (t k : nat)
| GExitSettle | GExitRel | GExitAcq (k : nat) | GExit | GDone.

Definition grs_tail_from (W T : nat) (gemm_fn : nat -> nat -> nat -> nat) (g t_next : nat) : list coarse_op :=
  concat (map (tile_block W T gemm_fn g) (seq t_next (T - t_next))) ++ grs_exit_tail W T.

Definition grs_rem (W T : nat) (gemm_fn : nat -> nat -> nat -> nat) (g : nat) (pc : grs_pc) : list coarse_op :=
  match pc with
  | GProdWrite t => grs_tail_from W T gemm_fn g t
  | GProdFence t =>
      [CAsyncDrain; CGpuSettle SettleCta t 1; CSysRelease ScopeSys t 1]
      ++ (if t mod W =? g then
            map (fun p => CSysAcquire ScopeSys p t 1) (seq 0 W)
            ++ [CWriteLocal (2 * T + t) 0 false]
            ++ map (fun p => CRemoteAdd p (T + t) (2 * T + t) (2 * T + t)) (seq 0 W)
          else [])
      ++ grs_tail_from W T gemm_fn g (S t)
  | GProdSettle t =>
      [CGpuSettle SettleCta t 1; CSysRelease ScopeSys t 1]
      ++ (if t mod W =? g then
            map (fun p => CSysAcquire ScopeSys p t 1) (seq 0 W)
            ++ [CWriteLocal (2 * T + t) 0 false]
            ++ map (fun p => CRemoteAdd p (T + t) (2 * T + t) (2 * T + t)) (seq 0 W)
          else [])
      ++ grs_tail_from W T gemm_fn g (S t)
  | GProdRel t =>
      [CSysRelease ScopeSys t 1]
      ++ (if t mod W =? g then
            map (fun p => CSysAcquire ScopeSys p t 1) (seq 0 W)
            ++ [CWriteLocal (2 * T + t) 0 false]
            ++ map (fun p => CRemoteAdd p (T + t) (2 * T + t) (2 * T + t)) (seq 0 W)
          else [])
      ++ grs_tail_from W T gemm_fn g (S t)
  | GConsAcq t k =>
      map (fun p => CSysAcquire ScopeSys p t 1) (seq k (W - k))
      ++ [CWriteLocal (2 * T + t) 0 false]
      ++ map (fun p => CRemoteAdd p (T + t) (2 * T + t) (2 * T + t)) (seq 0 W)
      ++ grs_tail_from W T gemm_fn g (S t)
  | GConsInit t =>
      [CWriteLocal (2 * T + t) 0 false]
      ++ map (fun p => CRemoteAdd p (T + t) (2 * T + t) (2 * T + t)) (seq 0 W)
      ++ grs_tail_from W T gemm_fn g (S t)
  | GConsAdd t k =>
      map (fun p => CRemoteAdd p (T + t) (2 * T + t) (2 * T + t)) (seq k (W - k))
      ++ grs_tail_from W T gemm_fn g (S t)
  | GExitSettle => grs_exit_tail W T
  | GExitRel => [CSysRelease ScopeSys T 1] ++ map (fun p => CSysAcquire ScopeSys p T 1) (seq 0 W) ++ [CExit]
  | GExitAcq k => map (fun p => CSysAcquire ScopeSys p T 1) (seq k (W - k)) ++ [CExit]
  | GExit => [CExit]
  | GDone => []
  end.

Definition grs_pc_wf (W T g : nat) (pc : grs_pc) : Prop :=
  match pc with
  | GProdWrite t | GProdFence t | GProdSettle t | GProdRel t => t < T
  | GConsAcq t k | GConsAdd t k => t < T /\ t mod W = g /\ k < W
  | GConsInit t => t < T /\ t mod W = g
  | GExitAcq k => k < W
  | _ => True
  end.

Definition grs_cur_tile (T : nat) (pc : grs_pc) : nat :=
  match pc with
  | GProdWrite t | GProdFence t | GProdSettle t | GProdRel t
  | GConsAcq t _ | GConsInit t | GConsAdd t _ => t
  | GExitSettle | GExitRel | GExitAcq _ | GExit | GDone => T
  end.

Definition grs_written (T : nat) (pc : grs_pc) (t : nat) : Prop :=
  match pc with
  | GProdWrite t0 => t < t0
  | GProdFence t0 | GProdSettle t0 | GProdRel t0 | GConsAcq t0 _ | GConsInit t0 | GConsAdd t0 _ => t <= t0
  | _ => t < T
  end.

Definition grs_released (T : nat) (pc : grs_pc) (t : nat) : Prop :=
  match pc with
  | GProdWrite t0 | GProdFence t0 | GProdSettle t0 | GProdRel t0 => t < t0
  | GConsAcq t0 _ | GConsInit t0 | GConsAdd t0 _ => t <= t0
  | _ => t < T
  end.

Definition grs_inv (W T : nat) (gemm_fn : nat -> nat -> nat -> nat) (m0 : nat -> nat)
    (st : coarse_state) (pcs : nat -> grs_pc) (rem : nat -> list coarse_op) : Prop :=
  (forall g, g < W -> grs_pc_wf W T g (pcs g) /\ rem g = grs_rem W T gemm_fn g (pcs g)) /\
  (forall g t, g < W -> t < T -> cs_mem st (sym_addr (3 * T) g t) = m0 (sym_addr (3 * T) g t)) /\
  (forall g t, g < W -> t < T -> grs_written T (pcs g) t ->
     cs_mem st (sym_addr (3 * T) g (T + t)) = gemm_fn g t (m0 (sym_addr (3 * T) g t))) /\
  (forall g t, g < W -> t < T -> 1 <= cs_sig st g t -> grs_released T (pcs g) t) /\
  (forall g t k, g < W -> pcs g = GConsAcq t k -> forall p, p < k -> 1 <= cs_sig st p t) /\
  (forall g t, g < W -> pcs g = GConsInit t -> forall p, p < W -> 1 <= cs_sig st p t) /\
  (forall g t k, g < W -> pcs g = GConsAdd t k ->
     (forall p, p < W -> 1 <= cs_sig st p t) /\
     cs_mem st (sym_addr (3 * T) g (2 * T + t)) =
       list_sum (map (fun p => gemm_fn p t (m0 (sym_addr (3 * T) p t))) (seq 0 k))) /\
  (forall g t, g < W -> t < T -> t mod W = g -> t < grs_cur_tile T (pcs g) ->
     cs_mem st (sym_addr (3 * T) g (2 * T + t)) =
       list_sum (map (fun p => gemm_fn p t (m0 (sym_addr (3 * T) p t))) (seq 0 W))).

Lemma grs_inv_init : forall W T gemm_fn m0,
  1 <= W -> 1 <= T ->
  grs_inv W T gemm_fn m0 (coarse_init m0) (fun _ => GProdWrite 0)
    (rem_init (pipelined_gemm_rs_protocol W T gemm_fn)).
Proof.
  intros W T gemm_fn m0 HW HT. unfold grs_inv. split.
  - intros g Hg. split; [cbn; lia |].
    unfold rem_init. rewrite grs_mp_prog by exact Hg.
    unfold grs_prog, grs_rem, grs_tail_from. rewrite Nat.sub_0_r. reflexivity.
  - repeat split; intros; cbn in *; try reflexivity; try lia; try contradiction; try discriminate.
Qed.

Lemma grs_inv_step : forall W T gemm_fn m0 st pcs rem g op st' rem',
  1 <= W -> 1 <= T ->
  grs_inv W T gemm_fn m0 st pcs rem ->
  cprog_step W (3 * T) (st, rem) (g, op) (st', rem') ->
  exists pcs', grs_inv W T gemm_fn m0 st' pcs' rem'.
Proof.
  intros W T gemm_fn m0 st pcs rem g op st' rem' HW HT
    [Hrem [Hinp [Hwr [Hrel [Hacq [Hinit [Hadd Hdone]]]]]]] Hstep.
  inversion Hstep as [? ? ? ? rest ? H2 H3 H6]; subst.
  destruct (Hrem g H2) as [Hwf Hrg].
  rewrite H3 in Hrg. unfold grs_inv.
  destruct (pcs g) eqn:Epc; cbn in Hwf.
  - (* GProdWrite t — local-memory-reading async [CLocalPhase] *)
    cbn [grs_rem] in Hrg. unfold grs_tail_from in Hrg.
    rewrite seq_split_head in Hrg by exact Hwf. cbn [seq map concat] in Hrg.
    rewrite <- app_assoc in Hrg. fold (grs_tail_from W T gemm_fn g (S t)) in Hrg.
    unfold tile_block in Hrg. rewrite <- app_assoc in Hrg. cbn [app] in Hrg.
    inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g (GProdFence t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig apply_local_writes existsb] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; try (split; [cbn; lia | reflexivity]); cbn in *;
      try (apply Hrem; assumption);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hinp; assumption);
      try discriminate.
    + destruct (Nat.eqb_spec t0 t) as [-> | ?].
      * rewrite mem_upd_eq. f_equal. unfold local_view. rewrite Nat.eqb_refl. cbn [orb]. apply Hinp; assumption.
      * rewrite mem_upd_neq by solve_sym_neq. apply Hwr; [assumption | assumption | rewrite Epc; cbn; lia].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hwr; assumption.
    + pose proof (Hrel g t0 H2 H0 H1). rewrite Epc in H4; cbn in H4; exact H4.
    + apply Hrel; assumption.
    + eapply Hacq; [| eassumption | assumption]; assumption.
    + eapply Hinit; [| eassumption | assumption]; assumption.
    + destruct (Hadd g0 t0 k H H0) as [Ha Hm].
      destruct (Hrem g0 H) as [Hwf0 _]. rewrite H0 in Hwf0. destruct Hwf0 as [Ht0 _].
      split; [exact Ha | rewrite mem_upd_neq by solve_sym_neq; exact Hm].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hdone; [assumption | assumption | assumption | rewrite Epc; assumption].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hdone; assumption.
  - (* GProdFence t *)
    cbn [grs_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g (GProdSettle t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; try (split; [cbn; lia | reflexivity]); cbn in *;
      try (apply Hrem; assumption); try (apply Hinp; assumption); try discriminate;
      try (apply Hwr; [assumption | assumption | rewrite Epc; assumption]);
      try (apply Hwr; assumption);
      try (let Hr := fresh "Hr" in pose proof (Hrel g t0 H2 ltac:(assumption) ltac:(assumption)) as Hr; rewrite Epc in Hr; exact Hr);
      try (apply Hrel; assumption);
      try (eapply Hacq; [| eassumption | assumption]; assumption);
      try (eapply Hinit; [| eassumption | assumption]; assumption);
      try (apply Hadd; assumption);
      try (apply Hdone; [assumption | assumption | assumption | rewrite Epc; assumption]);
      try (apply Hdone; assumption).
  - (* GProdSettle t *)
    cbn [grs_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    exists (pc_upd pcs g (GProdRel t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end; try (split; [cbn; lia | reflexivity]); cbn in *;
      try (apply Hrem; assumption); try (apply Hinp; assumption); try discriminate;
      try (apply Hwr; [assumption | assumption | rewrite Epc; assumption]);
      try (apply Hwr; assumption);
      try (let Hr := fresh "Hr" in pose proof (Hrel g t0 H2 ltac:(assumption) ltac:(assumption)) as Hr; rewrite Epc in Hr; exact Hr);
      try (apply Hrel; assumption);
      try (eapply Hacq; [| eassumption | assumption]; assumption);
      try (eapply Hinit; [| eassumption | assumption]; assumption);
      try (apply Hadd; assumption);
      try (apply Hdone; [assumption | assumption | assumption | rewrite Epc; assumption]);
      try (apply Hdone; assumption).
  - (* GProdRel t *)
    cbn [grs_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst.
    destruct (Nat.eqb_spec (t mod W) g) as [Hown | Hnotown].
    + exists (pc_upd pcs g (GConsAcq t 0)).
      split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
        repeat match goal with
        | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
        | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
        end;
        try (split; [repeat split; lia | cbn [grs_rem]; rewrite Nat.sub_0_r, <- !app_assoc; reflexivity]);
        try (apply Hrem; assumption); try (apply Hinp; assumption); try discriminate; try lia;
        try (apply Hwr; [assumption | assumption | rewrite Epc; assumption]);
        try (apply Hwr; assumption);
        try (apply Hdone; [assumption | assumption | assumption | rewrite Epc; assumption]);
        try (apply Hdone; assumption).
      * unfold nat_upd2 in *. rewrite Nat.eqb_refl in *. cbn [andb] in *.
        destruct (Nat.eqb_spec t0 t) as [-> | ?]; [cbn; lia |].
        let Hr := fresh "Hr" in pose proof (Hrel g t0 H2 ltac:(assumption) ltac:(assumption)) as Hr;
        rewrite Epc in Hr; cbn in Hr |- *; lia.
      * unfold nat_upd2 in *. match goal with Hneq : ?x <> g |- _ => destruct (Nat.eqb_spec x g); [congruence |] end.
        cbn [andb] in *. apply Hrel; assumption.
      * match goal with Heq : GConsAcq _ 0 = GConsAcq _ _ |- _ => inversion Heq; subst; lia end.
      * eapply Nat.le_trans; [| apply nat_upd2_max_ge]. eapply Hacq; [| eassumption | assumption]; assumption.
      * eapply Nat.le_trans; [| apply nat_upd2_max_ge]. eapply Hinit; [| eassumption | assumption]; assumption.
      * match goal with Ha : pcs ?g0 = GConsAdd ?t0 ?k |- _ =>
          destruct (Hadd g0 t0 k ltac:(assumption) Ha) as [Hs Hm];
          split; [intros p Hp; eapply Nat.le_trans; [apply Hs; exact Hp | apply nat_upd2_max_ge] | exact Hm] end.
    + exists (pc_upd pcs g (if S t <? T then GProdWrite (S t) else GExitSettle)).
      split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
        repeat match goal with
        | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
        | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
        end; try (apply Hrem; assumption); try (apply Hinp; assumption); try (apply Hwr; assumption); try (apply Hdone; assumption).
      * destruct (Nat.ltb_spec (S t) T); [split; [cbn; lia | reflexivity] |
          split; [exact I | cbn [grs_rem]; unfold grs_tail_from; replace (T - S t) with 0 by lia; reflexivity]].
      * apply Hwr; [exact H2 | assumption | rewrite Epc; cbn; destruct (Nat.ltb_spec (S t) T); cbn in *; lia].
      * unfold nat_upd2 in *. rewrite Nat.eqb_refl in *. cbn [andb] in *.
        destruct (Nat.ltb_spec (S t) T); cbn;
          destruct (Nat.eqb_spec t0 t) as [-> | ?]; try lia;
          let Hr := fresh "Hr" in pose proof (Hrel g t0 H2 ltac:(assumption) ltac:(assumption)) as Hr;
          rewrite Epc in Hr; cbn in Hr; lia.
      * unfold nat_upd2 in *. match goal with Hneq : ?x <> g |- _ => destruct (Nat.eqb_spec x g); [congruence |] end.
        cbn [andb] in *. apply Hrel; assumption.
      * destruct (Nat.ltb_spec (S t) T); discriminate.
      * eapply Nat.le_trans; [| apply nat_upd2_max_ge]. eapply Hacq; [| eassumption | assumption]; assumption.
      * destruct (Nat.ltb_spec (S t) T); discriminate.
      * eapply Nat.le_trans; [| apply nat_upd2_max_ge]. eapply Hinit; [| eassumption | assumption]; assumption.
      * destruct (Nat.ltb_spec (S t) T); discriminate.
      * match goal with Ha : pcs ?g0 = GConsAdd ?t0 ?k |- _ =>
          destruct (Hadd g0 t0 k ltac:(assumption) Ha) as [Hs Hm];
          split; [intros p Hp; eapply Nat.le_trans; [apply Hs; exact Hp | apply nat_upd2_max_ge] | exact Hm] end.
      * apply Hdone; [exact H2 | assumption | assumption |].
        rewrite Epc; cbn. destruct (Nat.ltb_spec (S t) T); cbn in *;
          destruct (Nat.eqb_spec t0 t); subst; try congruence; lia.
  - (* GConsAcq t k *)
    destruct Hwf as [Ht [Hown Hk]].
    cbn [grs_rem] in Hrg. rewrite seq_split_head in Hrg by exact Hk. cbn [map app] in Hrg.
    inversion Hrg; subst op rest. inversion H6; subst st'.
    exists (pc_upd pcs g (if S k <? W then GConsAcq t (S k) else GConsInit t)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption); try (apply Hinp; assumption); try (apply Hwr; assumption); try (apply Hrel; assumption);
      try (eapply Hacq; [| eassumption | assumption]; assumption);
      try (eapply Hinit; [| eassumption | assumption]; assumption);
      try (apply Hadd; assumption); try (apply Hdone; assumption).
    + destruct (Nat.ltb_spec (S k) W); [split; [repeat split; (assumption || lia) | reflexivity] |
        split; [split; assumption | replace (W - S k) with 0 by lia; reflexivity]].
    + apply Hwr; [exact H2 | assumption | rewrite Epc; destruct (Nat.ltb_spec (S k) W); assumption].
    + let Hr := fresh "Hr" in pose proof (Hrel g t0 H2 ltac:(assumption) ltac:(assumption)) as Hr;
      rewrite Epc in Hr; destruct (Nat.ltb_spec (S k) W); exact Hr.
    + destruct (Nat.ltb_spec (S k) W); [match goal with Heq : GConsAcq _ _ = GConsAcq _ _ |- _ => inversion Heq; subst t0 k0 end | discriminate].
      destruct (Nat.eqb_spec p k) as [-> | ?]; [assumption | apply (Hacq g t k H2 Epc p ltac:(lia))].
    + destruct (Nat.ltb_spec (S k) W); [discriminate | match goal with Heq : GConsInit _ = GConsInit _ |- _ => inversion Heq; subst t0 end].
      destruct (Nat.eqb_spec p k) as [-> | ?]; [assumption | apply (Hacq g t k H2 Epc p ltac:(lia))].
    + destruct (Nat.ltb_spec (S k) W); discriminate.
    + apply Hdone; [exact H2 | assumption | assumption | rewrite Epc; destruct (Nat.ltb_spec (S k) W); assumption].
  - (* GConsInit t *)
    destruct Hwf as [Ht Hown].
    cbn [grs_rem] in Hrg. unfold CWriteLocal in Hrg. inversion Hrg; subst op rest. inversion H6; subst st'.
    exists (pc_upd pcs g (GConsAdd t 0)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig apply_local_writes] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [repeat split; (assumption || lia) | cbn [grs_rem]; rewrite Nat.sub_0_r; reflexivity]);
      try (apply Hrem; assumption);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hinp; assumption);
      try discriminate;
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hwr; [exact H2 | assumption | rewrite Epc; assumption]);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hwr; assumption);
      try (let Hr := fresh "Hr" in pose proof (Hrel g t0 H2 ltac:(assumption) ltac:(assumption)) as Hr; rewrite Epc in Hr; exact Hr);
      try (apply Hrel; assumption);
      try (eapply Hacq; [| eassumption | assumption]; assumption);
      try (eapply Hinit; [| eassumption | assumption]; assumption);
      try (cbn [grs_cur_tile] in *; rewrite mem_upd_neq by solve_sym_neq; apply Hdone; [exact H2 | assumption | assumption | rewrite Epc; assumption]);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hdone; assumption).
    + match goal with Heq : GConsAdd _ 0 = GConsAdd _ _ |- _ => inversion Heq; subst t0 k end.
      split; [apply (Hinit g t H2 Epc) | apply mem_upd_eq].
    + match goal with Ha : pcs ?g0 = GConsAdd ?t0 ?k |- _ =>
        destruct (Hadd g0 t0 k ltac:(assumption) Ha) as [Hs Hm];
        destruct (Hrem g0 ltac:(assumption)) as [Hwf0 _]; rewrite Ha in Hwf0; destruct Hwf0 as [Ht0 _];
        split; [exact Hs | rewrite mem_upd_neq by solve_sym_neq; exact Hm] end.
  - (* GConsAdd t k *)
    destruct Hwf as [Ht [Hown Hk]].
    cbn [grs_rem] in Hrg. rewrite seq_split_head in Hrg by exact Hk. cbn [map app] in Hrg.
    inversion Hrg; subst op rest. inversion H6; subst st'.
    destruct (Hadd g t k H2 Epc) as [Hall_sig Hacc].
    assert (Hk_val : cs_mem st (sym_addr (3 * T) k (T + t)) = gemm_fn k t (m0 (sym_addr (3 * T) k t))).
    { apply Hwr; [exact Hk | exact Ht |].
      pose proof (Hrel k t Hk Ht (Hall_sig k Hk)). destruct (pcs k); cbn in *; lia. }
    exists (pc_upd pcs g (if S k <? W then GConsAdd t (S k) else if S t <? T then GProdWrite (S t) else GExitSettle)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hinp; assumption);
      try (rewrite mem_upd_neq by solve_sym_neq; apply Hwr; assumption);
      try (apply Hrel; assumption);
      try (eapply Hacq; [| eassumption | assumption]; assumption);
      try (eapply Hinit; [| eassumption | assumption]; assumption).
    + destruct (Nat.ltb_spec (S k) W); [split; [repeat split; (assumption || lia) | reflexivity] |].
      destruct (Nat.ltb_spec (S t) T);
        [split; [cbn; lia | replace (W - S k) with 0 by lia; reflexivity]
        | split; [exact I | replace (W - S k) with 0 by lia; cbn [grs_rem]; unfold grs_tail_from; replace (T - S t) with 0 by lia; reflexivity]].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hwr; [exact H2 | assumption |].
      rewrite Epc; cbn. destruct (Nat.ltb_spec (S k) W); [assumption | destruct (Nat.ltb_spec (S t) T); cbn in *; lia].
    + let Hr := fresh "Hr" in pose proof (Hrel g t0 H2 ltac:(assumption) ltac:(assumption)) as Hr;
      rewrite Epc in Hr; cbn in Hr;
      destruct (Nat.ltb_spec (S k) W); [exact Hr | destruct (Nat.ltb_spec (S t) T); cbn; lia].
    + destruct (Nat.ltb_spec (S k) W); [discriminate | destruct (Nat.ltb_spec (S t) T); discriminate].
    + destruct (Nat.ltb_spec (S k) W); [discriminate | destruct (Nat.ltb_spec (S t) T); discriminate].
    + destruct (Nat.ltb_spec (S k) W); [match goal with Heq : GConsAdd _ _ = GConsAdd _ _ |- _ => inversion Heq; subst t0 k0 end | destruct (Nat.ltb_spec (S t) T); discriminate].
      split; [exact Hall_sig | rewrite mem_upd_eq; change (T + (T + 0)) with (2 * T); rewrite Hacc, Hk_val, list_sum_map_seq_S; reflexivity].
    + match goal with Ha : pcs ?g0 = GConsAdd ?t0 ?k0 |- _ =>
        destruct (Hadd g0 t0 k0 ltac:(assumption) Ha) as [Hs Hm];
        destruct (Hrem g0 ltac:(assumption)) as [Hwf0 _]; rewrite Ha in Hwf0; destruct Hwf0 as [Ht0 _];
        split; [exact Hs | rewrite mem_upd_neq by solve_sym_neq; exact Hm] end.
    + destruct (Nat.eqb_spec t0 t) as [-> | Hne].
      * destruct (Nat.ltb_spec (S k) W); [cbn in *; lia |].
        assert (W = S k) by lia. subst W. rewrite mem_upd_eq; change (T + (T + 0)) with (2 * T); rewrite Hacc, Hk_val, list_sum_map_seq_S. reflexivity.
      * rewrite mem_upd_neq by solve_sym_neq. apply Hdone; [exact H2 | assumption | assumption |].
        rewrite Epc; cbn. destruct (Nat.ltb_spec (S k) W); [assumption | destruct (Nat.ltb_spec (S t) T); cbn in *; lia].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hdone; assumption.
  - (* GExitSettle *)
    cbn [grs_rem] in Hrg. unfold grs_exit_tail in Hrg. inversion Hrg; subst op rest. inversion H6; subst st'.
    exists (pc_upd pcs g GExitRel).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption); try (apply Hinp; assumption); try discriminate;
      try (apply Hwr; [exact H2 | assumption | rewrite Epc; assumption]); try (apply Hwr; assumption);
      try (let Hr := fresh "Hr" in pose proof (Hrel g t H2 ltac:(assumption) ltac:(assumption)) as Hr; rewrite Epc in Hr; exact Hr);
      try (apply Hrel; assumption);
      try (eapply Hacq; [| eassumption | assumption]; assumption);
      try (eapply Hinit; [| eassumption | assumption]; assumption);
      try (apply Hadd; assumption);
      try (apply Hdone; [exact H2 | assumption | assumption | rewrite Epc; assumption]);
      try (apply Hdone; assumption).
  - (* GExitRel *)
    cbn [grs_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst st'.
    exists (pc_upd pcs g (GExitAcq 0)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | cbn [grs_rem]; rewrite Nat.sub_0_r; reflexivity]);
      try (apply Hrem; assumption); try (apply Hinp; assumption); try discriminate;
      try (apply Hwr; [exact H2 | assumption | rewrite Epc; assumption]); try (apply Hwr; assumption);
      try (apply Hdone; [exact H2 | assumption | assumption | rewrite Epc; assumption]);
      try (apply Hdone; assumption).
    + unfold nat_upd2 in *. rewrite Nat.eqb_refl in *. destruct (Nat.eqb_spec t T); [lia |].
      cbn [andb] in *.
      let Hr := fresh "Hr" in pose proof (Hrel g t H2 ltac:(assumption) ltac:(assumption)) as Hr;
      rewrite Epc in Hr; exact Hr.
    + unfold nat_upd2 in *. match goal with Hneq : ?x <> g |- _ => destruct (Nat.eqb_spec x g); [congruence |] end.
      cbn [andb] in *. apply Hrel; assumption.
    + eapply Nat.le_trans; [| apply nat_upd2_max_ge]. eapply Hacq; [| eassumption | assumption]; assumption.
    + eapply Nat.le_trans; [| apply nat_upd2_max_ge]. eapply Hinit; [| eassumption | assumption]; assumption.
    + match goal with Ha : pcs ?g0 = GConsAdd ?t0 ?k |- _ =>
        destruct (Hadd g0 t0 k ltac:(assumption) Ha) as [Hs Hm];
        split; [intros p Hp; eapply Nat.le_trans; [apply Hs; exact Hp | apply nat_upd2_max_ge] | exact Hm] end.
  - (* GExitAcq k *)
    cbn [grs_rem] in Hrg. rewrite seq_split_head in Hrg by exact Hwf. cbn [map app] in Hrg.
    inversion Hrg; subst op rest. inversion H6; subst st'.
    exists (pc_upd pcs g (if S k <? W then GExitAcq (S k) else GExit)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption); try (apply Hinp; assumption);
      try (apply Hwr; [exact H2 | assumption | rewrite Epc; destruct (Nat.ltb_spec (S k) W); assumption]);
      try (apply Hwr; assumption);
      try (let Hr := fresh "Hr" in pose proof (Hrel g t H2 ltac:(assumption) ltac:(assumption)) as Hr; rewrite Epc in Hr; destruct (Nat.ltb_spec (S k) W); exact Hr);
      try (apply Hrel; assumption);
      try (destruct (Nat.ltb_spec (S k) W); discriminate);
      try (eapply Hacq; [| eassumption | assumption]; assumption);
      try (eapply Hinit; [| eassumption | assumption]; assumption);
      try (apply Hadd; assumption);
      try (apply Hdone; [exact H2 | assumption | assumption | rewrite Epc; destruct (Nat.ltb_spec (S k) W); assumption]);
      try (apply Hdone; assumption).
    destruct (Nat.ltb_spec (S k) W); [split; [cbn; lia | reflexivity] | split; [exact I | replace (W - S k) with 0 by lia; reflexivity]].
  - (* GExit *)
    cbn [grs_rem] in Hrg. inversion Hrg; subst op rest. inversion H6; subst st'.
    exists (pc_upd pcs g GDone).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption); try (apply Hinp; assumption); try discriminate;
      try (apply Hwr; [exact H2 | assumption | rewrite Epc; assumption]); try (apply Hwr; assumption);
      try (let Hr := fresh "Hr" in pose proof (Hrel g t H2 ltac:(assumption) ltac:(assumption)) as Hr; rewrite Epc in Hr; exact Hr);
      try (apply Hrel; assumption);
      try (eapply Hacq; [| eassumption | assumption]; assumption);
      try (eapply Hinit; [| eassumption | assumption]; assumption);
      try (apply Hadd; assumption);
      try (apply Hdone; [exact H2 | assumption | assumption | rewrite Epc; assumption]);
      try (apply Hdone; assumption).
  - (* GDone *)
    cbn [grs_rem] in Hrg. discriminate.
Qed.

Theorem pipelined_gemm_rs_correct_all_WT : forall W T gemm_fn m0 tr st_fin rem_fin,
  1 <= W -> 1 <= T ->
  cprog_steps W (3 * T)
    (coarse_init m0, rem_init (pipelined_gemm_rs_protocol W T gemm_fn))
    tr (st_fin, rem_fin) ->
  protocol_done W rem_fin ->
  cs_fault st_fin = false /\
  (forall t, t < T ->
     cs_mem st_fin (sym_addr (3 * T) (t mod W) (2 * T + t)) =
     list_sum (map (fun p => gemm_fn p t (m0 (sym_addr (3 * T) p t))) (seq 0 W))).
Proof.
  intros W T gemm_fn m0 tr st_fin rem_fin HW HT Hsteps Hdone.
  split.
  - eapply mgpu_protocol_fault_free; [apply pipelined_gemm_rs_protocol_ok; [exact HW | exact HT] | exact Hsteps].
  - assert (Hinv : exists pcs, grs_inv W T gemm_fn m0 st_fin pcs rem_fin).
    { eapply cprog_steps_inv with (Inv := fun s r => exists pcs, grs_inv W T gemm_fn m0 s pcs r);
        [eexists; apply grs_inv_init; [exact HW | exact HT]
        | intros s r g op s' r' [pcs0 H0] Hs; eapply grs_inv_step; eassumption
        | exact Hsteps]. }
    destruct Hinv as [pcs [Hrem [_ [_ [_ [_ [_ [_ Hgdone]]]]]]]].
    intros t Ht. assert (Hmod : t mod W < W) by (apply Nat.mod_upper_bound; lia).
    apply Hgdone; [exact Hmod | exact Ht | reflexivity |].
    destruct (Hrem (t mod W) Hmod) as [Hwf Hrg].
    rewrite (Hdone (t mod W) Hmod) in Hrg.
    destruct (pcs (t mod W)); cbn in Hwf, Hrg; try discriminate;
      try (unfold grs_tail_from in Hrg; rewrite seq_split_head in Hrg by exact Hwf; cbn in Hrg; discriminate);
      try (rewrite seq_split_head in Hrg by exact Hwf; cbn in Hrg; discriminate);
      try (match type of Hwf with _ /\ _ /\ _ => destruct Hwf as [_ [_ Hk]]; rewrite seq_split_head in Hrg by exact Hk; cbn in Hrg; discriminate end);
      cbn; exact Ht.
Qed.

(** End-to-End Device Refinement Theorem for Tile-Pipelined GEMM + ReduceScatter on Hopper:
    Composes [h100_nvlink_sync_conformance] (using [ClauseTmaAsyncSys])
    + [mgpu_protocol_ok_implies_semantic_ok] + [pipelined_gemm_rs_protocol_ok]
    + [pipelined_gemm_rs_correct_all_WT]. *)
Theorem pipelined_gemm_rs_h100_device_refines_spec : forall device L W T gemm_fn m0 m_final,
  1 <= W -> 1 <= T ->
  ml_world_size L = W ->
  ml_buf_slots L = 3 * T ->
  ml_num_channels L = T + 1 ->
  multigpu_signal_contract L ->
  h100_nvlink_sync_conformance device ->
  device L m0 (pipelined_gemm_rs_protocol W T gemm_fn) m_final ->
  forall t, t < T ->
    m_final (sym_addr (3 * T) (t mod W) (2 * T + t)) =
    list_sum (map (fun p => gemm_fn p t (m0 (sym_addr (3 * T) p t))) (seq 0 W)).
Proof.
  intros device L W T gemm_fn m0 m_final HW HT HLW HLS HLC Hsig [_ Hconf_tma] Hdev t Ht.
  destruct (Hconf_tma L m0 (pipelined_gemm_rs_protocol W T gemm_fn) m_final HLW HLS HLC Hsig
              (mgpu_protocol_ok_implies_semantic_ok grs_rank _ (pipelined_gemm_rs_protocol_ok W T gemm_fn HW HT))
              I Hdev)
    as [tr [st_fin [rem_fin [Hsteps [Hdone Hmem]]]]].
  destruct (pipelined_gemm_rs_correct_all_WT W T gemm_fn m0 tr st_fin rem_fin HW HT Hsteps Hdone) as [_ Hsum].
  assert (Hmod : t mod W < W) by (apply Nat.mod_upper_bound; lia).
  cbn [mp_world_size mp_buf_slots pipelined_gemm_rs_protocol] in Hmem. rewrite Hmem by lia. apply Hsum; exact Ht.
Qed.
