(** * Verified Symbolic Recursive-Doubling Tree/Butterfly AllReduce Protocol (ALL [W = 2^k, k >= 1])

    Standalone Layer 1 collective protocol built on [MultiGpuProtocolChecker]
    implementing an [O(log W)]-round recursive-doubling hypercube/butterfly AllReduce:
    - World size [W = 2^k] ([k >= 1]), [S = k + 1] buffer slots per GPU, [C = 1] sync channel.
    - Phase 0: each GPU [g < 2^k] writes its initial value [init_val g] into slot [0],
      settles ([SettleGrid]), and releases channel [0] epoch [1].
    - Rounds [s = 0 .. k - 1]: GPU [g] pairs with hypercube neighbor
      [peer := Nat.lxor g (2 ^ s)], acquires [(peer, ch=0, ep=s+1)], performs
      [CRemoteAdd peer s s (s + 1)], settles ([SettleGrid]), and releases
      channel [0] epoch [s + 2].
    - Exit tail: GPU [g] acquires [(Nat.lxor g (2 ^ s), ch=0, ep=k+1)] from each of
      its [k] hypercube neighbors [s = 0 .. k - 1] before [CExit].

    Every slot [s <= k] on GPU [g] is written at most once and holds the exact
    [s]-dimensional subcube sum around [g]; at exit, slot [k] on EVERY rank [g < 2^k]
    holds the exact global sum [list_sum (map init_val (seq 0 (2 ^ k)))] across
    ALL interleavings.

    Proves (zero custom axioms, zero [Admitted]):
    - [tree_allreduce_protocol_ok] & [tree_allreduce_protocol_no_async]
    - [tree_allreduce_deadlock_free] & [tree_allreduce_terminates]
    - [tree_allreduce_correct_pow2]
    - [tree_allreduce_a100_device_refines_spec] *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Sorting.Permutation Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Analyses.collective Require Import MultiGpuProtocolChecker.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Hypercube / Bitwise XOR Arithmetic Helpers *)

Lemma pow2_pos : forall k, 1 <= 2 ^ k.
Proof.
  induction k as [|k IH]; cbn; lia.
Qed.

Lemma pow2_ge2 : forall k, 1 <= k -> 2 <= 2 ^ k.
Proof.
  intros k Hk. destruct k as [|k']; [lia |].
  pose proof (pow2_pos k'). cbn [Nat.pow]. lia.
Qed.

Lemma testbit_high_lt_pow2 : forall a k i,
  a < 2 ^ k -> k <= i -> Nat.testbit a i = false.
Proof.
  intros a k i Ha Hle.
  destruct (Nat.eq_dec a 0) as [-> | Hnz]; [apply Nat.bits_0 |].
  apply Nat.bits_above_log2.
  assert (Hlog : Nat.log2 a < k) by (apply Nat.log2_lt_pow2; lia).
  lia.
Qed.

Lemma lt_pow2_of_testbit_high : forall a k,
  (forall i, k <= i -> Nat.testbit a i = false) ->
  a < 2 ^ k.
Proof.
  intros a k Hhi.
  destruct (Nat.eq_dec a 0) as [-> | Hnz]; [pose proof (pow2_pos k); lia |].
  apply Nat.log2_lt_pow2; [lia |].
  destruct (Nat.lt_ge_cases (Nat.log2 a) k) as [Hlt | Hge]; [exact Hlt |].
  exfalso.
  pose proof (Nat.bit_log2 a Hnz) as Hbit.
  rewrite (Hhi (Nat.log2 a) Hge) in Hbit. discriminate.
Qed.

Lemma lxor_lt_pow2 : forall k a b,
  a < 2 ^ k -> b < 2 ^ k -> Nat.lxor a b < 2 ^ k.
Proof.
  intros k a b Ha Hb.
  apply lt_pow2_of_testbit_high.
  intros i Hi.
  rewrite Nat.lxor_spec.
  rewrite (testbit_high_lt_pow2 a k i Ha Hi).
  rewrite (testbit_high_lt_pow2 b k i Hb Hi).
  reflexivity.
Qed.

Lemma pow2_lt_pow2 : forall s k,
  s < k -> 2 ^ s < 2 ^ k.
Proof.
  intros s k Hlt. apply Nat.pow_lt_mono_r; lia.
Qed.

Lemma lxor_pow2_neq : forall g s,
  Nat.lxor g (2 ^ s) <> g.
Proof.
  intros g s Heq.
  assert (Hbit : Nat.testbit (Nat.lxor g (2 ^ s)) s = Nat.testbit g s) by (f_equal; exact Heq).
  rewrite Nat.lxor_spec, Nat.pow2_bits_true in Hbit.
  destruct (Nat.testbit g s); discriminate.
Qed.

Lemma lxor_involutive_r : forall a b,
  Nat.lxor (Nat.lxor a b) b = a.
Proof.
  intros a b. rewrite Nat.lxor_assoc, Nat.lxor_nilpotent, Nat.lxor_0_r. reflexivity.
Qed.

Lemma lxor_involutive_l : forall a b,
  Nat.lxor a (Nat.lxor a b) = b.
Proof.
  intros a b. rewrite <- Nat.lxor_assoc, Nat.lxor_nilpotent, Nat.lxor_0_l. reflexivity.
Qed.

Lemma lxor_inj_l : forall a x y,
  Nat.lxor a x = Nat.lxor a y -> x = y.
Proof.
  intros a x y Heq.
  rewrite <- (lxor_involutive_l a x), <- (lxor_involutive_l a y), Heq. reflexivity.
Qed.

Lemma lxor_pow2_add : forall s m,
  m < 2 ^ s -> Nat.lxor (2 ^ s) m = 2 ^ s + m.
Proof.
  intros s m Hm. symmetry.
  apply Nat.add_nocarry_lxor.
  apply Nat.bits_inj. intro i.
  rewrite Nat.land_spec, Nat.bits_0.
  destruct (Nat.eq_dec i s) as [-> | Hne].
  - rewrite (testbit_high_lt_pow2 m s s Hm (Nat.le_refl s)).
    rewrite Bool.andb_false_r. reflexivity.
  - rewrite Nat.pow2_bits_false by (intro H; apply Hne; symmetry; exact H).
    reflexivity.
Qed.

(** ** 2. Subcube Sum & Hypercube Permutation Invariance *)

Definition subcube_sum (init_val : nat -> nat) (g s : nat) : nat :=
  list_sum (map (fun m => init_val (Nat.lxor g m)) (seq 0 (2 ^ s))).

Lemma subcube_sum_0 : forall init_val g,
  subcube_sum init_val g 0 = init_val g.
Proof.
  intros init_val g. unfold subcube_sum. cbn.
  rewrite Nat.lxor_0_r. lia.
Qed.

Lemma subcube_sum_S : forall init_val g s,
  subcube_sum init_val g (S s) =
  subcube_sum init_val g s + subcube_sum init_val (Nat.lxor g (2 ^ s)) s.
Proof.
  intros init_val g s. unfold subcube_sum.
  replace (2 ^ S s) with (2 ^ s + 2 ^ s) by (cbn [Nat.pow]; lia).
  rewrite seq_app, map_app, list_sum_app. f_equal.
  f_equal.
  assert (Hseq : seq (0 + 2 ^ s) (2 ^ s) = map (fun m => 2 ^ s + m) (seq 0 (2 ^ s))).
  { cbn [Nat.add].
    assert (Hgen : forall start len,
      seq (2 ^ s + start) len = map (fun m => 2 ^ s + m) (seq start len)).
    { intros start len. revert start. induction len as [|len IH]; intro start; cbn; [reflexivity |].
      f_equal. replace (S (2 ^ s + start)) with (2 ^ s + S start) by lia. apply IH. }
    replace (2 ^ s) with (2 ^ s + 0) at 1 by lia. apply Hgen. }
  rewrite Hseq, map_map.
  apply map_ext_in. intros m Hm.
  apply in_seq in Hm.
  rewrite <- lxor_pow2_add by lia.
  rewrite Nat.lxor_assoc. reflexivity.
Qed.

Lemma list_sum_perm : forall l1 l2,
  Permutation l1 l2 -> list_sum l1 = list_sum l2.
Proof.
  intros l1 l2 Hp. induction Hp; cbn; lia.
Qed.

Lemma NoDup_map_inj : forall {A B : Type} (f : A -> B) (l : list A),
  (forall x y, f x = f y -> x = y) ->
  NoDup l -> NoDup (map f l).
Proof.
  intros A B f l Hinj Hnd. induction Hnd; cbn; constructor; [| exact IHHnd].
  intro Hin. apply in_map_iff in Hin as [y [Heq Hy]].
  apply Hinj in Heq. subst. contradiction.
Qed.

Lemma subcube_sum_full : forall k init_val g,
  g < 2 ^ k ->
  subcube_sum init_val g k = list_sum (map init_val (seq 0 (2 ^ k))).
Proof.
  intros k init_val g Hg. unfold subcube_sum.
  replace (map (fun m => init_val (Nat.lxor g m)) (seq 0 (2 ^ k)))
    with (map init_val (map (fun m => Nat.lxor g m) (seq 0 (2 ^ k))))
    by (rewrite map_map; reflexivity).
  apply list_sum_perm, Permutation_map.
  apply NoDup_Permutation.
  - apply NoDup_map_inj.
    + intros x y Hxy. eapply lxor_inj_l; exact Hxy.
    + apply NoDup_seq.
  - apply NoDup_seq.
  - intro x. split; intro Hin.
    + apply in_map_iff in Hin as [m [<- Hm]].
      apply in_seq in Hm. apply in_seq.
      split; [lia | apply lxor_lt_pow2; lia].
    + apply in_seq in Hin.
      apply in_map_iff. exists (Nat.lxor g x).
      split; [apply lxor_involutive_l |].
      apply in_seq. split; [lia | apply lxor_lt_pow2; lia].
Qed.

(** ** 3. Protocol Definition *)

Definition tree_round_ops (g s : nat) : list coarse_op :=
  let peer := Nat.lxor g (2 ^ s) in
  [CSysAcquire ScopeSys peer 0 (s + 1);
   CRemoteAdd peer s s (s + 1);
   CGpuSettle SettleGrid 0 (s + 2);
   CSysRelease ScopeSys 0 (s + 2)].

Definition tree_exit_tail (k g : nat) : list coarse_op :=
  map (fun s => CSysAcquire ScopeSys (Nat.lxor g (2 ^ s)) 0 (k + 1)) (seq 0 k) ++ [CExit].

Definition tree_prog (k : nat) (init_val : nat -> nat) (g : nat) : list coarse_op :=
  [CWriteLocal 0 (init_val g) false;
   CGpuSettle SettleGrid 0 1;
   CSysRelease ScopeSys 0 1]
  ++ concat (map (tree_round_ops g) (seq 0 k))
  ++ tree_exit_tail k g.

Definition tree_allreduce_protocol (k : nat) (init_val : nat -> nat) : mgpu_protocol :=
  mk_mgpu_protocol (2 ^ k) (k + 1) 1 (map (tree_prog k init_val) (seq 0 (2 ^ k))).

Definition tree_rank (_ _ ep : nat) : nat := ep.

Lemma tree_mp_prog : forall k init_val g,
  g < 2 ^ k ->
  mp_prog (tree_allreduce_protocol k init_val) g = tree_prog k init_val g.
Proof.
  intros k init_val g Hg. unfold mp_prog, tree_allreduce_protocol; cbn.
  rewrite nth_indep with (d' := tree_prog k init_val 0)
    by (rewrite length_map, length_seq; exact Hg).
  rewrite map_nth, seq_nth by exact Hg. reflexivity.
Qed.

(** ** 4. Static Checker Verification, No-Async, Deadlock-Freedom & Termination *)

Lemma tree_has_release_round : forall k init_val p s,
  s <= k ->
  has_release_ge_le_rank tree_rank p 0 (s + 1) (s + 1) (tree_prog k init_val p) = true.
Proof.
  intros k init_val p s Hs. unfold tree_prog.
  destruct s as [|s'].
  - cbn. reflexivity.
  - rewrite !has_release_ge_le_rank_app.
    assert (Hgen : forall start len, start <= s' < start + len ->
      has_release_ge_le_rank tree_rank p 0 (S s' + 1) (S s' + 1)
        (concat (map (tree_round_ops p) (seq start len))) = true).
    { intros start len. revert start. induction len as [|len IH]; intros start Hrng; [lia |].
      cbn [seq map concat]. rewrite has_release_ge_le_rank_app.
      destruct (Nat.eqb_spec start s') as [-> | Hne].
      - unfold tree_round_ops, tree_rank.
        cbn [has_release_ge_le_rank scope_cross_gpu_validb andb Nat.eqb].
        replace (s' + 2) with (S s' + 1) by lia.
        rewrite Nat.leb_refl. reflexivity.
      - rewrite IH by lia. apply Bool.orb_true_r. }
    rewrite (Hgen 0 k ltac:(lia)).
    rewrite Bool.orb_true_l, Bool.orb_true_r. reflexivity.
Qed.

Lemma tree_has_acquire_exit_neighbor : forall k init_val g s,
  s < k ->
  has_acquire_before_exit g 0 (k + 1)
    (tree_prog k init_val (Nat.lxor g (2 ^ s))) = true.
Proof.
  intros k init_val g s Hs. unfold tree_prog, tree_exit_tail.
  rewrite !has_acquire_before_exit_app.
  - assert (Hgen : forall start len, start <= s < start + len ->
      has_acquire_before_exit g 0 (k + 1)
        (map (fun r => CSysAcquire ScopeSys (Nat.lxor (Nat.lxor g (2 ^ s)) (2 ^ r)) 0 (k + 1))
             (seq start len)) = true).
    { intros start len. revert start. induction len as [|len IH]; intros start Hrng; [lia |].
      cbn [seq map has_acquire_before_exit scope_cross_gpu_validb andb Nat.eqb].
      destruct (Nat.eqb_spec start s) as [-> | Hne].
      - rewrite lxor_involutive_r, Nat.eqb_refl, Nat.leb_refl. reflexivity.
      - destruct ((Nat.lxor (Nat.lxor g (2 ^ s)) (2 ^ start) =? g) && true && (k + 1 <=? k + 1));
          [reflexivity | apply IH; lia]. }
    rewrite (Hgen 0 k ltac:(lia)). rewrite !Bool.orb_true_l, !Bool.orb_true_r. reflexivity.
  - apply Forall_map, Forall_forall; intros; discriminate.
  - apply Forall_forall. intros op Hin.
    apply in_concat in Hin as [blk [Hblk Hop]].
    apply in_map_iff in Hblk as [r [<- Hr]].
    unfold tree_round_ops in Hop. cbn [In] in Hop.
    intuition (subst; discriminate).
  - repeat (constructor; [discriminate |]); constructor.
Qed.

Lemma tree_suffix_releases_has_final : forall k g start len,
  1 <= k -> start + len = k ->
  existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (tree_prog k (fun _ => 0) 0)) [] = false /\
  (0 < len ->
   In (0, k + 1) (suffix_releases (concat (map (tree_round_ops g) (seq start len))))).
Proof.
  intros k g start len Hk Hsum. split; [reflexivity |].
  intro Hpos.
  assert (Hsplit : seq start len = seq start (len - 1) ++ [k - 1]).
  { replace len with (S (len - 1)) at 1 by lia.
    rewrite seq_S_end. f_equal. f_equal. lia. }
  rewrite Hsplit, map_app, concat_app, suffix_releases_app.
  apply in_or_app. right. cbn [map concat app tree_round_ops suffix_releases scope_cross_gpu_validb].
  left. f_equal. lia.
Qed.

Lemma tree_peer_writes_ordered : forall k init_val p s acq_p,
  s < k -> s + 1 <= acq_p 0 ->
  peer_writes_ordered_before s acq_p (tree_prog k init_val p) = true.
Proof.
  intros k init_val p s acq_p Hs Hacq.
  assert (Hno_round : forall r, r + 1 <> s ->
    Forall (fun op => op_writes_off s op = false) (tree_round_ops p r)).
  { intros r Hne. unfold tree_round_ops.
    repeat constructor; cbn [op_writes_off];
      destruct (Nat.eqb_spec (r + 1) s); [lia | reflexivity]. }
  assert (Hno_concat : forall start len,
    (forall r, start <= r < start + len -> r + 1 <> s) ->
    Forall (fun op => op_writes_off s op = false) (concat (map (tree_round_ops p) (seq start len)))).
  { intros start len Hne. apply Forall_forall. intros op Hin.
    apply in_concat in Hin as [blk [Hblk Hop]].
    apply in_map_iff in Hblk as [r [<- Hr]]. apply in_seq in Hr.
    exact (proj1 (Forall_forall _ _) (Hno_round r (Hne r Hr)) op Hop). }
  assert (Hno_exit : Forall (fun op => op_writes_off s op = false) (tree_exit_tail k p)).
  { unfold tree_exit_tail. apply Forall_app; split;
      [apply Forall_map, Forall_forall; intros; reflexivity | repeat constructor]. }
  unfold tree_prog.
  destruct s as [|s'].
  - (* s = 0: written only by CWriteLocal 0 in Phase 0, followed by CSysRelease ScopeSys 0 1 *)
    cbn [app peer_writes_ordered_before op_writes_off CWriteLocal existsb].
    rewrite Nat.eqb_refl. cbn [app suffix_releases scope_cross_gpu_validb existsb].
    destruct (Nat.leb_spec 1 (acq_p 0)); [| lia].
    cbn [andb].
    apply peer_writes_ordered_before_no_writes.
    apply Forall_app; split; [apply Hno_concat; intros; lia | exact Hno_exit].
  - (* s = S s': written only in round s' by CRemoteAdd peer s' s' (s' + 1), followed by release s' + 2 *)
    assert (Hseq : seq 0 k = seq 0 s' ++ s' :: seq (S s') (k - S s')).
    { transitivity (seq 0 (s' + (k - s'))); [f_equal; lia |].
      rewrite seq_app, seq_split_head by lia. reflexivity. }
    rewrite Hseq, map_app, concat_app. cbn [map concat].
    rewrite <- !app_assoc.
    apply peer_writes_ordered_before_app_intro.
    + intros op Hin Hw. exfalso.
      assert (Hinit_no : Forall (fun op0 => op_writes_off (S s') op0 = false)
        [CWriteLocal 0 (init_val p) false; CGpuSettle SettleGrid 0 1; CSysRelease ScopeSys 0 1]).
      { repeat constructor. }
      rewrite (proj1 (Forall_forall _ _) Hinit_no op Hin) in Hw. discriminate.
    + apply peer_writes_ordered_before_app_intro.
      * intros op Hin Hw. exfalso.
        assert (Hpre := Hno_concat 0 s' ltac:(intros; lia)).
        rewrite (proj1 (Forall_forall _ _) Hpre op Hin) in Hw. discriminate.
      * unfold tree_round_ops at 1.
        cbn [app peer_writes_ordered_before op_writes_off].
        destruct (Nat.eqb_spec (s' + 1) (S s')); [| lia].
        cbn [suffix_releases scope_cross_gpu_validb existsb].
        destruct (Nat.leb_spec (s' + 2) (acq_p 0)); [| lia].
        cbn [andb].
        apply peer_writes_ordered_before_no_writes.
        apply Forall_app; split; [apply Hno_concat; intros; lia | exact Hno_exit].
Qed.

Lemma check_tree_exit_acquires : forall k init_val g start len set0 ep0 rk acq,
  1 <= k -> g < 2 ^ k -> start + len = k ->
  check_gpu_ops (tree_allreduce_protocol k init_val) tree_rank g
    (mk_gpu_check_state false set0 ep0 rk acq false)
    (map (fun s => CSysAcquire ScopeSys (Nat.lxor g (2 ^ s)) 0 (k + 1)) (seq start len) ++ [CExit]) <> None.
Proof.
  intros k init_val g start len. revert start.
  induction len as [|len IH]; intros start set0 ep0 rk acq Hk Hg Hsum.
  - cbn. discriminate.
  - cbn [seq map app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
         scope_cross_gpu_validb andb mp_world_size mp_num_channels tree_allreduce_protocol].
    assert (Hpeer_lt : Nat.lxor g (2 ^ start) < 2 ^ k).
    { apply lxor_lt_pow2; [exact Hg | apply pow2_lt_pow2; lia]. }
    destruct (Nat.ltb_spec (Nat.lxor g (2 ^ start)) (2 ^ k)); [| lia].
    destruct (Nat.ltb_spec 0 1); [| lia].
    destruct (Nat.ltb_spec 0 (k + 1)); [| lia].
    rewrite tree_mp_prog by exact Hpeer_lt.
    change (tree_rank (Nat.lxor g (2 ^ start)) 0 (k + 1)) with (k + 1).
    rewrite (tree_has_release_round k init_val (Nat.lxor g (2 ^ start)) k (Nat.le_refl k)).
    cbn [andb].
    apply IH; lia.
Qed.

Lemma check_tree_rounds : forall k init_val g start len set0 ep0 rk acq,
  1 <= k -> g < 2 ^ k -> start + len = k ->
  ep0 0 = start + 1 ->
  rk <= start + 1 ->
  check_gpu_ops (tree_allreduce_protocol k init_val) tree_rank g
    (mk_gpu_check_state false set0 ep0 rk acq false)
    (concat (map (tree_round_ops g) (seq start len)) ++ tree_exit_tail k g) <> None.
Proof.
  intros k init_val g start len. revert start.
  induction len as [|len IH]; intros start set0 ep0 rk acq Hk Hg Hsum Hep0 Hrk.
  - cbn [seq map concat app]. unfold tree_exit_tail.
    apply check_tree_exit_acquires; lia.
  - cbn [seq map concat]. rewrite <- app_assoc.
    unfold tree_round_ops at 1.
    cbn [app check_gpu_ops gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
         scope_cross_gpu_validb andb negb mp_world_size mp_buf_slots mp_num_channels
         tree_allreduce_protocol].
    assert (Hpeer_lt : Nat.lxor g (2 ^ start) < 2 ^ k).
    { apply lxor_lt_pow2; [exact Hg | apply pow2_lt_pow2; lia]. }
    rewrite (proj2 (Nat.ltb_lt _ _) Hpeer_lt).
    destruct (Nat.ltb_spec 0 1); [| lia].
    destruct (Nat.ltb_spec 0 (start + 1)); [| lia].
    rewrite tree_mp_prog by exact Hpeer_lt.
    change (tree_rank (Nat.lxor g (2 ^ start)) 0 (start + 1)) with (start + 1).
    rewrite (tree_has_release_round k init_val (Nat.lxor g (2 ^ start)) start ltac:(lia)).
    cbn [andb].
    destruct (Nat.ltb_spec start (k + 1)); [| lia].
    destruct (Nat.ltb_spec (start + 1) (k + 1)); [| lia].
    assert (Hneq : (Nat.lxor g (2 ^ start) =? g) = false)
      by (apply Nat.eqb_neq; apply lxor_pow2_neq).
    rewrite Hneq.
    assert (Hdrf : peer_writes_ordered_before start
      (nat_upd2 acq (Nat.lxor g (2 ^ start)) 0 (Nat.max (acq (Nat.lxor g (2 ^ start)) 0) (start + 1))
                (Nat.lxor g (2 ^ start)))
      (tree_prog k init_val (Nat.lxor g (2 ^ start))) = true).
    { apply tree_peer_writes_ordered; [lia |].
      unfold nat_upd2. rewrite !Nat.eqb_refl. cbn. lia. }
    rewrite Hdrf.
    assert (Hmix : forallb (fun q =>
      if q =? g then true
      else peer_push_writes_ordered_before (Nat.lxor g (2 ^ start)) start
             (nat_upd2 acq (Nat.lxor g (2 ^ start)) 0 (Nat.max (acq (Nat.lxor g (2 ^ start)) 0) (start + 1)) q)
             (mp_prog (tree_allreduce_protocol k init_val) q)) (seq 0 (2 ^ k)) = true).
    { apply forallb_forall. intros q Hq. apply in_seq in Hq.
      destruct (Nat.eqb_spec q g); [reflexivity |].
      rewrite tree_mp_prog by lia.
      apply peer_push_writes_ordered_before_no_writes.
      unfold tree_prog, tree_exit_tail.
      repeat (apply Forall_app; split);
        try (apply Forall_map, Forall_forall; intros; reflexivity);
        try repeat constructor.
      apply Forall_forall. intros op Hin.
      apply in_concat in Hin as [blk [Hblk Hop]].
      apply in_map_iff in Hblk as [s0 [<- _]].
      unfold tree_round_ops in Hop. cbn [In] in Hop.
      intuition (subst; reflexivity). }
    rewrite Hmix.
    assert (Hbr : existsb
      (fun '(ch, ep) => has_acquire_before_exit g ch ep (tree_prog k init_val (Nat.lxor g (2 ^ start))))
      (suffix_releases
         (CGpuSettle SettleGrid 0 (start + 2)
          :: CSysRelease ScopeSys 0 (start + 2)
          :: concat (map (tree_round_ops g) (seq (S start) len)) ++ tree_exit_tail k g)) = true).
    { apply existsb_exists. exists (0, k + 1). split.
      - cbn [suffix_releases scope_cross_gpu_validb].
        destruct len as [|len'].
        + left. f_equal. lia.
        + right. rewrite suffix_releases_app. apply in_or_app. left.
          destruct (tree_suffix_releases_has_final k g (S start) (S len') Hk ltac:(lia)) as [_ Hin].
          apply Hin. lia.
      - apply tree_has_acquire_exit_neighbor. lia. }
    rewrite Hbr. cbn [andb].
    destruct (Nat.ltb_spec 0 (start + 2)); [| lia].
    unfold bool_upd1. rewrite Nat.eqb_refl, Hep0.
    destruct (Nat.ltb_spec (start + 1) (start + 2)); [| lia].
    change (tree_rank g 0 (start + 2)) with (start + 2).
    destruct (Nat.leb_spec (Nat.max rk (S (start + 1))) (start + 2)); [| lia].
    cbn [andb].
    apply IH; try lia.
    unfold nat_upd1. rewrite Nat.eqb_refl. lia.
Qed.

Theorem tree_allreduce_protocol_ok : forall k init_val,
  1 <= k ->
  mgpu_protocol_ok tree_rank (tree_allreduce_protocol k init_val) = true.
Proof.
  intros k init_val Hk.
  unfold mgpu_protocol_ok.
  cbn [mp_world_size mp_buf_slots mp_num_channels mp_progs tree_allreduce_protocol].
  pose proof (pow2_ge2 k Hk) as HW.
  rewrite length_map, length_seq, Nat.eqb_refl.
  destruct (Nat.leb_spec 1 (2 ^ k)); [| lia].
  destruct (Nat.leb_spec 1 (k + 1)); [| lia].
  cbn [andb].
  apply forallb_forall. intros g Hg. apply in_seq in Hg.
  rewrite tree_mp_prog by lia.
  unfold tree_prog.
  cbn [app CWriteLocal check_gpu_ops gcs_init gcs_exited gcs_dirty_async gcs_settled_ch gcs_ep gcs_rank gcs_acq
       forallb scope_cross_gpu_validb andb negb mp_world_size mp_buf_slots mp_num_channels
       tree_allreduce_protocol].
  destruct (Nat.ltb_spec 0 (k + 1)); [| lia].
  unfold bool_upd1. change (tree_rank g 0 1) with 1. cbn [Nat.eqb Nat.ltb Nat.leb andb].
  match goal with |- match ?X with Some _ => true | None => false end = true =>
    destruct X eqn:E; [reflexivity |]
  end.
  exfalso. eapply check_tree_rounds in E; [exact E | exact Hk | lia | lia | unfold nat_upd1; rewrite Nat.eqb_refl; lia | lia].
Qed.

Theorem tree_allreduce_protocol_no_async : forall k init_val,
  protocol_no_async (tree_allreduce_protocol k init_val).
Proof.
  intros k init_val g Hg.
  cbn [mp_world_size tree_allreduce_protocol] in Hg.
  rewrite tree_mp_prog by exact Hg.
  unfold tree_prog, ops_no_async.
  apply Forall_app; split; [repeat constructor |].
  apply Forall_app; split.
  - apply Forall_forall. intros op Hin.
    apply in_concat in Hin as [blk [Hblk Hop]].
    apply in_map_iff in Hblk as [s [<- _]].
    unfold tree_round_ops in Hop. cbn [In] in Hop.
    intuition (subst; exact I).
  - unfold tree_exit_tail. apply Forall_app; split;
      [apply Forall_map, Forall_forall; intros; exact I | repeat constructor].
Qed.

Theorem tree_allreduce_deadlock_free : forall k init_val m0 tr st rem,
  1 <= k ->
  cprog_steps (2 ^ k) (k + 1)
    (coarse_init m0, rem_init (tree_allreduce_protocol k init_val)) tr (st, rem) ->
  protocol_done (2 ^ k) rem \/
  exists g op st' rem', cprog_step (2 ^ k) (k + 1) (st, rem) (g, op) (st', rem').
Proof.
  intros k init_val m0 tr st rem Hk Hsteps.
  exact (mgpu_protocol_deadlock_free tree_rank (tree_allreduce_protocol k init_val) m0 tr st rem
           (tree_allreduce_protocol_ok k init_val Hk) Hsteps).
Qed.

Theorem tree_allreduce_terminates : forall k init_val m0,
  1 <= k ->
  exists tr st_fin rem_fin,
    cprog_steps (2 ^ k) (k + 1)
      (coarse_init m0, rem_init (tree_allreduce_protocol k init_val)) tr (st_fin, rem_fin) /\
    protocol_done (2 ^ k) rem_fin /\
    cs_fault st_fin = false.
Proof.
  intros k init_val m0 Hk.
  exact (mgpu_protocol_terminates tree_rank (tree_allreduce_protocol k init_val) m0
           (tree_allreduce_protocol_ok k init_val Hk)).
Qed.

(** ** 5. Functional Correctness Across ALL Interleavings (ALL [k >= 1]) *)

Inductive tree_pc : Type :=
| TInitWrite
| TInitSettle
| TInitRel
| TRoundAcq (s : nat)
| TRoundAdd (s : nat)
| TRoundSettle (s : nat)
| TRoundRel (s : nat)
| TExitAcq (s : nat)
| TExit
| TDone.

Definition tree_pc_wf (k : nat) (pc : tree_pc) : Prop :=
  match pc with
  | TRoundAcq s | TRoundAdd s | TRoundSettle s | TRoundRel s | TExitAcq s => s < k
  | _ => True
  end.

Definition tree_rounds_from (k g s : nat) : list coarse_op :=
  concat (map (tree_round_ops g) (seq s (k - s))) ++ tree_exit_tail k g.

Definition tree_rem (k : nat) (init_val : nat -> nat) (g : nat) (pc : tree_pc) : list coarse_op :=
  match pc with
  | TInitWrite => tree_prog k init_val g
  | TInitSettle =>
      CGpuSettle SettleGrid 0 1 :: CSysRelease ScopeSys 0 1 :: tree_rounds_from k g 0
  | TInitRel =>
      CSysRelease ScopeSys 0 1 :: tree_rounds_from k g 0
  | TRoundAcq s => tree_rounds_from k g s
  | TRoundAdd s =>
      CRemoteAdd (Nat.lxor g (2 ^ s)) s s (s + 1)
      :: CGpuSettle SettleGrid 0 (s + 2)
      :: CSysRelease ScopeSys 0 (s + 2)
      :: tree_rounds_from k g (S s)
  | TRoundSettle s =>
      CGpuSettle SettleGrid 0 (s + 2)
      :: CSysRelease ScopeSys 0 (s + 2)
      :: tree_rounds_from k g (S s)
  | TRoundRel s =>
      CSysRelease ScopeSys 0 (s + 2)
      :: tree_rounds_from k g (S s)
  | TExitAcq s =>
      map (fun r => CSysAcquire ScopeSys (Nat.lxor g (2 ^ r)) 0 (k + 1)) (seq s (k - s)) ++ [CExit]
  | TExit => [CExit]
  | TDone => []
  end.

Definition tree_slot_ready (k s : nat) (pc : tree_pc) : Prop :=
  match pc with
  | TInitWrite => False
  | TInitSettle | TInitRel => s = 0
  | TRoundAcq r | TRoundAdd r => s <= r
  | TRoundSettle r | TRoundRel r => s <= S r
  | TExitAcq _ | TExit | TDone => s <= k
  end.

Definition tree_inv (k : nat) (init_val : nat -> nat) (st : coarse_state)
    (pcs : nat -> tree_pc) (rem : nat -> list coarse_op) : Prop :=
  (forall g, g < 2 ^ k -> tree_pc_wf k (pcs g) /\ rem g = tree_rem k init_val g (pcs g)) /\
  (forall g s, g < 2 ^ k -> s <= k -> tree_slot_ready k s (pcs g) ->
     cs_mem st (sym_addr (k + 1) g s) = subcube_sum init_val g s) /\
  (forall g s, g < 2 ^ k -> s <= k -> s + 1 <= cs_sig st g 0 ->
     tree_slot_ready k s (pcs g)) /\
  (forall g s, g < 2 ^ k -> pcs g = TRoundAdd s ->
     s + 1 <= cs_sig st (Nat.lxor g (2 ^ s)) 0).

Lemma tree_inv_init : forall k init_val m0,
  tree_inv k init_val (coarse_init m0) (fun _ => TInitWrite)
    (rem_init (tree_allreduce_protocol k init_val)).
Proof.
  intros k init_val m0. unfold tree_inv. split_and.
  - intros g Hg. split; [exact I |]. unfold rem_init.
    rewrite tree_mp_prog by exact Hg. reflexivity.
  - intros g s Hg Hs Hr. cbn in Hr. contradiction.
  - intros g s Hg Hs Hsig. cbn in Hsig. lia.
  - intros g s Hg Heq. discriminate.
Qed.

Lemma tree_inv_step : forall k init_val st pcs rem g op st' rem',
  1 <= k ->
  tree_inv k init_val st pcs rem ->
  cprog_step (2 ^ k) (k + 1) (st, rem) (g, op) (st', rem') ->
  exists pcs', tree_inv k init_val st' pcs' rem'.
Proof.
  intros k init_val st pcs rem g op st' rem' Hk [Hrem [Hmem [Hsig Hadd]]] Hstep.
  inversion Hstep as [? ? ? ? rest ? Hg Hrg Hcstep]; subst.
  destruct (Hrem g Hg) as [Hwf Hrg_eq]. rewrite Hrg in Hrg_eq.
  unfold tree_inv.
  destruct (pcs g) eqn:Epc.
  - (* TInitWrite *)
    cbn [tree_rem tree_prog] in Hrg_eq. inversion Hrg_eq; subst op rest.
    inversion Hcstep; subst.
    exists (pc_upd pcs g TInitSettle).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig apply_local_writes] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | unfold tree_rem, tree_rounds_from; rewrite Nat.sub_0_r; reflexivity]);
      try (apply Hrem; assumption); try discriminate.
    + cbn [tree_slot_ready] in *. subst s. rewrite mem_upd_eq, subcube_sum_0. reflexivity.
    + rewrite mem_upd_neq by solve_sym_neq. apply Hmem; assumption.
    + assert (Hsr := Hsig g s ltac:(assumption) ltac:(assumption) ltac:(assumption)).
      rewrite Epc in Hsr. contradiction.
    + apply Hsig; assumption.
    + apply Hadd; assumption.
  - (* TInitSettle *)
    cbn [tree_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g TInitRel).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption); try discriminate.
    + apply Hmem; [exact Hg | assumption | rewrite Epc; assumption].
    + apply Hmem; assumption.
    + pose proof (Hsig g s ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hr.
      rewrite Epc in Hr. exact Hr.
    + apply Hsig; assumption.
    + apply Hadd; assumption.
  - (* TInitRel *)
    cbn [tree_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (TRoundAcq 0)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; lia | reflexivity]); try (apply Hrem; assumption); try discriminate.
    + apply Hmem; [exact Hg | assumption | rewrite Epc; cbn in *; lia].
    + apply Hmem; assumption.
    + unfold nat_upd2 in *. rewrite !Nat.eqb_refl in *. cbn [andb] in *.
      cbn [tree_slot_ready].
      destruct (Nat.le_gt_cases (cs_sig st g 0) 1) as [Hle | Hgt].
      * lia.
      * pose proof (Hsig g s ltac:(assumption) ltac:(assumption) ltac:(lia)) as Hr.
        rewrite Epc in Hr. cbn in Hr. lia.
    + unfold nat_upd2 in *.
      match goal with Hneq : ?x <> g |- _ => destruct (Nat.eqb_spec x g); [congruence |] end.
      cbn [andb] in *. apply Hsig; assumption.
    + eapply Nat.le_trans; [| apply nat_upd2_max_ge]. apply Hadd; assumption.
  - (* TRoundAcq s *)
    cbn [tree_rem] in Hrg_eq. unfold tree_rounds_from in Hrg_eq.
    rewrite seq_split_head in Hrg_eq by exact Hwf.
    cbn [map concat app tree_round_ops] in Hrg_eq.
    inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (TRoundAdd s)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; exact Hwf | reflexivity]); try (apply Hrem; assumption).
    + apply Hmem; [exact Hg | assumption | rewrite Epc; assumption].
    + apply Hmem; assumption.
    + pose proof (Hsig g s0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hr.
      rewrite Epc in Hr. exact Hr.
    + apply Hsig; assumption.
    + match goal with H : TRoundAdd _ = TRoundAdd _ |- _ => inversion H; subst end.
      assumption.
    + apply Hadd; assumption.
  - (* TRoundAdd s *)
    cbn [tree_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    assert (Hpeer_lt : Nat.lxor g (2 ^ s) < 2 ^ k)
      by (apply lxor_lt_pow2; [exact Hg | apply pow2_lt_pow2; exact Hwf]).
    assert (Hsig_peer : s + 1 <= cs_sig st (Nat.lxor g (2 ^ s)) 0)
      by (apply Hadd; [exact Hg | exact Epc]).
    assert (Hval_g : cs_mem st (sym_addr (k + 1) g s) = subcube_sum init_val g s)
      by (apply Hmem; [exact Hg | lia | rewrite Epc; cbn; lia]).
    assert (Hval_p : cs_mem st (sym_addr (k + 1) (Nat.lxor g (2 ^ s)) s) =
                     subcube_sum init_val (Nat.lxor g (2 ^ s)) s).
    { apply Hmem; [exact Hpeer_lt | lia | apply Hsig; [exact Hpeer_lt | lia | exact Hsig_peer]]. }
    exists (pc_upd pcs g (TRoundSettle s)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; exact Hwf | reflexivity]); try (apply Hrem; assumption); try discriminate.
    + cbn [tree_slot_ready] in *.
      destruct (Nat.eqb_spec s0 (s + 1)) as [-> | Hne].
      * rewrite mem_upd_eq, Hval_g, Hval_p.
        replace (s + 1) with (S s) by lia. rewrite subcube_sum_S. reflexivity.
      * rewrite mem_upd_neq by solve_sym_neq.
        apply Hmem; [exact Hg | assumption | rewrite Epc; cbn; lia].
    + rewrite mem_upd_neq by solve_sym_neq. apply Hmem; assumption.
    + pose proof (Hsig g s0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hr.
      rewrite Epc in Hr. cbn in Hr |- *. lia.
    + apply Hsig; assumption.
    + apply Hadd; assumption.
  - (* TRoundSettle s *)
    cbn [tree_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (TRoundRel s)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [cbn; exact Hwf | reflexivity]); try (apply Hrem; assumption); try discriminate.
    + apply Hmem; [exact Hg | assumption | rewrite Epc; assumption].
    + apply Hmem; assumption.
    + pose proof (Hsig g s0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hr.
      rewrite Epc in Hr. exact Hr.
    + apply Hsig; assumption.
    + apply Hadd; assumption.
  - (* TRoundRel s *)
    cbn [tree_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (if S s <? k then TRoundAcq (S s) else TExitAcq 0)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption);
      try (destruct (Nat.ltb_spec (S s) k); discriminate).
    + destruct (Nat.ltb_spec (S s) k).
      * split; [cbn; lia | reflexivity].
      * split; [cbn; lia | cbn [tree_rem]; unfold tree_rounds_from, tree_exit_tail;
          replace (k - S s) with 0 by lia; replace (k - 0) with k by lia; reflexivity].
    + apply Hmem; [exact Hg | assumption | rewrite Epc; destruct (Nat.ltb_spec (S s) k); cbn in *; lia].
    + apply Hmem; assumption.
    + unfold nat_upd2 in *. rewrite !Nat.eqb_refl in *. cbn [andb] in *.
      destruct (Nat.le_gt_cases (cs_sig st g 0) (s + 2)) as [Hle | Hgt].
      * destruct (Nat.ltb_spec (S s) k); cbn [tree_slot_ready]; lia.
      * pose proof (Hsig g s0 ltac:(assumption) ltac:(assumption) ltac:(lia)) as Hr.
        rewrite Epc in Hr. destruct (Nat.ltb_spec (S s) k); cbn in *; lia.
    + unfold nat_upd2 in *.
      match goal with Hneq : ?x <> g |- _ => destruct (Nat.eqb_spec x g); [congruence |] end.
      cbn [andb] in *. apply Hsig; assumption.
    + eapply Nat.le_trans; [| apply nat_upd2_max_ge]. apply Hadd; assumption.
  - (* TExitAcq s *)
    cbn [tree_rem] in Hrg_eq. rewrite seq_split_head in Hrg_eq by exact Hwf.
    cbn [map app] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g (if S s <? k then TExitAcq (S s) else TExit)).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (apply Hrem; assumption);
      try (destruct (Nat.ltb_spec (S s) k); discriminate).
    + destruct (Nat.ltb_spec (S s) k).
      * split; [cbn; lia | reflexivity].
      * split; [exact I | replace (k - S s) with 0 by lia; reflexivity].
    + apply Hmem; [exact Hg | assumption | rewrite Epc; destruct (Nat.ltb_spec (S s) k); assumption].
    + apply Hmem; assumption.
    + pose proof (Hsig g s0 ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hr.
      rewrite Epc in Hr. destruct (Nat.ltb_spec (S s) k); exact Hr.
    + apply Hsig; assumption.
    + apply Hadd; assumption.
  - (* TExit *)
    cbn [tree_rem] in Hrg_eq. inversion Hrg_eq; subst op rest. inversion Hcstep; subst.
    exists (pc_upd pcs g TDone).
    split_and; intros; unfold pc_upd, rem_upd in *; cbn [cs_mem cs_sig] in *;
      repeat match goal with
      | H : context [?x =? g] |- _ => destruct (Nat.eqb_spec x g) as [-> | ?]
      | |- context [?x =? g] => destruct (Nat.eqb_spec x g) as [-> | ?]
      end;
      try (split; [exact I | reflexivity]); try (apply Hrem; assumption); try discriminate.
    + apply Hmem; [exact Hg | assumption | rewrite Epc; assumption].
    + apply Hmem; assumption.
    + pose proof (Hsig g s ltac:(assumption) ltac:(assumption) ltac:(assumption)) as Hr.
      rewrite Epc in Hr. exact Hr.
    + apply Hsig; assumption.
    + apply Hadd; assumption.
  - (* TDone *)
    cbn [tree_rem] in Hrg_eq. discriminate.
Qed.

Theorem tree_allreduce_correct_pow2 : forall k init_val m0 tr st_fin rem_fin,
  1 <= k ->
  cprog_steps (2 ^ k) (k + 1)
    (coarse_init m0, rem_init (tree_allreduce_protocol k init_val))
    tr (st_fin, rem_fin) ->
  protocol_done (2 ^ k) rem_fin ->
  cs_fault st_fin = false /\
  (forall g, g < 2 ^ k ->
     cs_mem st_fin (sym_addr (k + 1) g k) =
     list_sum (map init_val (seq 0 (2 ^ k)))).
Proof.
  intros k init_val m0 tr st_fin rem_fin Hk Hsteps Hdone.
  split.
  - eapply mgpu_protocol_fault_free;
      [apply tree_allreduce_protocol_ok; exact Hk | exact Hsteps].
  - assert (Hinv : exists pcs, tree_inv k init_val st_fin pcs rem_fin).
    { eapply cprog_steps_inv with (Inv := fun s r => exists pcs, tree_inv k init_val s pcs r);
        [eexists; apply tree_inv_init
        | intros s r g op s' r' [pcs0 H0] Hs; eapply tree_inv_step; eassumption
        | exact Hsteps]. }
    destruct Hinv as [pcs [Hrem [Hmem _]]].
    intros g Hg.
    rewrite <- (subcube_sum_full k init_val g Hg).
    apply Hmem; [exact Hg | lia |].
    destruct (Hrem g Hg) as [Hwf Hrg].
    rewrite (Hdone g Hg) in Hrg.
    destruct (pcs g); cbn in Hwf, Hrg; try discriminate;
      try (unfold tree_prog in Hrg; cbn in Hrg; discriminate);
      try (unfold tree_rounds_from in Hrg; rewrite seq_split_head in Hrg by exact Hwf;
           cbn [map concat app] in Hrg; unfold tree_round_ops in Hrg; cbn in Hrg; discriminate);
      try (rewrite seq_split_head in Hrg by exact Hwf; cbn in Hrg; discriminate);
      cbn [tree_slot_ready]; lia.
Qed.

(** End-to-End Device Refinement Theorem under A100 generic [.sys] clause: *)
Theorem tree_allreduce_a100_device_refines_spec : forall device L k init_val m0 m_final,
  1 <= k ->
  ml_world_size L = 2 ^ k ->
  ml_buf_slots L = k + 1 ->
  ml_num_channels L = 1 ->
  multigpu_signal_contract L ->
  a100_nvlink_sync_conformance device ->
  device L m0 (tree_allreduce_protocol k init_val) m_final ->
  forall g, g < 2 ^ k ->
    m_final (sym_addr (k + 1) g k) =
    list_sum (map init_val (seq 0 (2 ^ k))).
Proof.
  intros device L k init_val m0 m_final Hk HLW HLS HLC Hsig Hconf Hdev g Hg.
  destruct (Hconf L m0 (tree_allreduce_protocol k init_val) m_final HLW HLS HLC Hsig
              (mgpu_protocol_ok_implies_semantic_ok tree_rank _ (tree_allreduce_protocol_ok k init_val Hk))
              (tree_allreduce_protocol_no_async k init_val) Hdev)
    as [tr [st_fin [rem_fin [Hsteps [Hdone Hmem]]]]].
  destruct (tree_allreduce_correct_pow2 k init_val m0 tr st_fin rem_fin Hk Hsteps Hdone) as [_ Hall].
  cbn [mp_world_size mp_buf_slots tree_allreduce_protocol] in Hmem.
  rewrite Hmem by lia. apply Hall; exact Hg.
Qed.
