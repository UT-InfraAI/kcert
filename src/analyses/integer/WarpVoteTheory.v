(** * Derived Theory for PTX Warp Vote, Ballot, Match & Bit-Manipulation Primitives

    Proves over [Kcert.Spec.target.PtxWarpVote] (all [Closed under the global context]):
    - [ballot_testbit_iff]: exact bijection between [vote.sync.ballot] bitmask
      bits and warp lane predicates;
    - [popc_ballot_eq_count]: [popc.b32(ballot)] equals exact count of active lanes;
    - [vote_all_iff_ballot_full] and [vote_any_iff_ballot_nonzero];
    - [match_any_equiv_class]: [match.any.sync.b32] induces a reflexive,
      symmetric, transitive, pairwise-disjoint equivalence-class partition of
      lanes [0 .. 31];
    - [warp_stream_compaction_bijective]: [popc(ballot & lanemask_lt(lane))]
      assigns strictly increasing, collision-free, dense output slots
      [0 .. count - 1] to active lanes (key primitive for MoE token sorting and
      sparse compaction);
    - Bit-op laws for [clz.b32] and [brev.b32], plus conditional hardware
      conformance corollaries. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import PtxWarpVote.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Ballot bitmask properties *)

Lemma vote_ballot_prefix_nonneg : forall pred n,
  0 <= vote_ballot_prefix pred n.
Proof.
  intros pred n. induction n as [|n IH]; cbn [vote_ballot_prefix].
  - lia.
  - destruct (pred n); [|exact IH].
    apply Z.lor_nonneg; split; [exact IH|].
    rewrite Z.shiftl_mul_pow2 by lia.
    pose proof (Z.pow_nonneg 2 (Z.of_nat n) ltac:(lia)). lia.
Qed.

Lemma vote_ballot_prefix_testbit : forall pred n k,
  Z.testbit (vote_ballot_prefix pred n) k =
  if (0 <=? k) && (k <? Z.of_nat n) then pred (Z.to_nat k) else false.
Proof.
  intros pred n. induction n as [|n IH]; intros k; cbn [vote_ballot_prefix].
  - rewrite Z.bits_0. cbn [Z.of_nat]. destruct (Z.leb_spec 0 k), (Z.ltb_spec k 0); cbn; try reflexivity; lia.
  - destruct (pred n) eqn:Hp.
    + rewrite Z.lor_spec, IH.
      destruct (Z.lt_ge_cases k 0) as [Hkneg|Hkpos].
      * rewrite Z.testbit_neg_r by lia.
        destruct (Z.leb_spec 0 k); try lia. reflexivity.
      * rewrite Z.shiftl_spec by lia.
        destruct (Z.eq_dec k (Z.of_nat n)) as [Heq|Hne].
        -- subst k. rewrite Z.sub_diag. change (Z.testbit 1 0) with true.
           rewrite orb_true_r.
           destruct (Z.leb_spec 0 (Z.of_nat n)); try lia.
           destruct (Z.ltb_spec (Z.of_nat n) (Z.of_nat (S n))); try lia.
           cbn. rewrite Nat2Z.id. symmetry; exact Hp.
        -- assert (Hbit : Z.testbit 1 (k - Z.of_nat n) = false).
           { destruct (Z.lt_ge_cases (k - Z.of_nat n) 0) as [Hlt|Hge].
             - apply Z.testbit_neg_r; exact Hlt.
             - change 1 with (2 ^ 0). apply Z.pow2_bits_false. lia. }
           rewrite Hbit, orb_false_r.
           destruct (Z.leb_spec 0 k); try lia.
           destruct (Z.ltb_spec k (Z.of_nat n)), (Z.ltb_spec k (Z.of_nat (S n))); cbn;
             try reflexivity; lia.
    + rewrite IH.
      destruct (Z.leb_spec 0 k); cbn [andb]; [|reflexivity].
      destruct (Z.ltb_spec k (Z.of_nat n)), (Z.ltb_spec k (Z.of_nat (S n)));
        try reflexivity; try lia.
      assert (Hk : k = Z.of_nat n) by lia. subst k.
      rewrite Nat2Z.id, Hp. reflexivity.
Qed.

Lemma vote_ballot_nonneg : forall pred, 0 <= vote_ballot_eval pred.
Proof. intros pred. apply vote_ballot_prefix_nonneg. Qed.

Lemma vote_ballot_testbit_gen : forall pred k,
  Z.testbit (vote_ballot_eval pred) k =
  if (0 <=? k) && (k <? 32) then pred (Z.to_nat k) else false.
Proof.
  intros pred k. unfold vote_ballot_eval.
  rewrite vote_ballot_prefix_testbit. reflexivity.
Qed.

Theorem ballot_testbit_iff : forall pred lane,
  (lane < 32)%nat ->
  (Z.testbit (vote_ballot_eval pred) (Z.of_nat lane) = true <-> pred lane = true).
Proof.
  intros pred lane Hl.
  rewrite vote_ballot_testbit_gen.
  destruct (Z.leb_spec 0 (Z.of_nat lane)); try lia.
  destruct (Z.ltb_spec (Z.of_nat lane) 32); try lia.
  cbn. rewrite Nat2Z.id. tauto.
Qed.

Lemma vote_ballot_range : forall pred, 0 <= vote_ballot_eval pred < u32_mod.
Proof.
  intros pred. split; [apply vote_ballot_nonneg|].
  unfold u32_mod. change 4294967296 with (2 ^ 32).
  destruct (Z.eq_dec (vote_ballot_eval pred) 0) as [Hz|Hnz].
  - rewrite Hz. lia.
  - pose proof (vote_ballot_nonneg pred).
    apply Z.log2_lt_pow2; [lia|].
    destruct (Z.lt_ge_cases (Z.log2 (vote_ballot_eval pred)) 32) as [Hlt|Hge]; [exact Hlt|].
    exfalso.
    pose proof (Z.bit_log2 (vote_ballot_eval pred) ltac:(lia)) as Hbit.
    rewrite vote_ballot_testbit_gen in Hbit.
    destruct (Z.leb_spec 0 (Z.log2 (vote_ballot_eval pred))); try lia.
    destruct (Z.ltb_spec (Z.log2 (vote_ballot_eval pred)) 32); try lia.
    discriminate.
Qed.

(** ** 2. Population count ([popc.b32]) and ballot count equivalence *)

Lemma seq_S_end : forall start n,
  seq start (S n) = seq start n ++ [start + n]%nat.
Proof.
  intros start n.
  replace (S n) with (n + 1)%nat by lia.
  rewrite seq_app. reflexivity.
Qed.

Lemma popc_bits_ballot_prefix : forall pred m n,
  (m <= n)%nat ->
  popc_bits (vote_ballot_prefix pred n) m = length (filter pred (seq 0 m)).
Proof.
  intros pred m n. induction m as [|m IH]; intros Hmn.
  - reflexivity.
  - cbn [popc_bits].
    rewrite vote_ballot_prefix_testbit.
    destruct (Z.leb_spec 0 (Z.of_nat m)); try lia.
    destruct (Z.ltb_spec (Z.of_nat m) (Z.of_nat n)); try lia.
    cbn [andb]. rewrite Nat2Z.id.
    rewrite IH by lia.
    rewrite seq_S_end, filter_app, length_app. cbn [filter length].
    rewrite Nat.add_0_l. destruct (pred m); cbn [length]; lia.
Qed.

Theorem popc_ballot_eq_count : forall pred,
  popc_b32 (vote_ballot_eval pred) = length (filter pred (seq 0 32)).
Proof.
  intros pred. unfold popc_b32, vote_ballot_eval.
  apply popc_bits_ballot_prefix. lia.
Qed.

(** ** 3. [vote.sync.all] and [vote.sync.any] equivalence to ballot bitmask *)

Theorem vote_all_iff_ballot_full : forall pred,
  vote_all_eval pred = true <-> vote_ballot_eval pred = warp_full_mask.
Proof.
  intros pred. unfold vote_all_eval, warp_full_mask.
  rewrite forallb_forall. split; intros H.
  - apply Z.bits_inj. intros k.
    rewrite vote_ballot_testbit_gen.
    change 4294967295 with (Z.ones 32).
    destruct (Z.lt_ge_cases k 0) as [Hkneg|Hkpos].
    + rewrite Z.testbit_neg_r by lia.
      destruct (Z.leb_spec 0 k); try lia. reflexivity.
    + destruct (Z.lt_ge_cases k 32) as [Hklt|Hkge].
      * rewrite Z.ones_spec_low by lia.
        destruct (Z.leb_spec 0 k); try lia.
        destruct (Z.ltb_spec k 32); try lia. cbn.
        apply H, in_seq; lia.
      * rewrite Z.ones_spec_high by lia.
        destruct (Z.leb_spec 0 k); try lia.
        destruct (Z.ltb_spec k 32); try lia. reflexivity.
  - intros lane Hin. apply in_seq in Hin as [_ Hl].
    apply ballot_testbit_iff; [exact Hl|].
    rewrite H. change 4294967295 with (Z.ones 32).
    apply Z.ones_spec_low. lia.
Qed.

Theorem vote_any_iff_ballot_nonzero : forall pred,
  vote_any_eval pred = true <-> vote_ballot_eval pred <> 0.
Proof.
  intros pred. unfold vote_any_eval. rewrite existsb_exists. split.
  - intros [lane [Hin Hp]] Hz.
    apply in_seq in Hin as [_ Hl].
    pose proof (proj2 (ballot_testbit_iff pred lane Hl) Hp) as Hbit.
    rewrite Hz, Z.bits_0 in Hbit. discriminate.
  - intros Hnz.
    pose proof (vote_ballot_nonneg pred) as Hnn.
    assert (Hpos : 0 < vote_ballot_eval pred) by lia.
    set (k := Z.log2 (vote_ballot_eval pred)).
    pose proof (Z.bit_log2 (vote_ballot_eval pred) Hpos) as Hbit.
    fold k in Hbit.
    rewrite vote_ballot_testbit_gen in Hbit.
    destruct (Z.leb_spec 0 k); try discriminate.
    destruct (Z.ltb_spec k 32); try discriminate.
    cbn in Hbit. exists (Z.to_nat k). split; [apply in_seq; lia | exact Hbit].
Qed.

(** ** 4. [match.any.sync.b32] equivalence-class lane partition *)

Lemma match_any_testbit_iff : forall words l1 l2,
  (l1 < 32)%nat -> (l2 < 32)%nat ->
  (Z.testbit (match_any_eval words l1) (Z.of_nat l2) = true <->
   u32_trunc (words l1) = u32_trunc (words l2)).
Proof.
  intros words l1 l2 Hl1 Hl2. unfold match_any_eval.
  rewrite ballot_testbit_iff by exact Hl2.
  rewrite Z.eqb_eq. split; symmetry; assumption.
Qed.

Theorem match_any_equiv_class : forall words,
  (forall l, (l < 32)%nat -> Z.testbit (match_any_eval words l) (Z.of_nat l) = true) /\
  (forall l1 l2, (l1 < 32)%nat -> (l2 < 32)%nat ->
    Z.testbit (match_any_eval words l1) (Z.of_nat l2) = true ->
    Z.testbit (match_any_eval words l2) (Z.of_nat l1) = true) /\
  (forall l1 l2 l3, (l1 < 32)%nat -> (l2 < 32)%nat -> (l3 < 32)%nat ->
    Z.testbit (match_any_eval words l1) (Z.of_nat l2) = true ->
    Z.testbit (match_any_eval words l2) (Z.of_nat l3) = true ->
    Z.testbit (match_any_eval words l1) (Z.of_nat l3) = true) /\
  (forall l1 l2, (l1 < 32)%nat -> (l2 < 32)%nat ->
    match_any_eval words l1 = match_any_eval words l2 \/
    Z.land (match_any_eval words l1) (match_any_eval words l2) = 0).
Proof.
  intros words. repeat split.
  - intros l Hl. apply match_any_testbit_iff; try exact Hl. reflexivity.
  - intros l1 l2 Hl1 Hl2 H12.
    rewrite match_any_testbit_iff in H12 by assumption.
    rewrite match_any_testbit_iff by assumption. symmetry; exact H12.
  - intros l1 l2 l3 Hl1 Hl2 Hl3 H12 H23.
    rewrite match_any_testbit_iff in H12 by assumption.
    rewrite match_any_testbit_iff in H23 by assumption.
    rewrite match_any_testbit_iff by assumption. etransitivity; eassumption.
  - intros l1 l2 Hl1 Hl2.
    destruct (Z.eq_dec (u32_trunc (words l1)) (u32_trunc (words l2))) as [Heq|Hne].
    + left. unfold match_any_eval. rewrite Heq. reflexivity.
    + right. apply Z.bits_inj_0. intros k.
      rewrite Z.land_spec. unfold match_any_eval.
      rewrite !vote_ballot_testbit_gen.
      destruct ((0 <=? k) && (k <? 32)); [|reflexivity].
      destruct (Z.eqb_spec (u32_trunc (words (Z.to_nat k))) (u32_trunc (words l1)));
      destruct (Z.eqb_spec (u32_trunc (words (Z.to_nat k))) (u32_trunc (words l2)));
        cbn; try reflexivity; congruence.
Qed.

(** ** 5. Warp stream-compaction theorem: [popc(ballot & lanemask_lt(lane))] *)

Definition warp_compact_slot (pred : nat -> bool) (lane : nat) : nat :=
  popc_b32 (Z.land (vote_ballot_eval pred) (lanemask_lt lane)).

Lemma lanemask_lt_eq_ones : forall lane,
  lanemask_lt lane = Z.ones (Z.of_nat lane).
Proof.
  intros lane. unfold lanemask_lt, Z.ones.
  rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.

Lemma lanemask_lt_testbit : forall lane k,
  Z.testbit (lanemask_lt lane) k = (0 <=? k) && (k <? Z.of_nat lane).
Proof.
  intros lane k. rewrite lanemask_lt_eq_ones.
  destruct (Z.lt_ge_cases k 0) as [Hneg|Hnn].
  - rewrite Z.testbit_neg_r by lia.
    destruct (Z.leb_spec 0 k); [lia | reflexivity].
  - destruct (Z.lt_ge_cases k (Z.of_nat lane)) as [Hlt|Hge].
    + rewrite Z.ones_spec_low by lia.
      destruct (Z.leb_spec 0 k); [|lia].
      destruct (Z.ltb_spec k (Z.of_nat lane)); [reflexivity | lia].
    + rewrite Z.ones_spec_high by lia.
      destruct (Z.leb_spec 0 k); [|lia].
      destruct (Z.ltb_spec k (Z.of_nat lane)); [lia | reflexivity].
Qed.

Lemma popc_bits_masked : forall pred lane m,
  (m <= 32)%nat ->
  popc_bits (Z.land (vote_ballot_eval pred) (lanemask_lt lane)) m =
  length (filter pred (seq 0 (Nat.min m lane))).
Proof.
  intros pred lane m. induction m as [|m IH]; intros Hm.
  - reflexivity.
  - cbn [popc_bits]. rewrite Z.land_spec, vote_ballot_testbit_gen, lanemask_lt_testbit.
    destruct (Z.leb_spec 0 (Z.of_nat m)); try lia.
    destruct (Z.ltb_spec (Z.of_nat m) 32); try lia.
    cbn [andb]. rewrite Nat2Z.id, IH by lia.
    destruct (Z.ltb_spec (Z.of_nat m) (Z.of_nat lane)).
    + rewrite andb_true_r.
      replace (Nat.min (S m) lane) with (S m) by lia.
      replace (Nat.min m lane) with m by lia.
      rewrite seq_S_end, filter_app, length_app. cbn [filter length].
      rewrite Nat.add_0_l. destruct (pred m); cbn [length]; lia.
    + rewrite andb_false_r.
      replace (Nat.min (S m) lane) with lane by lia.
      replace (Nat.min m lane) with lane by lia.
      lia.
Qed.

Lemma warp_compact_slot_eq_prefix_count : forall pred lane,
  (lane <= 32)%nat ->
  warp_compact_slot pred lane = length (filter pred (seq 0 lane)).
Proof.
  intros pred lane Hl. unfold warp_compact_slot, popc_b32.
  rewrite popc_bits_masked by lia.
  replace (Nat.min 32 lane) with lane by lia. reflexivity.
Qed.

Lemma filter_seq_step : forall pred k,
  length (filter pred (seq 0 (S k))) =
  ((if pred k then 1 else 0) + length (filter pred (seq 0 k)))%nat.
Proof.
  intros pred k. rewrite seq_S_end, filter_app, length_app.
  cbn [filter length]. rewrite Nat.add_0_l.
  destruct (pred k); cbn [length]; lia.
Qed.

Lemma filter_seq_mono : forall pred a b,
  (a <= b)%nat ->
  (length (filter pred (seq 0 a)) <= length (filter pred (seq 0 b)))%nat.
Proof.
  intros pred a b Hab. induction Hab as [|b Hab IH].
  - lia.
  - rewrite filter_seq_step. destruct (pred b); lia.
Qed.

Lemma filter_seq_surj : forall pred n s,
  (s < length (filter pred (seq 0 n)))%nat ->
  exists l, (l < n)%nat /\ pred l = true /\ length (filter pred (seq 0 l)) = s.
Proof.
  intros pred n. induction n as [|n IH]; intros s Hs.
  - cbn in Hs. lia.
  - rewrite filter_seq_step in Hs.
    destruct (pred n) eqn:Hp.
    + destruct (Nat.lt_ge_cases s (length (filter pred (seq 0 n)))) as [Hlt|Hge].
      * destruct (IH s Hlt) as [l [Hl [Hpl Hsl]]].
        exists l; repeat split; try lia; assumption.
      * exists n; repeat split; try lia; assumption.
    + destruct (IH s ltac:(lia)) as [l [Hl [Hpl Hsl]]].
      exists l; repeat split; try lia; assumption.
Qed.

Theorem warp_stream_compaction_bijective : forall pred,
  let cnt := popc_b32 (vote_ballot_eval pred) in
  (* 1. Every active lane receives a slot strictly below count *)
  (forall l, (l < 32)%nat -> pred l = true ->
    (warp_compact_slot pred l < cnt)%nat) /\
  (* 2. Strictly increasing across active lanes (zero collisions / injective) *)
  (forall l1 l2, (l1 < l2)%nat -> (l2 < 32)%nat ->
    pred l1 = true -> pred l2 = true ->
    (warp_compact_slot pred l1 < warp_compact_slot pred l2)%nat) /\
  (* 3. Collision-free injectivity on active lanes *)
  (forall l1 l2, (l1 < 32)%nat -> (l2 < 32)%nat ->
    pred l1 = true -> pred l2 = true ->
    warp_compact_slot pred l1 = warp_compact_slot pred l2 -> l1 = l2) /\
  (* 4. Dense surjectivity onto [0 .. count - 1] *)
  (forall s, (s < cnt)%nat ->
    exists l, (l < 32)%nat /\ pred l = true /\ warp_compact_slot pred l = s).
Proof.
  intros pred cnt.
  assert (Hcnt : cnt = length (filter pred (seq 0 32))) by (apply popc_ballot_eq_count).
  assert (Hstrict : forall l1 l2, (l1 < l2)%nat -> (l2 < 32)%nat ->
    pred l1 = true ->
    (warp_compact_slot pred l1 < warp_compact_slot pred l2)%nat).
  { intros l1 l2 H12 H2 Hp1.
    rewrite !warp_compact_slot_eq_prefix_count by lia.
    pose proof (filter_seq_mono pred (S l1) l2 ltac:(lia)) as Hm.
    rewrite filter_seq_step, Hp1 in Hm. lia. }
  repeat split.
  - intros l Hl Hpl. rewrite Hcnt, warp_compact_slot_eq_prefix_count by lia.
    pose proof (filter_seq_mono pred (S l) 32 ltac:(lia)) as Hm.
    rewrite filter_seq_step, Hpl in Hm. lia.
  - intros l1 l2 H12 H2 Hp1 _. apply Hstrict; assumption.
  - intros l1 l2 H1 H2 Hp1 Hp2 Heq.
    destruct (Nat.lt_trichotomy l1 l2) as [Hlt|[Heql|Hgt]].
    + pose proof (Hstrict l1 l2 Hlt H2 Hp1). lia.
    + exact Heql.
    + pose proof (Hstrict l2 l1 Hgt H1 Hp2). lia.
  - intros s Hs. rewrite Hcnt in Hs.
    destruct (filter_seq_surj pred 32 s Hs) as [l [Hl [Hpl Hsl]]].
    exists l. repeat split; try assumption.
    rewrite warp_compact_slot_eq_prefix_count by lia. exact Hsl.
Qed.

(** ** 6. Bit-manipulation laws ([clz.b32], [brev.b32]) *)

Lemma clz_bits_bounds : forall w n, (clz_bits w n <= n)%nat.
Proof.
  intros w n. induction n as [|n IH]; cbn [clz_bits]; [lia|].
  destruct (Z.testbit w (Z.of_nat n)); lia.
Qed.

Lemma clz_bits_zero : forall n, clz_bits 0 n = n.
Proof.
  induction n as [|n IH]; [reflexivity|].
  cbn [clz_bits]. rewrite Z.bits_0, IH. reflexivity.
Qed.

Theorem clz_b32_bounds : forall w, (clz_b32 w <= 32)%nat.
Proof. intros w. apply clz_bits_bounds. Qed.

Theorem clz_b32_zero : clz_b32 0 = 32%nat.
Proof. apply clz_bits_zero. Qed.

Lemma clz_bits_spec : forall w n,
  (forall k, (n - clz_bits w n <= k < n)%nat -> Z.testbit w (Z.of_nat k) = false) /\
  ((clz_bits w n < n)%nat -> Z.testbit w (Z.of_nat (n - 1 - clz_bits w n)) = true).
Proof.
  intros w n. induction n as [|n [IH1 IH2]]; cbn [clz_bits].
  - split; intros; lia.
  - destruct (Z.testbit w (Z.of_nat n)) eqn:Hb.
    + split.
      * intros k Hk. lia.
      * intros _. replace (S n - 1 - 0)%nat with n by lia. exact Hb.
    + split.
      * intros k Hk. destruct (Nat.eq_dec k n) as [->|Hne]; [exact Hb|].
        apply IH1. pose proof (clz_bits_bounds w n). lia.
      * intros Hlt.
        replace (S n - 1 - S (clz_bits w n))%nat with (n - 1 - clz_bits w n)%nat by lia.
        apply IH2. lia.
Qed.

Theorem clz_b32_spec : forall w,
  (forall k, (32 - clz_b32 w <= k < 32)%nat -> Z.testbit w (Z.of_nat k) = false) /\
  ((clz_b32 w < 32)%nat -> Z.testbit w (Z.of_nat (31 - clz_b32 w)) = true).
Proof.
  intros w. unfold clz_b32. apply (clz_bits_spec w 32).
Qed.

Theorem brev_b32_testbit : forall w i,
  (i < 32)%nat ->
  Z.testbit (brev_b32 w) (Z.of_nat i) = Z.testbit w (31 - Z.of_nat i).
Proof.
  intros w i Hi. unfold brev_b32.
  rewrite vote_ballot_testbit_gen.
  destruct (Z.leb_spec 0 (Z.of_nat i)); try lia.
  destruct (Z.ltb_spec (Z.of_nat i) 32); try lia.
  cbn. rewrite Nat2Z.id. reflexivity.
Qed.

Theorem brev_b32_involutive : forall w,
  brev_b32 (brev_b32 w) = u32_trunc w.
Proof.
  intros w. apply Z.bits_inj. intros k.
  unfold brev_b32 at 1, u32_trunc, u32_mod.
  change 4294967296 with (2 ^ 32).
  rewrite vote_ballot_testbit_gen.
  destruct (Z.lt_ge_cases k 0) as [Hneg|Hnn].
  - destruct (Z.leb_spec 0 k); [lia|cbn [andb]].
    symmetry. apply Z.testbit_neg_r; lia.
  - destruct (Z.lt_ge_cases k 32) as [Hlt|Hge].
    + destruct (Z.leb_spec 0 k); [|lia].
      destruct (Z.ltb_spec k 32); [|lia]. cbn [andb].
      rewrite Z.mod_pow2_bits_low by lia.
      replace (31 - Z.of_nat (Z.to_nat k)) with (Z.of_nat (31 - Z.to_nat k)%nat) by lia.
      rewrite brev_b32_testbit by lia. f_equal. lia.
    + destruct (Z.leb_spec 0 k); [|lia].
      destruct (Z.ltb_spec k 32); [lia|cbn [andb]].
      symmetry. apply Z.mod_pow2_bits_high; lia.
Qed.

(** ** 7. Conditional hardware conformance corollaries *)

Theorem warp_vote_uniform : forall device,
  warp_vote_conformance device ->
  forall op preds words l1 l2,
    op <> MatchAny -> (l1 < 32)%nat -> (l2 < 32)%nat ->
    device (warp_vote_full_call op preds words) l1 =
    device (warp_vote_full_call op preds words) l2.
Proof.
  intros device Hconf op preds words l1 l2 Hop Hl1 Hl2.
  rewrite (Hconf op preds words l1 Hl1), (Hconf op preds words l2 Hl2).
  destruct op; try contradiction; cbn [warp_vote_eval]; reflexivity.
Qed.

Lemma popc_b32_eq_bits : forall w, popc_b32 w = popc_bits w 32.
Proof. reflexivity. Qed.

Lemma warp_vote_ballot_eq : forall preds words lane,
  warp_vote_eval VoteBallot preds words lane = vote_ballot_eval preds.
Proof. reflexivity. Qed.

Theorem warp_stream_compaction_device : forall device,
  warp_vote_conformance device ->
  forall preds words lane mask,
    (lane < 32)%nat ->
    device (warp_vote_full_call VoteBallot preds words) lane = Some mask ->
    popc_b32 (Z.land mask (lanemask_lt lane)) = warp_compact_slot preds lane /\
    popc_b32 mask = length (filter preds (seq 0 32)).
Proof.
  intros device Hconf preds words lane mask Hl Hdev.
  rewrite (Hconf VoteBallot preds words lane Hl) in Hdev.
  rewrite warp_vote_ballot_eq in Hdev.
  assert (Hmask : mask = vote_ballot_eval preds).
  { exact (f_equal (fun o => match o with Some x => x | None => 0 end) (eq_sym Hdev)). }
  rewrite Hmask.
  split.
  - rewrite warp_compact_slot_eq_prefix_count by lia.
    rewrite popc_b32_eq_bits, popc_bits_masked by lia.
    replace (Nat.min 32 lane) with lane by lia. reflexivity.
  - apply popc_ballot_eq_count.
Qed.

Theorem warp_vote_conformance_satisfiable :
  exists device,
    warp_vote_conformance device /\
    a100_warp_vote_conformance device /\
    h100_warp_vote_conformance device.
Proof.
  exists (fun c lane => Some (warp_vote_eval (wvc_op c) (wvc_preds c) (wvc_words c) lane)).
  repeat split; intros op preds words lane Hl; reflexivity.
Qed.
