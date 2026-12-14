(** Numerical policy for a direct 3x3 FP32 convolution and Winograd F(2x2,3x3).
    Both words are compared with the same exact correlation. The budget depends
    on the caller's patch and filter. The 2^20 caps on magnitudes and channel
    count establish finiteness, including headroom for all 9*n direct terms.

    A direct source can skip padding (leaving even a signed zero accumulator
    untouched). The mask therefore controls the word-level fold itself. The
    only requirement on a skipped tap is that its padded input denotes zero. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Arith.PeanoNat Lia Lra Psatz.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicySums PolicyOperations PolicyChains PolicyWinograd.
Open Scope R_scope.

Definition direct_patch_word (d:nat->nat->nat->Z) p q k :=
  d (k/9)%nat (p+k mod 9/3)%nat (q+k mod 3)%nat.
Definition direct_filter_word (g:nat->nat->nat->Z) k :=
  g (k/9)%nat (k mod 9/3)%nat (k mod 3)%nat.

Definition direct_product d g p q k :=
  fp32_word_real (direct_filter_word g k) * fp32_word_real (direct_patch_word d p q k).

Definition direct_word d g (present:nat->bool) n p q :=
  policy_fold (fun k acc => if present k then
    policy_fma (direct_filter_word g k) (direct_patch_word d p q k) acc else acc)
    0%Z (n*9).

Definition direct_error_budget d g n p q :=
  let count := (n*9)%nat in
  ((1+fp32_u)^count-1)*policy_sum count (fun k=>Rabs (direct_product d g p q k))
  + INR count*(1+fp32_u)^count*policy_tiny.

Definition winograd_error_budget d g n p q :=
  let dr := fun ic=>wg_real (d ic) in let gr := fun ic=>wg_real (g ic) in
  ((1+fp32_u)^4-1)*wg_footprint (fun a b=>Rabs (wr_M dr gr n a b)) p q
  + (1+fp32_u)^4*wg_footprint (wg_chain_error dr gr n) p q.

Lemma direct_tap_indices : forall ic i j, (i<3)%nat -> (j<3)%nat ->
  let k := (ic*9+i*3+j)%nat in
  (k/9=ic /\ k mod 9/3=i /\ k mod 3=j)%nat.
Proof.
  intros ic i j I J k.
  assert (K9 : (k mod 9 = i*3+j)%nat).
  { symmetry; apply Nat.mod_unique with ic; unfold k; lia. }
  split; [symmetry; apply Nat.div_unique with (i*3+j)%nat; unfold k; lia|].
  rewrite K9. split.
  - symmetry; apply Nat.div_unique with j; lia.
  - symmetry; apply Nat.mod_unique with (ic*3+i)%nat; unfold k; lia.
Qed.

Lemma direct_product_correlation : forall d g n p q,
  policy_sum (n*9) (direct_product d g p q) =
  wr_correlation (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n p q.
Proof.
  intros d g n p q. rewrite policy_sum_split. unfold wr_correlation.
  apply policy_sum_ext. intros ic _. unfold wg_footprint.
  change 9%nat with (3*3)%nat at 1. rewrite policy_sum_split.
  apply policy_sum_ext. intros i I. apply policy_sum_ext. intros j J.
  unfold direct_product, direct_filter_word, direct_patch_word, wg_real.
  replace (ic*9+(i*3+j))%nat with (ic*9+i*3+j)%nat by lia.
  destruct (direct_tap_indices ic i j I J) as [C [H W]]. rewrite C,H,W.
  replace (p+i-p)%nat with i by lia. replace (q+j-q)%nat with j by lia. ring.
Qed.

Lemma direct_count_headroom : forall n, INR n<=wg_L ->
  let count := (n*9)%nat in
  (1+fp32_u)^count*(INR count*wg_L^2)+(INR count+1)*(1+fp32_u)^count*policy_tiny
  <=policy_overflow.
Proof.
  intros n N count. destruct (wg_pow_channels n N) as [Lower Upper].
  assert (P : (1+fp32_u)^count <= 512).
  { unfold count. rewrite pow_mult.
    replace 512 with (2^9) by ring. apply pow_incr. lra. }
  assert (C : 0 <= INR count <= 9*wg_L).
  { split; [apply pos_INR|]. unfold count. rewrite mult_INR. cbn [INR]. lra. }
  pose proof wg_u_facts as [_ [_ [Tiny TinyUpper]]].
  assert (0 <= (1+fp32_u)^count) by (apply pow_le; pose proof wg_one_plus_u; lra).
  assert (A : (1+fp32_u)^count*(INR count*wg_L^2) <= 512*(9*wg_L*wg_L^2)).
  { apply Rmult_le_compat; unfold wg_L in *; nra. }
  assert (B : (INR count+1)*(1+fp32_u)^count*policy_tiny <= (9*wg_L+1)*512*1).
  { apply Rmult_le_compat; nra. }
  rewrite wg_overflow_value. unfold wg_L in *. lra.
Qed.

Theorem direct_word_error : forall d g present n p q,
  (p<2)%nat -> (q<2)%nat -> INR n<=wg_L ->
  (forall ic, (ic<n)%nat -> wg_word_bounded (d ic) 4 4 /\ wg_word_bounded (g ic) 3 3) ->
  (forall k, (k<n*9)%nat -> present k=false -> fp32_word_real (direct_patch_word d p q k)=0) ->
  policy_finite (direct_word d g present n p q) /\
  Rabs (fp32_word_real (direct_word d g present n p q) -
    wr_correlation (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n p q)
  <= direct_error_budget d g n p q.
Proof.
  intros d g present n p q P Q N Words Skip.
  set (count := (n*9)%nat). set (product := direct_product d g p q).
  assert (Operands : forall k, (k<count)%nat ->
    (policy_finite (direct_filter_word g k) /\ Rabs (fp32_word_real (direct_filter_word g k))<=wg_L) /\
    (policy_finite (direct_patch_word d p q k) /\ Rabs (fp32_word_real (direct_patch_word d p q k))<=wg_L)).
  { intros k K. unfold count in K.
    assert (IC : (k/9<n)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
    pose proof (Nat.mod_upper_bound k 9 ltac:(lia)) as T.
    pose proof (Nat.mod_upper_bound k 3 ltac:(lia)) as W.
    assert (H : (k mod 9/3<3)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
    destruct (Words _ IC) as [D G]. split; [apply G|apply D]; lia. }
  set (step := fun k (acc:Z) => if present k then
    policy_fma (direct_filter_word g k) (direct_patch_word d p q k) acc else acc).
  assert (Steps : policy_step_rounds step product policy_tiny count).
  { intros k acc K Acc Range. unfold step. destruct (present k) eqn:E.
    - destruct (Operands k K) as [[F _] [D _]].
      rewrite Rplus_comm in Range |- *. apply (policy_fma_error _ _ _ F D Acc) in Range.
      exact (conj (proj1 Range) (proj2 (proj2 Range))).
    - unfold product, direct_product. rewrite (Skip k K E), Rmult_0_r, Rplus_0_r,
        Rminus_diag, Rabs_R0. split; [exact Acc|].
      pose proof wg_u_facts. pose proof (Rabs_pos (fp32_word_real acc)). nra. }
  set (norm := policy_sum count (fun k=>Rabs (product k))).
  assert (Magnitude : norm <= INR count*wg_L^2).
  { apply policy_sum_bounded. intros k K. destruct (Operands k K) as [[_ F] [_ D]].
    unfold product, direct_product. rewrite Rabs_mult. replace (wg_L^2) with (wg_L*wg_L) by ring.
    apply Rmult_le_compat; try apply Rabs_pos; assumption. }
  pose proof wg_u_facts as [U [_ [Tiny _]]].
  assert (Power : 0 <= (1+fp32_u)^count) by (apply pow_le; lra).
  destruct (policy_fold_error step product product (fun k=>Rabs (product k))
    0 0 policy_tiny count ltac:(lra) ltac:(lra) ltac:(lra) Steps) as [F E].
  - intros; lra.
  - intros; rewrite Rminus_diag, Rabs_R0; lra.
  - rewrite Rplus_0_r, Rmult_1_r, Rplus_0_l. fold norm.
    eapply Rle_trans; [apply Rplus_le_compat_r, Rmult_le_compat_l; eassumption|].
    apply direct_count_headroom; exact N.
  - split; [exact F|]. rewrite <-direct_product_correlation.
    unfold direct_error_budget. rewrite Rplus_0_r, Rmult_1_r, Rplus_0_l in E. exact E.
Qed.

Theorem direct_winograd_error : forall d g present n p q,
  (p<2)%nat -> (q<2)%nat -> INR n<=wg_L ->
  (forall ic, (ic<n)%nat -> wg_word_bounded (d ic) 4 4 /\ wg_word_bounded (g ic) 3 3) ->
  (forall k, (k<n*9)%nat -> present k=false -> fp32_word_real (direct_patch_word d p q k)=0) ->
  policy_finite (direct_word d g present n p q) /\ policy_finite (wg_output d g n p q) /\
  Rabs (fp32_word_real (wg_output d g n p q) - fp32_word_real (direct_word d g present n p q))
    <= winograd_error_budget d g n p q + direct_error_budget d g n p q.
Proof.
  intros d g present n p q P Q N Words Skip.
  destruct (direct_word_error d g present n p q P Q N Words Skip) as [Fd Ed].
  destruct (winograd_output_error d g n p q P Q N Words) as [Fw Ew].
  fold (winograd_error_budget d g n p q) in Ew. split; [exact Fd|]. split; [exact Fw|].
  set (exact_sum := wr_correlation (fun ic=>wg_real (d ic)) (fun ic=>wg_real (g ic)) n p q) in *.
  set (w := fp32_word_real (wg_output d g n p q)) in *.
  set (v := fp32_word_real (direct_word d g present n p q)) in *.
  replace (w-v) with ((w-exact_sum) + -(v-exact_sum)) by ring.
  eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra.
Qed.
