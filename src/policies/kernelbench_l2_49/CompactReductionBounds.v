(** Floating point bounds for the two-channel lane seed and the five
    subsequent XOR levels of the #49 channel sum. *)
From Stdlib Require Import Arith.PeanoNat Reals.Reals Lia Lra Psatz.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Spec.numerics Require Import FloatingApproxRounding FloatingExpInput PolicyOperations PolicySums PolicyTransport.
From Kcert.Analyses.warprow Require Import WarpRowTree.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactChannel.

Open Scope R_scope.

Fixpoint l49_real_node (leaf : nat -> R) level lane : R :=
  match level with
  | O => leaf lane
  | S previous =>
      l49_real_node leaf previous lane +
      l49_real_node leaf previous (lane + warp_row_offset 5 previous)%nat
  end.

Lemma l49_sum_even_odd : forall n (f : nat -> R),
  policy_sum n (fun i => f (2*i)%nat) + policy_sum n (fun i => f (2*i+1)%nat) =
  policy_sum (2*n) f.
Proof.
  induction n as [|n IH]; intros f.
  - change (0 + 0 = 0). ring.
  - replace (2*S n)%nat with (S (S (2*n))) by lia.
    cbn [policy_sum]. rewrite <- IH.
    replace (2*n+1)%nat with (S (2*n)) by lia. ring.
Qed.

Lemma l49_real_node_stride : forall leaf level lane,
  (level <= 5)%nat ->
  l49_real_node leaf level lane =
    policy_sum (2^level) (fun i => leaf (lane + i * 2^(5-level))%nat).
Proof.
  intros leaf level. induction level as [|level IH]; intros lane Level.
  - cbn [l49_real_node Nat.pow policy_sum].
    replace (lane + 0 * 2^(5-0))%nat with lane by lia. ring.
  - cbn [l49_real_node]. rewrite !IH by lia.
    unfold warp_row_offset.
    replace (2^(5-level))%nat with (2*2^(5-S level))%nat by
      (replace (5-level)%nat with (S (5-S level)) by lia; symmetry; apply Nat.pow_succ_r').
    rewrite Nat.pow_succ_r'.
    rewrite <- l49_sum_even_odd.
    f_equal; apply policy_sum_ext; intros i I; f_equal; nia.
Qed.

Lemma l49_real_node_bounds : forall leaf level lane cap,
  (level <= 5)%nat ->
  (forall j, 0 <= leaf j <= cap) ->
  0 <= l49_real_node leaf level lane <= INR (2^level) * cap.
Proof.
  intros leaf level lane cap Level Leaves.
  rewrite l49_real_node_stride by exact Level.
  split.
  - apply policy_sum_nonneg. intros. apply Leaves.
  - rewrite <- policy_sum_const. apply policy_sum_le. intros. apply Leaves.
Qed.

Lemma l49_interval_add :
  forall x y left right low high,
  policy_finite x -> policy_finite y ->
  0 <= left -> 0 <= right -> 0 <= low -> 0 <= high ->
  low * left <= fp32_word_real x <= high * left ->
  low * right <= fp32_word_real y <= high * right ->
  high * (left + right) <= policy_overflow ->
  policy_finite (policy_add x y) /\
  ((1-fp32_u)*low)*(left+right) <= fp32_word_real (policy_add x y) <=
  ((1+fp32_u)*high)*(left+right).
Proof.
  intros x y left right low high X Y L R Lo Hi XL YR Room.
  assert (Nonneg : 0 <= fp32_word_real x + fp32_word_real y).
  { nra. }
  assert (Below : Rabs (fp32_word_real x + fp32_word_real y) <= policy_overflow).
  { rewrite Rabs_pos_eq by exact Nonneg. nra. }
  destruct (policy_add_relative _ _ X Y Below) as [Finite [_ Error]].
  rewrite (Rabs_pos_eq _ Nonneg) in Error. apply policy_abs_bounds in Error.
  pose proof (proj1 policy_constants_positive) as U.
  assert (U1 : fp32_u <= 1) by (rewrite fp32_u_value; lra).
  assert (Lower : (1-fp32_u)*(low*(left+right)) <=
                  (1-fp32_u)*(fp32_word_real x + fp32_word_real y)).
  { apply Rmult_le_compat_l; [lra|nra]. }
  assert (Upper : (1+fp32_u)*(fp32_word_real x + fp32_word_real y) <=
                  (1+fp32_u)*(high*(left+right))).
  { apply Rmult_le_compat_l; [lra|nra]. }
  split; [exact Finite|]. split; nra.
Qed.

Lemma l49_real_term_sum :
  forall (value : nat -> R),
  l49_real_node (fun i => value i + value (i+32)%nat) 5 0 = policy_sum 64 value.
Proof.
  intros value. rewrite l49_real_node_stride by lia.
  change (policy_sum 32 (fun i => value (i*1)%nat + value (i*1+32)%nat) = policy_sum 64 value).
  rewrite policy_sum_plus.
  replace 64%nat with (32+32)%nat by reflexivity.
  rewrite policy_sum_add_range.
  f_equal; apply policy_sum_ext; intros i I; f_equal; lia.
Qed.

(** Uniform pre-rounding bounds. The first term covers a lane's direct
    pair. The second covers the inputs of each of the five XOR adds. *)
Definition l49_tree_room cap :=
  2 * cap <= policy_overflow /\
  forall level, (level < 5)%nat ->
  (1+fp32_u)^S level * (INR (2^S level) * (2*cap)) <= policy_overflow.

Lemma l49_sum_node_bound :
  forall exponentials cap level lane,
  (level <= 5)%nat ->
  (forall i, policy_finite (exponentials i) /\ 0 <= fp32_word_real (exponentials i) <= cap) ->
  l49_tree_room cap ->
  let term := fun i => fp32_word_real (exponentials i) in
  let exact := l49_real_node (fun i => term i + term (i+32)%nat) level lane in
  let result := warp_row_node_value 5 policy_add (l49_pair policy_add exponentials) level lane in
  policy_finite result /\ (1-fp32_u)^S level * exact <= fp32_word_real result <=
                            (1+fp32_u)^S level * exact.
Proof.
  intros exponentials cap level.
  induction level as [|level IH]; intros lane Level Leaves Room term exact result.
  - unfold exact, result, term. cbn [l49_real_node warp_row_node_value l49_pair].
    destruct (Leaves lane) as [X XR].
    destruct (Leaves (lane+32)%nat) as [Y YR].
    destruct Room as [Room _].
    pose proof (l49_interval_add (exponentials lane) (exponentials (lane+32)%nat)
      (fp32_word_real (exponentials lane)) (fp32_word_real (exponentials (lane+32)%nat))
      1 1 X Y ltac:(lra) ltac:(lra)
      ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as [Finite Bounds].
    split; [exact Finite|exact Bounds].
  - pose proof (IH lane ltac:(lia) Leaves Room) as [Left LeftBounds].
    pose proof (IH (lane + warp_row_offset 5 level)%nat ltac:(lia) Leaves Room) as [Right RightBounds].
    cbv zeta in Left, Right, LeftBounds, RightBounds.
    unfold exact, result. cbn [l49_real_node warp_row_node_value].
    fold term in LeftBounds, RightBounds.
    set (f := fun i => term i + term (i+32)%nat) in *.
    set (left := l49_real_node f level lane) in *.
    set (right := l49_real_node f level (lane+warp_row_offset 5 level)%nat) in *.
    assert (Each : forall i, 0 <= f i <= 2*cap).
    { intros i. unfold f, term.
      pose proof (proj2 (Leaves i)).
      pose proof (proj2 (Leaves (i+32)%nat)). lra. }
    pose proof (l49_real_node_bounds f level lane (2*cap) ltac:(lia) Each) as LR.
    pose proof (l49_real_node_bounds f level (lane+warp_row_offset 5 level)%nat
      (2*cap) ltac:(lia) Each) as RR.
    assert (U1 : 0 <= fp32_u <= 1).
    { split; [left; apply (proj1 policy_constants_positive)|rewrite fp32_u_value; lra]. }
    assert (Lo : 0 <= (1-fp32_u)^S level) by (apply pow_le; lra).
    assert (Hi : 0 <= (1+fp32_u)^S level) by (apply pow_le; lra).
    assert (Sum : left + right <= INR (2^S level) * (2*cap)).
    { change (0 <= left <= INR (2^level) * (2*cap)) in LR.
      change (0 <= right <= INR (2^level) * (2*cap)) in RR.
      rewrite Nat.pow_succ_r', mult_INR. cbn [INR]. lra. }
    assert (Headroom : (1+fp32_u)^S level * (left+right) <= policy_overflow).
    { eapply Rle_trans; [apply Rmult_le_compat_l; eassumption|apply (proj2 Room); lia]. }
    pose proof (l49_interval_add _ _ left right _ _ Left Right (proj1 LR)
      (proj1 RR) Lo Hi LeftBounds RightBounds Headroom) as [Finite Bounds].
    split; assumption.
Qed.

Theorem l49_sum_word_bound : forall exponentials cap,
  (forall i, policy_finite (exponentials i) /\ 0 <= fp32_word_real (exponentials i) <= cap) ->
  l49_tree_room cap ->
  let exact := policy_sum 64 (fun i => fp32_word_real (exponentials i)) in
  policy_finite (l49_sum_word exponentials) /\
  (1-fp32_u)^6 * exact <= fp32_word_real (l49_sum_word exponentials) <=
  (1+fp32_u)^6 * exact.
Proof.
  intros exponentials cap Leaves Room exact.
  pose proof (l49_sum_node_bound exponentials cap 5 0 ltac:(lia) Leaves Room) as H.
  cbv zeta in H. rewrite l49_real_term_sum in H. exact H.
Qed.

Definition l49_sum_gamma :=
  Rmax ((1+fp32_u)^6-1) (1-(1-fp32_u)^6).

Theorem l49_sum_word_relative_error :
  forall exponentials cap,
  (forall i, policy_finite (exponentials i) /\ 0 <= fp32_word_real (exponentials i) <= cap) ->
  l49_tree_room cap ->
  let exact := policy_sum 64 (fun i => fp32_word_real (exponentials i)) in
  policy_finite (l49_sum_word exponentials) /\
  Rabs (fp32_word_real (l49_sum_word exponentials) - exact) <= l49_sum_gamma * exact.
Proof.
  intros exponentials cap Leaves Room exact.
  destruct (l49_sum_word_bound exponentials cap Leaves Room) as [Finite Bounds].
  cbv zeta in Bounds. fold exact in Bounds.
  assert (Pos : 0 <= exact) by (unfold exact;apply policy_sum_nonneg;intros;apply (Leaves i)).
  unfold l49_sum_gamma.
  pose proof (Rmax_l ((1+fp32_u)^6-1) (1-(1-fp32_u)^6)) as Up.
  pose proof (Rmax_r ((1+fp32_u)^6-1) (1-(1-fp32_u)^6)) as Down.
  split; [exact Finite|]. apply Rabs_le. split; nra.
Qed.
