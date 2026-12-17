(** * Derived Training Backward & Fused AdamW Proof Theory

    Pure constructive integer, rational ([Q]), list, and geometry proofs
    ([0] axioms, [0] [Admitted]) certifying the mathematical identities,
    bounds checks, parallel write disjointness, and phase-separated atomic
    reduction safety for:
    1. RMSNorm / LayerNorm Backward ([dX], [dGamma], [dBeta]);
    2. Cross-Entropy / Online Softmax Backward ([dLogits]);
    3. FlashAttention Backward ([dQ], [dK], [dV]);
    4. Fused AdamW Optimizer Step ([params], [exp_avg], [exp_avg_sq]).

    Every theorem is [Closed under the global context]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith QArith.QArith
  QArith.Qfield Bool.Bool Arith.PeanoNat Lia Lqa.
From Kcert.Spec.machine Require Import ByteMemory AtomicReduction.
From Kcert.Spec.target Require Import PtxAtomics.
Import ListNotations.

(** ** 1. Architecture Support & Negative Controls *)

Definition training_arch_supportedb (arch : string) : bool :=
  String.eqb arch "sm_80"%string || String.eqb arch "sm_90a"%string.

Lemma training_arch_supported_iff : forall arch,
  training_arch_supportedb arch = true <->
  arch = "sm_80"%string \/ arch = "sm_90a"%string.
Proof.
  intro arch. unfold training_arch_supportedb.
  rewrite Bool.orb_true_iff, !String.eqb_eq. reflexivity.
Qed.

Lemma training_arch_implies_ptx_atom : forall arch,
  training_arch_supportedb arch = true ->
  ptx_atom_arch_supportedb arch = true.
Proof.
  intros arch H. exact H.
Qed.

(** Negative control 1: any architecture other than [sm_80] or [sm_90a] is rejected. *)
Theorem training_arch_rejects_unsupported : forall arch,
  arch <> "sm_80"%string ->
  arch <> "sm_90a"%string ->
  training_arch_supportedb arch = false.
Proof.
  intros arch H80 H90.
  destruct (training_arch_supportedb arch) eqn:Heq; [|reflexivity].
  apply training_arch_supported_iff in Heq.
  destruct Heq; contradiction.
Qed.

Corollary training_arch_rejects_sm70 :
  training_arch_supportedb "sm_70"%string = false.
Proof. reflexivity. Qed.

(** ** 2. Constructive Rational Vector Algebra *)

Open Scope Q_scope.

Fixpoint qsum (xs : list Q) : Q :=
  match xs with
  | [] => 0
  | x :: rest => x + qsum rest
  end.

Fixpoint qdot (xs ys : list Q) : Q :=
  match xs, ys with
  | x :: xr, y :: yr => x * y + qdot xr yr
  | _, _ => 0
  end.

Fixpoint qmul_pw (xs ys : list Q) : list Q :=
  match xs, ys with
  | x :: xr, y :: yr => (x * y) :: qmul_pw xr yr
  | _, _ => []
  end.

Fixpoint qadd_pw (xs ys : list Q) : list Q :=
  match xs, ys with
  | x :: xr, y :: yr => (x + y) :: qadd_pw xr yr
  | _, _ => []
  end.

Fixpoint qsub_pw (xs ys : list Q) : list Q :=
  match xs, ys with
  | x :: xr, y :: yr => (x - y) :: qsub_pw xr yr
  | _, _ => []
  end.

Definition qscale (s : Q) (xs : list Q) : list Q :=
  map (fun x => s * x) xs.

Lemma qsum_app : forall (xs ys : list Q),
  qsum (xs ++ ys)%list == qsum xs + qsum ys.
Proof.
  induction xs as [|x xr IH]; intro ys; cbn.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma qsum_scale : forall s xs,
  qsum (qscale s xs) == s * qsum xs.
Proof.
  intros s xs. induction xs as [|x xr IH]; cbn.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma qsum_add_pw : forall xs ys,
  length xs = length ys ->
  qsum (qadd_pw xs ys) == qsum xs + qsum ys.
Proof.
  induction xs as [|x xr IH]; intros [|y yr] Hlen; cbn in *; try discriminate.
  - ring.
  - rewrite IH by lia. ring.
Qed.

Lemma qsum_sub_pw : forall xs ys,
  length xs = length ys ->
  qsum (qsub_pw xs ys) == qsum xs - qsum ys.
Proof.
  induction xs as [|x xr IH]; intros [|y yr] Hlen; cbn in *; try discriminate.
  - ring.
  - rewrite IH by lia. ring.
Qed.

Lemma qsum_repeat : forall n c,
  qsum (repeat c n) == inject_Z (Z.of_nat n) * c.
Proof.
  induction n as [|n IH]; intro c; cbn [repeat qsum].
  - ring.
  - rewrite IH.
    rewrite Nat2Z.inj_succ, <- Z.add_1_r, inject_Z_plus. ring.
Qed.

Lemma qdot_scale_right : forall s xs ys,
  qdot xs (qscale s ys) == s * qdot xs ys.
Proof.
  intros s xs. unfold qscale. induction xs as [|x xr IH]; intros [|y yr]; cbn.
  - ring.
  - ring.
  - ring.
  - rewrite IH. ring.
Qed.

Lemma qdot_add_right : forall xs ys zs,
  length ys = length zs ->
  qdot xs (qadd_pw ys zs) == qdot xs ys + qdot xs zs.
Proof.
  induction xs as [|x xr IH]; intros [|y yr] [|z zr] Hlen; cbn in *; try discriminate; try ring.
  rewrite IH by lia. ring.
Qed.

Lemma qdot_nil_right : forall xs,
  qdot xs [] == 0.
Proof.
  destruct xs; cbn; reflexivity.
Qed.

Lemma qdot_repeat_zero : forall n xs,
  qdot xs (repeat 0 n) == 0.
Proof.
  induction n as [|n IH]; intros [|x xr]; cbn; try ring.
  rewrite IH. ring.
Qed.

Lemma inject_Z_nat_nonzero : forall n,
  (0 < n)%nat -> ~ (inject_Z (Z.of_nat n) == 0).
Proof.
  intros n Hn Heq.
  unfold Qeq in Heq; cbn in Heq. lia.
Qed.

(** ** 3. Row-Parallel Write Disjointness & Atomic Reduction Safety *)

Definition row_offset (row col cols : Z) : Z :=
  (row * cols + col)%Z.

Theorem row_parallel_disjoint : forall row1 row2 col1 col2 cols,
  row1 <> row2 ->
  (0 <= col1 < cols)%Z ->
  (0 <= col2 < cols)%Z ->
  row_offset row1 col1 cols <> row_offset row2 col2 cols.
Proof.
  intros row1 row2 col1 col2 cols Hneq [Hc1lo Hc1hi] [Hc2lo Hc2hi] Heq.
  unfold row_offset in Heq.
  assert (Hdiff : ((row1 - row2) * cols = col2 - col1)%Z) by lia.
  assert (Hcases : (row1 - row2 <= -1 \/ row1 - row2 >= 1)%Z) by lia.
  destruct Hcases as [Hneg | Hpos]; nia.
Qed.

Theorem elem_byte_offset_disjoint : forall idx1 idx2,
  idx1 <> idx2 ->
  (idx1 * 4 <> idx2 * 4)%Z.
Proof.
  intros idx1 idx2 Hneq Heq. lia.
Qed.

Definition training_f32_atomic_inst (alloc : nat) (idx cols : Z) : ptx_atom_inst := {|
  pai_space := PtxGlobal;
  pai_scope := ScopeGpu;
  pai_sem := SemRelaxed;
  pai_op := AtomAddF32;
  pai_alloc := alloc;
  pai_base := 0%Z;
  pai_offset := (idx * 4)%Z;
  pai_alloc_size := (cols * 4)%Z;
  pai_domain := GlobalDomain;
|}.

Theorem training_f32_atomic_inst_valid : forall arch alloc idx cols,
  training_arch_supportedb arch = true ->
  (0 <= idx < cols)%Z ->
  ptx_atom_inst_validb arch (training_f32_atomic_inst alloc idx cols) = true.
Proof.
  intros arch alloc idx cols Harch [Hlo Hhi].
  unfold ptx_atom_inst_validb, training_f32_atomic_inst; cbn.
  rewrite (training_arch_implies_ptx_atom arch Harch).
  assert (H1 : (0 <=? idx * 4)%Z = true) by (apply Z.leb_le; lia).
  assert (H2 : (idx * 4 + 4 <=? cols * 4)%Z = true) by (apply Z.leb_le; lia).
  assert (H3 : ((idx * 4) mod 4 =? 0)%Z = true)
    by (apply Z.eqb_eq; apply Z.mod_mul; lia).
  rewrite H1, H2, H3; reflexivity.
Qed.

Theorem training_f32_atomic_targets_region : forall alloc idx cols,
  (0 <= idx < cols)%Z ->
  let reg := {|
    rr_alloc := alloc; rr_offset := 0%Z; rr_length := (cols * 4)%Z;
    rr_op := AtomAddF32; rr_scope := GlobalDomain
  |} in
  ptx_atom_targets_regionb (training_f32_atomic_inst alloc idx cols) reg = true.
Proof.
  intros alloc idx cols [Hlo Hhi] reg.
  unfold ptx_atom_targets_regionb, word_in_regionb, training_f32_atomic_inst, reg; cbn.
  rewrite Nat.eqb_refl.
  assert (H1 : (0 <=? idx * 4)%Z = true) by (apply Z.leb_le; lia).
  assert (H2 : (idx * 4 + 4 <=? cols * 4)%Z = true) by (apply Z.leb_le; lia).
  assert (H3 : ((idx * 4) mod 4 =? 0)%Z = true)
    by (apply Z.eqb_eq; apply Z.mod_mul; lia).
  rewrite H1, H2, H3; reflexivity.
Qed.

(** ** 4. RMSNorm & LayerNorm Backward Identities *)

Definition rmsnorm_dot_coeff (N : nat) (rstd : Q) (g dy x : list Q) : Q :=
  (qdot (qmul_pw g dy) x * (rstd * rstd)) / inject_Z (Z.of_nat N).

Definition rmsnorm_dx_elem (rstd c g_j dy_j x_j : Q) : Q :=
  rstd * (g_j * dy_j - x_j * c).

Definition rmsnorm_dx_direct (N : nat) (rstd : Q) (g dy x : list Q) (g_j dy_j x_j : Q) : Q :=
  rstd * g_j * dy_j - (rstd * rstd * rstd) * x_j * (qdot (qmul_pw g dy) x / inject_Z (Z.of_nat N)).

Theorem rmsnorm_dx_decomposition : forall N rstd g dy x g_j dy_j x_j,
  (0 < N)%nat ->
  rmsnorm_dx_elem rstd (rmsnorm_dot_coeff N rstd g dy x) g_j dy_j x_j ==
  rmsnorm_dx_direct N rstd g dy x g_j dy_j x_j.
Proof.
  intros N rstd g dy x g_j dy_j x_j HN.
  unfold rmsnorm_dx_elem, rmsnorm_dot_coeff, rmsnorm_dx_direct.
  field. apply inject_Z_nat_nonzero; exact HN.
Qed.

Definition rmsnorm_dgamma_contrib (rstd dy_j x_j : Q) : Q :=
  dy_j * (x_j * rstd).

Definition layernorm_c1 (N : nat) (g dy : list Q) : Q :=
  qsum (qmul_pw g dy) / inject_Z (Z.of_nat N).

Definition layernorm_c2 (N : nat) (g dy xhat : list Q) : Q :=
  qdot (qmul_pw g dy) xhat / inject_Z (Z.of_nat N).

Definition layernorm_dx_elem (rstd c1 c2 g_j dy_j xhat_j : Q) : Q :=
  rstd * (g_j * dy_j - c1 - xhat_j * c2).

Definition layernorm_dx_row (rstd c1 c2 : Q) (g dy xhat : list Q) : list Q :=
  qscale rstd (qsub_pw (qsub_pw (qmul_pw g dy) (repeat c1 (length g))) (qscale c2 xhat)).

Lemma length_qmul_pw : forall xs ys,
  length xs = length ys -> length (qmul_pw xs ys) = length xs.
Proof.
  induction xs as [|x xr IH]; intros [|y yr] H; cbn in *; try discriminate; auto.
Qed.

Lemma length_qadd_pw : forall xs ys,
  length xs = length ys -> length (qadd_pw xs ys) = length xs.
Proof.
  induction xs as [|x xr IH]; intros [|y yr] H; cbn in *; try discriminate; auto.
Qed.

Lemma length_qsub_pw : forall xs ys,
  length xs = length ys -> length (qsub_pw xs ys) = length xs.
Proof.
  induction xs as [|x xr IH]; intros [|y yr] H; cbn in *; try discriminate; auto.
Qed.

(** LayerNorm backward zero-mean invariant: when the normalized row [xhat] has
    zero sum, the resulting [dX] row also sums to [0]. *)
Theorem layernorm_dx_zero_sum : forall rstd g dy xhat,
  (0 < length g)%nat ->
  length g = length dy ->
  length g = length xhat ->
  qsum xhat == 0 ->
  qsum (layernorm_dx_row rstd (layernorm_c1 (length g) g dy)
          (layernorm_c2 (length g) g dy xhat) g dy xhat) == 0.
Proof.
  intros rstd g dy xhat Hpos Hlen1 Hlen2 Hxhat0.
  unfold layernorm_dx_row, layernorm_c1, layernorm_c2.
  rewrite qsum_scale.
  rewrite qsum_sub_pw.
  - rewrite qsum_sub_pw.
    + rewrite qsum_repeat, qsum_scale, Hxhat0.
      field. apply inject_Z_nat_nonzero; exact Hpos.
    + rewrite length_qmul_pw, repeat_length; auto.
  - rewrite length_qsub_pw.
    + unfold qscale. rewrite length_qmul_pw, length_map; auto.
    + rewrite length_qmul_pw, repeat_length; auto.
Qed.

(** ** 5. Cross-Entropy / Online Softmax Backward Identities *)

Definition ce_target_validb (V : nat) (t : Z) : bool :=
  ((0 <=? t) && (t <? Z.of_nat V))%Z.

Lemma ce_target_valid_iff : forall V t,
  ce_target_validb V t = true <-> (0 <= t < Z.of_nat V)%Z.
Proof.
  intros V t. unfold ce_target_validb.
  rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt. reflexivity.
Qed.

(** Negative control 2: out-of-bounds target index is rejected. *)
Theorem ce_target_oob_rejected : forall V t,
  (t < 0 \/ Z.of_nat V <= t)%Z ->
  ce_target_validb V t = false.
Proof.
  intros V t Hoob.
  destruct (ce_target_validb V t) eqn:Heq; [|reflexivity].
  apply ce_target_valid_iff in Heq. lia.
Qed.

Definition one_hot (t j : nat) : Q :=
  if Nat.eqb j t then 1 else 0.

Definition ce_dlogit_elem (scale p : Q) (t j : nat) : Q :=
  (p - one_hot t j) * scale.

Lemma ce_dlogit_at_target : forall scale p t,
  ce_dlogit_elem scale p t t == (p - 1) * scale.
Proof.
  intros scale p t. unfold ce_dlogit_elem, one_hot.
  rewrite Nat.eqb_refl. reflexivity.
Qed.

Lemma ce_dlogit_off_target : forall scale p t j,
  j <> t ->
  ce_dlogit_elem scale p t j == p * scale.
Proof.
  intros scale p t j Hneq. unfold ce_dlogit_elem, one_hot.
  destruct (Nat.eqb j t) eqn:Heq.
  - apply Nat.eqb_eq in Heq. contradiction.
  - ring.
Qed.

Fixpoint ce_dlogit_row_from (scale : Q) (t start : nat) (ps : list Q) : list Q :=
  match ps with
  | [] => []
  | p :: pr => ce_dlogit_elem scale p t start :: ce_dlogit_row_from scale t (S start) pr
  end.

Definition ce_dlogit_row (scale : Q) (t : nat) (ps : list Q) : list Q :=
  ce_dlogit_row_from scale t 0 ps.

Lemma qsum_ce_dlogit_row_from_absent : forall scale t start ps,
  (t < start)%nat ->
  qsum (ce_dlogit_row_from scale t start ps) == qsum ps * scale.
Proof.
  intros scale t start ps. revert start.
  induction ps as [|p pr IH]; intros start Hlt; cbn.
  - ring.
  - rewrite ce_dlogit_off_target by lia.
    rewrite IH by lia. ring.
Qed.

Lemma qsum_ce_dlogit_row_from_present : forall scale t start ps,
  (start <= t < start + length ps)%nat ->
  qsum (ce_dlogit_row_from scale t start ps) == (qsum ps - 1) * scale.
Proof.
  intros scale t start ps. revert start.
  induction ps as [|p pr IH]; intros start [Hlo Hhi]; cbn in *.
  - lia.
  - destruct (Nat.eq_dec start t) as [-> | Hneq].
    + rewrite ce_dlogit_at_target.
      rewrite qsum_ce_dlogit_row_from_absent by lia. ring.
    + rewrite ce_dlogit_off_target by lia.
      rewrite IH by lia. ring.
Qed.

(** Cross-entropy backward zero-sum conservation: when probabilities sum to [1]
    and target [t < length ps], the gradient row sums to [0]. *)
Theorem ce_dlogit_zero_sum : forall scale t ps,
  (t < length ps)%nat ->
  qsum ps == 1 ->
  qsum (ce_dlogit_row scale t ps) == 0.
Proof.
  intros scale t ps Ht Hsum1.
  unfold ce_dlogit_row.
  rewrite qsum_ce_dlogit_row_from_present by lia.
  rewrite Hsum1. ring.
Qed.

(** ** 6. FlashAttention Backward Identities *)

Definition flash_D_row (dO_i O_i : list Q) : Q :=
  qdot dO_i O_i.

Definition flash_dS_elem (P_ij dP_ij D_i : Q) : Q :=
  P_ij * (dP_ij - D_i).

(** Weighted sum of value rows [sum_j P_{i,j} * V_j] for head dimension [d]. *)
Fixpoint flash_weighted_v_sum (d : nat) (Ps : list Q) (Vs : list (list Q)) : list Q :=
  match Ps, Vs with
  | p :: pr, v :: vr => qadd_pw (qscale p v) (flash_weighted_v_sum d pr vr)
  | _, _ => repeat 0 d
  end.

Lemma length_flash_weighted_v_sum : forall d Ps Vs,
  Forall (fun v => length v = d) Vs ->
  length (flash_weighted_v_sum d Ps Vs) = d.
Proof.
  intros d Ps. induction Ps as [|p pr IH]; intros [|v vr] Hfa; cbn.
  - apply repeat_length.
  - apply repeat_length.
  - apply repeat_length.
  - inversion Hfa; subst.
    rewrite length_qadd_pw.
    + unfold qscale. rewrite length_map. reflexivity.
    + unfold qscale. rewrite length_map, IH; auto.
Qed.

Fixpoint flash_P_dot_dP (dO_i : list Q) (Ps : list Q) (Vs : list (list Q)) : Q :=
  match Ps, Vs with
  | p :: pr, v :: vr => p * qdot dO_i v + flash_P_dot_dP dO_i pr vr
  | _, _ => 0
  end.

(** Core FlashAttention backward preprocessing identity:
    [D_i = dO_i . O_i = sum_j P_{i,j} * (dO_i . V_j) = sum_j P_{i,j} * dP_{i,j}]. *)
Theorem flash_D_equals_P_dot_dP : forall d dO_i Ps Vs,
  Forall (fun v => length v = d) Vs ->
  flash_D_row dO_i (flash_weighted_v_sum d Ps Vs) == flash_P_dot_dP dO_i Ps Vs.
Proof.
  intros d dO_i Ps. induction Ps as [|p pr IH]; intros [|v vr] Hfa; cbn.
  - unfold flash_D_row. apply qdot_repeat_zero.
  - unfold flash_D_row. apply qdot_repeat_zero.
  - unfold flash_D_row. apply qdot_repeat_zero.
  - inversion Hfa; subst.
    unfold flash_D_row in *.
    rewrite qdot_add_right.
    + rewrite qdot_scale_right, IH by assumption. ring.
    + unfold qscale. rewrite length_map, length_flash_weighted_v_sum; auto.
Qed.

(** Recomputing [P_{i,j} = exp(S_{i,j} - L_i)] matches [exp(S_{i,j}) / exp(L_i)]
    for any exponential model satisfying the subtraction law (hypothesis, not axiom). *)
Theorem flash_P_recompute_correspondence :
  forall (exp_fn : Q -> Q) (S_ij L_i denom : Q),
    (forall a b, ~ (exp_fn b == 0) -> exp_fn (a - b) == exp_fn a / exp_fn b) ->
    exp_fn L_i == denom ->
    ~ (denom == 0) ->
    exp_fn (S_ij - L_i) == exp_fn S_ij / denom.
Proof.
  intros exp_fn S_ij L_i denom Hsub HL Hnz.
  rewrite Hsub.
  - rewrite HL. reflexivity.
  - rewrite HL. exact Hnz.
Qed.

(** Block-owned [dK]/[dV] write disjointness across KV tiles:
    distinct KV rows [j1 <> j2] write to disjoint [(j, d)] offsets. *)
Theorem flash_dk_dv_tile_disjoint : forall j1 j2 d1 d2 head_dim,
  j1 <> j2 ->
  (0 <= d1 < head_dim)%Z ->
  (0 <= d2 < head_dim)%Z ->
  row_offset j1 d1 head_dim <> row_offset j2 d2 head_dim.
Proof.
  exact row_parallel_disjoint.
Qed.

(** ** 7. Fused AdamW Optimizer Step & Positive Denominator Guarantee *)

Definition Qlt_bool (a b : Q) : bool :=
  match Qcompare a b with
  | Lt => true
  | _ => false
  end.

Definition Qle_bool (a b : Q) : bool :=
  match Qcompare a b with
  | Gt => false
  | _ => true
  end.

Lemma Qlt_bool_iff : forall a b, Qlt_bool a b = true <-> a < b.
Proof.
  intros a b. unfold Qlt_bool.
  pose proof (Qcompare_spec a b) as Hspec.
  destruct (Qcompare a b); inversion Hspec; split; intros; try discriminate; try reflexivity; lra.
Qed.

Lemma Qle_bool_iff : forall a b, Qle_bool a b = true <-> a <= b.
Proof.
  intros a b. unfold Qle_bool.
  pose proof (Qcompare_spec a b) as Hspec.
  destruct (Qcompare a b); inversion Hspec; split; intros; try discriminate; try reflexivity; lra.
Qed.

Definition adamw_hparams_validb (lr beta1 beta2 eps wd : Q) : bool :=
  Qlt_bool 0 lr &&
  Qle_bool 0 beta1 && Qlt_bool beta1 1 &&
  Qle_bool 0 beta2 && Qlt_bool beta2 1 &&
  Qlt_bool 0 eps &&
  Qle_bool 0 wd.

Lemma adamw_hparams_valid_iff : forall lr beta1 beta2 eps wd,
  adamw_hparams_validb lr beta1 beta2 eps wd = true <->
  0 < lr /\ 0 <= beta1 /\ beta1 < 1 /\ 0 <= beta2 /\ beta2 < 1 /\ 0 < eps /\ 0 <= wd.
Proof.
  intros lr beta1 beta2 eps wd. unfold adamw_hparams_validb.
  rewrite !Bool.andb_true_iff, !Qlt_bool_iff, !Qle_bool_iff.
  tauto.
Qed.

(** Negative control 3: non-positive [eps], non-positive [lr], or out-of-range [beta]
    are rejected by [adamw_hparams_validb]. *)
Theorem adamw_nonpositive_eps_rejected : forall lr beta1 beta2 eps wd,
  eps <= 0 ->
  adamw_hparams_validb lr beta1 beta2 eps wd = false.
Proof.
  intros lr beta1 beta2 eps wd Heps.
  destruct (adamw_hparams_validb lr beta1 beta2 eps wd) eqn:Hv; [|reflexivity].
  apply adamw_hparams_valid_iff in Hv. lra.
Qed.

Theorem adamw_nonpositive_lr_rejected : forall lr beta1 beta2 eps wd,
  lr <= 0 ->
  adamw_hparams_validb lr beta1 beta2 eps wd = false.
Proof.
  intros lr beta1 beta2 eps wd Hlr.
  destruct (adamw_hparams_validb lr beta1 beta2 eps wd) eqn:Hv; [|reflexivity].
  apply adamw_hparams_valid_iff in Hv. lra.
Qed.

Theorem adamw_invalid_beta_rejected : forall lr beta1 beta2 eps wd,
  (beta1 < 0 \/ 1 <= beta1 \/ beta2 < 0 \/ 1 <= beta2) ->
  adamw_hparams_validb lr beta1 beta2 eps wd = false.
Proof.
  intros lr beta1 beta2 eps wd Hbad.
  destruct (adamw_hparams_validb lr beta1 beta2 eps wd) eqn:Hv; [|reflexivity].
  apply adamw_hparams_valid_iff in Hv. lra.
Qed.

Definition adamw_m_next (beta1 m g : Q) : Q :=
  beta1 * m + (1 - beta1) * g.

Definition adamw_v_next (beta2 v g : Q) : Q :=
  beta2 * v + (1 - beta2) * (g * g).

Definition adamw_param_next (w lr wd m_hat denom : Q) : Q :=
  w * (1 - lr * wd) - lr * (m_hat / denom).

Lemma q_square_nonneg : forall g : Q, 0 <= g * g.
Proof.
  intro g.
  destruct (Qlt_le_dec g 0) as [Hneg | Hpos].
  - assert (0 <= (-g) * (-g)) by (apply Qmult_le_0_compat; lra).
    lra.
  - apply Qmult_le_0_compat; lra.
Qed.

Theorem adamw_v_next_nonneg : forall beta2 v g,
  0 <= beta2 ->
  beta2 <= 1 ->
  0 <= v ->
  0 <= adamw_v_next beta2 v g.
Proof.
  intros beta2 v g Hb0 Hb1 Hv.
  unfold adamw_v_next.
  assert (H1 : 0 <= beta2 * v) by (apply Qmult_le_0_compat; lra).
  assert (H2 : 0 <= (1 - beta2) * (g * g)).
  { apply Qmult_le_0_compat; [lra | apply q_square_nonneg]. }
  lra.
Qed.

Theorem adamw_v_hat_nonneg : forall v_next bc2,
  0 <= v_next ->
  0 < bc2 ->
  0 <= v_next / bc2.
Proof.
  intros v_next bc2 Hv Hbc.
  unfold Qdiv.
  apply Qmult_le_0_compat; [exact Hv|].
  apply Qlt_le_weak, Qinv_lt_0_compat; exact Hbc.
Qed.

(** Positive denominator guarantee: for any [sqrt_v_hat >= 0] and [eps > 0],
    [sqrt_v_hat + eps >= eps > 0], preventing division by zero. *)
Theorem adamw_denom_positive : forall sqrt_v_hat eps,
  0 <= sqrt_v_hat ->
  0 < eps ->
  0 < eps /\ eps <= sqrt_v_hat + eps /\ 0 < sqrt_v_hat + eps.
Proof.
  intros s eps Hs Heps. lra.
Qed.

(** Decoupled weight decay algebraic equivalence. *)
Theorem adamw_decoupled_weight_decay_equiv : forall w lr wd m_hat denom,
  ~ (denom == 0) ->
  adamw_param_next w lr wd m_hat denom == w - lr * (wd * w + m_hat / denom).
Proof.
  intros w lr wd m_hat denom Hnz.
  unfold adamw_param_next. field. exact Hnz.
Qed.
