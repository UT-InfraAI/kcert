(** * Derived Fused-Kernel Numerical & Domain-Discharge Proofs for Trainium.

    All theorems in this module are derived purely over [ZArith] and [QArith]
    without Reals axioms or admitted proofs (100% [Closed under the global context]):
    - BF16 I/O output rounding composition ([trn_bf16_output_round_error])
    - Fused [Add + RMSNorm + BF16 cast + Matmul]:
      - Zero-premise VPU [rsqrt] domain discharge for arbitrary bounded residual
        vectors [a, b] and [eps > 0] ([trn_add_rmsnorm_denom_in_rsqrt_domain])
      - Multi-step BF16 -> FP32 [nc_matmul] chain error ([trn_bf16_matmul_chain_error])
      - End-to-end fused [Add + RMSNorm + BF16 + Matmul] error envelope composition
        ([trn_add_rmsnorm_gemm_error_envelope])
    - Fused [BatchMatmul + Online Softmax]:
      - Zero-premise VPU [reciprocal] domain discharge for any non-empty max-shifted
        BMM score row ([trn_bmm_softmax_sum_in_reciprocal_domain])
      - Negative control rejecting [0] from both [reciprocal] and [rsqrt] domains
        ([trn_bmm_softmax_negative_control_zero_rejected]). *)

From Stdlib Require Import ZArith.ZArith QArith.QArith QArith.Qabs
  Lists.List Arith.PeanoNat Bool.Bool Lia Lqa.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaEnvelope MmaBFloatNumerics
  TrnTensorEngine TrnVectorActivation.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Analyses.trainium Require Import TrnDomainDischargeTheory.
Import ListNotations.

Local Lemma Qmult_le_compat_l : forall x y z : Q,
  (x <= y -> 0 <= z -> z * x <= z * y)%Q.
Proof.
  intros x y z Hxy Hz.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; assumption.
Qed.

(** ** 1. BF16 I/O Output Rounding Composition *)

Section BF16OutputRounding.
Open Scope Q_scope.

Theorem trn_bf16_output_round_error : forall (y y_ref y_bf16 eps u_bf16 eta_bf16 : Q),
  0 <= eps ->
  0 <= u_bf16 ->
  Qabs (y - y_ref) <= eps ->
  Qabs (y_bf16 - y) <= u_bf16 * Qabs y + eta_bf16 ->
  Qabs (y_bf16 - y_ref) <= (1 + u_bf16) * eps + u_bf16 * Qabs y_ref + eta_bf16.
Proof.
  intros y y_ref y_bf16 eps u_bf16 eta_bf16 Heps Hu Happrox Hround.
  assert (Htri1 : Qabs (y_bf16 - y_ref) <= Qabs (y_bf16 - y) + Qabs (y - y_ref)).
  { setoid_replace (y_bf16 - y_ref) with ((y_bf16 - y) + (y - y_ref)) by ring.
    apply Qabs_triangle. }
  pose proof (Qabs_triangle (y - y_ref) y_ref) as Htri2.
  setoid_replace ((y - y_ref) + y_ref) with y in Htri2 by ring.
  assert (Hy : Qabs y <= eps + Qabs y_ref) by lra.
  assert (Hmul : u_bf16 * Qabs y <= u_bf16 * (eps + Qabs y_ref)).
  { apply Qmult_le_compat_l; [exact Hy | exact Hu]. }
  assert (Hexp : u_bf16 * (eps + Qabs y_ref) == u_bf16 * eps + u_bf16 * Qabs y_ref) by ring.
  assert (Hgoal_eq : (1 + u_bf16) * eps + u_bf16 * Qabs y_ref + eta_bf16 ==
                     u_bf16 * eps + u_bf16 * Qabs y_ref + eta_bf16 + eps) by ring.
  lra.
Qed.

(** Concrete specialization for IEEE BF16 unit roundoff [u_bf16 = 2^-8 = 1/256]. *)
Definition trn_u_bf16 : Q := 1 # 256.

Theorem trn_bf16_output_round_error_concrete : forall (y y_ref y_bf16 eps eta_bf16 : Q),
  0 <= eps ->
  Qabs (y - y_ref) <= eps ->
  Qabs (y_bf16 - y) <= trn_u_bf16 * Qabs y + eta_bf16 ->
  Qabs (y_bf16 - y_ref) <= (257 # 256) * eps + trn_u_bf16 * Qabs y_ref + eta_bf16.
Proof.
  intros y y_ref y_bf16 eps eta_bf16 Heps Happrox Hround.
  pose proof (trn_bf16_output_round_error y y_ref y_bf16 eps trn_u_bf16 eta_bf16
                Heps ltac:(unfold trn_u_bf16; lra) Happrox Hround) as H.
  assert (Hcoef : (1 + trn_u_bf16) * eps == (257 # 256) * eps) by (unfold trn_u_bf16; ring).
  lra.
Qed.

End BF16OutputRounding.

(** ** 2. Fused [Add + RMSNorm + Matmul] Domain Discharge & Error Composition *)

Section FusedAddRmsNormMatmul.
Open Scope Z_scope.

Definition trn_vec_add (a b : list Z) : list Z :=
  map (fun p => fst p + snd p) (combine a b).

Local Lemma trn_vec_add_length : forall a b,
  length a = length b ->
  length (trn_vec_add a b) = length a.
Proof.
  intros a b Hlen.
  unfold trn_vec_add. rewrite length_map, length_combine, Hlen, Nat.min_id. reflexivity.
Qed.

Local Lemma trn_vec_add_nonempty : forall a b,
  length a = length b ->
  a <> [] ->
  trn_vec_add a b <> [].
Proof.
  intros [|x a'] [|y b'] Hlen Hne; cbn in *; try discriminate; try contradiction.
Qed.

Local Lemma trn_vec_add_abs_bound : forall Ba Bb a b,
  Forall (fun x => Z.abs x <= Ba) a ->
  Forall (fun y => Z.abs y <= Bb) b ->
  Forall (fun z => Z.abs z <= Ba + Bb) (trn_vec_add a b).
Proof.
  intros Ba Bb a.
  induction a as [|x a' IH]; intros [|y b'] Ha Hb; cbn; try constructor.
  - inversion Ha; inversion Hb; subst.
    pose proof (Z.abs_triangle x y). lia.
  - inversion Ha; inversion Hb; subst.
    apply IH; assumption.
Qed.

(** Zero-premise VPU [rsqrt] domain discharge for fused [Add(a, b) -> RMSNorm]:
    for any non-empty equal-length residual vectors [a, b] bounded by [Ba, Bb]
    and [eps_scaled > 0], [mean((a_i + b_i)^2) + eps >= eps > 0] lies strictly
    inside [trn_in_domain_q env]. *)
Theorem trn_add_rmsnorm_denom_in_rsqrt_domain : forall env scale Ba Bb eps_scaled a b,
  0 < scale ->
  0 <= Ba ->
  0 <= Bb ->
  0 < eps_scaled ->
  length a = length b ->
  a <> [] ->
  0 < tde_lo_den env ->
  0 < tde_hi_den env ->
  tde_lo_num env * (scale * scale) <= eps_scaled * tde_lo_den env ->
  ((Ba + Bb) * (Ba + Bb) + eps_scaled) * tde_hi_den env <= tde_hi_num env * (scale * scale) ->
  Forall (fun x => Z.abs x <= Ba) a ->
  Forall (fun y => Z.abs y <= Bb) b ->
  let n := Z.of_nat (length a) in
  trn_in_domain_q env
    (trn_sum_squares (trn_vec_add a b) + n * eps_scaled)
    (n * (scale * scale)).
Proof.
  intros env scale Ba Bb eps_scaled a b Hscale HBa HBb Heps Hlen Hne Hlo_den Hhi_den Hlo Hhi Ha Hb n.
  pose proof (trn_rmsnorm_denom_in_rsqrt_domain env scale (Ba + Bb) eps_scaled (trn_vec_add a b)
    Hscale ltac:(lia) Heps (trn_vec_add_nonempty a b Hlen Hne) Hlo_den Hhi_den Hlo Hhi
    (trn_vec_add_abs_bound Ba Bb a b Ha Hb)) as Hdom.
  rewrite (trn_vec_add_length a b Hlen) in Hdom.
  exact Hdom.
Qed.

Theorem trn_add_rmsnorm_denom_in_trn1_rsqrt_domain : forall scale Ba Bb eps_scaled a b,
  0 < scale ->
  0 <= Ba ->
  0 <= Bb ->
  0 < eps_scaled ->
  length a = length b ->
  a <> [] ->
  scale * scale <= eps_scaled * 1000000 ->
  (Ba + Bb) * (Ba + Bb) + eps_scaled <= 1000000 * (scale * scale) ->
  Forall (fun x => Z.abs x <= Ba) a ->
  Forall (fun y => Z.abs y <= Bb) b ->
  let n := Z.of_nat (length a) in
  trn_in_domain_q (trn1_lut_params TrnActRsqrt)
    (trn_sum_squares (trn_vec_add a b) + n * eps_scaled)
    (n * (scale * scale)).
Proof.
  intros scale Ba Bb eps_scaled a b Hscale HBa HBb Heps Hlen Hne Hlo Hhi Ha Hb n.
  apply (trn_add_rmsnorm_denom_in_rsqrt_domain (trn1_lut_params TrnActRsqrt)
           scale Ba Bb eps_scaled a b);
    try assumption; cbn [trn1_lut_params tde_lo_num tde_lo_den tde_hi_num tde_hi_den]; lia.
Qed.

(** Multi-step BF16 -> FP32 [nc_matmul] accumulation chain over [MmaEnvelope]
    and [TrnTensorEngine.trn_nc_matmul_bf16_conformance]. *)
Inductive trn_bf16_matmul_accum_chain
    (params : mma_envelope_parameters)
    (native_accum : mma_dot -> Z -> Prop)
    : Z -> list (list Z * list Z) -> Z -> Prop :=
| TrnBf16AccDone : forall acc,
    trn_bf16_matmul_accum_chain params native_accum acc [] acc
| TrnBf16AccStep : forall acc lhs rhs mid rest final,
    mma_guardb bf16_mma_normal_spec params
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := acc |} = true ->
    native_accum {| mma_left := lhs; mma_right := rhs; mma_accumulator := acc |} mid ->
    trn_bf16_matmul_accum_chain params native_accum mid rest final ->
    trn_bf16_matmul_accum_chain params native_accum acc ((lhs, rhs) :: rest) final.

Inductive trn_bf16_matmul_chain
    (params : mma_envelope_parameters)
    (native_overwrite : list Z -> list Z -> Z -> Prop)
    (native_accum : mma_dot -> Z -> Prop)
    : list (list Z * list Z) -> Z -> Prop :=
| TrnBf16MatmulStart : forall lhs rhs first rest final,
    mma_guardb bf16_mma_normal_spec params
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := trn_fp32_pos_zero |} = true ->
    native_overwrite lhs rhs first ->
    trn_bf16_matmul_accum_chain params native_accum first rest final ->
    trn_bf16_matmul_chain params native_overwrite native_accum ((lhs, rhs) :: rest) final.

Local Lemma trn_bf16_pos_zero_units :
  floating_finite_units (mma_acc_format bf16_mma_normal_spec) trn_fp32_pos_zero = Some 0.
Proof. vm_compute. reflexivity. Qed.

Local Lemma trn_bf16_accum_chain_to_mma_chain : forall params native_accum seed steps final,
  mma_numerical_conformance bf16_mma_normal_spec params native_accum ->
  trn_bf16_matmul_accum_chain params native_accum seed steps final ->
  mma_chain bf16_mma_normal_spec params seed steps final.
Proof.
  intros params native_accum seed steps final Hconf Hch.
  induction Hch as [acc | acc lhs rhs mid rest final Hguard Hstep Hrest IH].
  - constructor.
  - econstructor; [eapply Hconf; eassumption | exact IH].
Qed.

Theorem trn_bf16_matmul_chain_error : forall params native_overwrite native_accum steps final products,
  trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
  trn_bf16_matmul_chain params native_overwrite native_accum steps final ->
  mma_chain_products bf16_mma_normal_spec steps = Some products ->
  exists final_units,
    floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
    Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
      accumulation_error_budget (length steps * mma_rounding_allowances params)
        (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products).
Proof.
  intros params native_overwrite native_accum steps final products [Hov Hacc] Hchain Hprod.
  inversion Hchain as [lhs rhs first rest final' Hguard Hfirst Hrest Heq1 Heq2]; subst.
  assert (Henv : mma_output_envelope bf16_mma_normal_spec params
    {| mma_left := lhs; mma_right := rhs; mma_accumulator := trn_fp32_pos_zero |} first).
  { apply Hov; [exact Hguard | split; [reflexivity | exact Hfirst]]. }
  assert (Hmchain : mma_chain bf16_mma_normal_spec params trn_fp32_pos_zero ((lhs, rhs) :: rest) final).
  { econstructor; [exact Henv | eapply trn_bf16_accum_chain_to_mma_chain; eassumption]. }
  pose proof (mma_chain_error bf16_mma_normal_spec params trn_fp32_pos_zero ((lhs, rhs) :: rest)
    final products 0 Hmchain Hprod trn_bf16_pos_zero_units) as [final_units [Hfin Hbound]].
  replace (mma_scale (mma_seed_scale bf16_mma_normal_spec) 0) with 0 in Hbound
    by (rewrite mma_scale_mul; ring).
  rewrite Z.abs_0, !Z.add_0_l in Hbound.
  exists final_units. split; [exact Hfin | exact Hbound].
Qed.

(** Pure [Q] dot product and weighted error sum for composing RMSNorm + BF16
    input perturbation with [MmaEnvelope] hardware contraction error. *)
Fixpoint q_dot (xs ws : list Q) : Q :=
  match xs, ws with
  | x :: xs', w :: ws' => (x * w + q_dot xs' ws')%Q
  | _, _ => 0%Q
  end.

Fixpoint q_abs_weighted_sum (ws : list Q) (es : list Q) : Q :=
  match ws, es with
  | w :: ws', e :: es' => (Qabs w * e + q_abs_weighted_sum ws' es')%Q
  | _, _ => 0%Q
  end.

Fixpoint q_fused_input_err_terms (eps_rms u_bf16 eta_bf16 : Q) (x_refs : list Q) : list Q :=
  match x_refs with
  | [] => []
  | xr :: rest =>
      (((1 + u_bf16) * eps_rms + u_bf16 * Qabs xr + eta_bf16)%Q)
        :: q_fused_input_err_terms eps_rms u_bf16 eta_bf16 rest
  end.

Local Lemma q_dot_perturbation_bound :
  forall eps_rms u_bf16 eta_bf16 x_hw x_ref x_bf16 ws,
    (0 <= eps_rms)%Q ->
    (0 <= u_bf16)%Q ->
    length x_hw = length x_ref ->
    length x_bf16 = length x_ref ->
    length ws = length x_ref ->
    Forall (fun p => (Qabs (fst p - snd p) <= eps_rms)%Q) (combine x_hw x_ref) ->
    Forall (fun p => (Qabs (fst p - snd p) <= u_bf16 * Qabs (snd p) + eta_bf16)%Q) (combine x_bf16 x_hw) ->
    (Qabs (q_dot x_bf16 ws - q_dot x_ref ws) <=
      q_abs_weighted_sum ws (q_fused_input_err_terms eps_rms u_bf16 eta_bf16 x_ref))%Q.
Proof.
  intros eps_rms u_bf16 eta_bf16 x_hw.
  induction x_hw as [|xh xh' IH];
    intros [|xr xr'] [|xb xb'] [|w ws'] Heps Hu Hlh Hlb Hlw Hrms Hbf;
    cbn [length combine q_dot q_abs_weighted_sum q_fused_input_err_terms] in *; try discriminate.
  inversion Hrms as [|? ? Hrms_hd Hrms_tl]; subst.
    inversion Hbf as [|? ? Hbf_hd Hbf_tl]; subst.
    cbn [fst snd] in Hrms_hd, Hbf_hd.
    pose proof (trn_bf16_output_round_error xh xr xb eps_rms u_bf16 eta_bf16
                  Heps Hu Hrms_hd Hbf_hd) as Hstep.
    pose proof (IH xr' xb' ws' Heps Hu ltac:(lia) ltac:(lia) ltac:(lia) Hrms_tl Hbf_tl) as Hrec.
    assert (Hsplit :
      ((xb * w + q_dot xb' ws') - (xr * w + q_dot xr' ws') ==
       (xb - xr) * w + (q_dot xb' ws' - q_dot xr' ws'))%Q) by ring.
    rewrite Hsplit.
    pose proof (Qabs_triangle ((xb - xr) * w) (q_dot xb' ws' - q_dot xr' ws')) as Htri.
    rewrite Qabs_Qmult in Htri.
    assert (Hw : (0 <= Qabs w)%Q) by apply Qabs_nonneg.
    assert (Hmul : (Qabs w * Qabs (xb - xr) <=
                    Qabs w * ((1 + u_bf16) * eps_rms + u_bf16 * Qabs xr + eta_bf16))%Q).
    { apply Qmult_le_compat_l; [exact Hstep | exact Hw]. }
    assert (Hcomm : (Qabs (xb - xr) * Qabs w == Qabs w * Qabs (xb - xr))%Q) by ring.
    lra.
Qed.

Local Lemma Qabs_inject_Z : forall z : Z,
  (Qabs (inject_Z z) == inject_Z (Z.abs z))%Q.
Proof.
  intro z.
  destruct (Z.le_gt_cases 0 z) as [Hz|Hz].
  - rewrite Z.abs_eq by lia.
    apply Qabs_pos. change 0%Q with (inject_Z 0). rewrite <- Zle_Qle. exact Hz.
  - rewrite Z.abs_neq by lia.
    rewrite Qabs_neg.
    + rewrite inject_Z_opp. reflexivity.
    + change 0%Q with (inject_Z 0). rewrite <- Zle_Qle. lia.
Qed.

(** End-to-end fused [Add + RMSNorm + BF16 cast + Matmul] error envelope:
    composes:
    1. RMSNorm relative/absolute error [eps_rms],
    2. BF16 quantization envelope [(u_bf16, eta_bf16)] via [trn_bf16_output_round_error],
    3. [TrnTensorEngine.trn_nc_matmul_bf16_conformance] / [MmaEnvelope] contraction
       error budget scaled by [1 / unit_scale] into [Q]. *)
Theorem trn_add_rmsnorm_gemm_error_envelope :
  forall params native_overwrite native_accum steps final products
         (unit_scale eps_rms u_bf16 eta_bf16 : Q)
         (x_hw x_ref x_bf16 ws : list Q),
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    trn_bf16_matmul_chain params native_overwrite native_accum steps final ->
    mma_chain_products bf16_mma_normal_spec steps = Some products ->
    (0 < unit_scale)%Q ->
    (0 <= eps_rms)%Q ->
    (0 <= u_bf16)%Q ->
    length x_hw = length x_ref ->
    length x_bf16 = length x_ref ->
    length ws = length x_ref ->
    Forall (fun p => (Qabs (fst p - snd p) <= eps_rms)%Q) (combine x_hw x_ref) ->
    Forall (fun p => (Qabs (fst p - snd p) <= u_bf16 * Qabs (snd p) + eta_bf16)%Q) (combine x_bf16 x_hw) ->
    (inject_Z (mma_sum products) / unit_scale == q_dot x_bf16 ws)%Q ->
    exists final_units,
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
      let y_hw := (inject_Z (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units) / unit_scale)%Q in
      let y_ref := q_dot x_ref ws in
      let mma_budget :=
        accumulation_error_budget (length steps * mma_rounding_allowances params)
          (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products) in
      (Qabs (y_hw - y_ref) <=
        inject_Z mma_budget / unit_scale +
        q_abs_weighted_sum ws (q_fused_input_err_terms eps_rms u_bf16 eta_bf16 x_ref))%Q.
Proof.
  intros params native_overwrite native_accum steps final products
         unit_scale eps_rms u_bf16 eta_bf16 x_hw x_ref x_bf16 ws
         Hconf Hchain Hprod Hunit Heps Hu Hlh Hlb Hlw Hrms Hbf Halign.
  destruct (trn_bf16_matmul_chain_error params native_overwrite native_accum steps final products
              Hconf Hchain Hprod) as [final_units [Hfin Hmma_z]].
  exists final_units. split; [exact Hfin|].
  cbn zeta.
  set (hw_z := mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units).
  set (mma_budget :=
    accumulation_error_budget (length steps * mma_rounding_allowances params)
      (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products)) in *.
  assert (Htri :
    (Qabs (inject_Z hw_z / unit_scale - q_dot x_ref ws) <=
     Qabs (inject_Z hw_z / unit_scale - q_dot x_bf16 ws) +
     Qabs (q_dot x_bf16 ws - q_dot x_ref ws))%Q).
  { setoid_replace (inject_Z hw_z / unit_scale - q_dot x_ref ws)%Q
      with ((inject_Z hw_z / unit_scale - q_dot x_bf16 ws) +
            (q_dot x_bf16 ws - q_dot x_ref ws))%Q by ring.
    apply Qabs_triangle. }
  assert (Hmma_q :
    (Qabs (inject_Z hw_z / unit_scale - q_dot x_bf16 ws) <=
     inject_Z mma_budget / unit_scale)%Q).
  { rewrite <- Halign.
    assert (Hsub :
      (inject_Z hw_z / unit_scale - inject_Z (mma_sum products) / unit_scale ==
       inject_Z (hw_z - mma_sum products) * / unit_scale)%Q).
    { unfold Qdiv, Z.sub. rewrite inject_Z_plus, inject_Z_opp. ring. }
    rewrite Hsub, Qabs_Qmult, Qabs_inject_Z.
    assert (Hinv_pos : (0 < / unit_scale)%Q) by (apply Qinv_lt_0_compat; exact Hunit).
    rewrite (Qabs_pos (/ unit_scale)) by lra.
    unfold Qdiv.
    apply Qmult_le_compat_r; [|lra].
    rewrite <- Zle_Qle. exact Hmma_z. }
  pose proof (q_dot_perturbation_bound eps_rms u_bf16 eta_bf16 x_hw x_ref x_bf16 ws
                Heps Hu Hlh Hlb Hlw Hrms Hbf) as Hdot.
  lra.
Qed.

End FusedAddRmsNormMatmul.

(** ** 3. Fused [BatchMatmul + Online Softmax] Domain Discharge & Negative Controls *)

Section FusedBmmSoftmax.
Open Scope Z_scope.

Definition trn_row_max (x0 : Z) (xs : list Z) : Z :=
  fold_right Z.max x0 xs.

Local Lemma trn_row_max_ge_all : forall x0 xs,
  Forall (fun s => s <= trn_row_max x0 xs) (x0 :: xs).
Proof.
  intros x0 xs. unfold trn_row_max.
  induction xs as [|y ys IH]; cbn [fold_right].
  - constructor; [lia | constructor].
  - inversion IH as [|? ? Hx0 Hys]; subst.
    constructor; [pose proof (Z.le_max_r y (fold_right Z.max x0 ys)); lia|].
    constructor; [apply Z.le_max_l|].
    apply Forall_forall. intros s Hs.
    rewrite Forall_forall in Hys. specialize (Hys s Hs).
    pose proof (Z.le_max_r y (fold_right Z.max x0 ys)). lia.
Qed.

Local Lemma trn_row_max_attained : forall x0 xs,
  Exists (fun s => s = trn_row_max x0 xs) (x0 :: xs).
Proof.
  intros x0 xs. unfold trn_row_max.
  induction xs as [|y ys IH]; cbn [fold_right].
  - left. reflexivity.
  - destruct (Z.max_dec y (fold_right Z.max x0 ys)) as [Hmax | Hmax]; rewrite Hmax.
    + right. left. reflexivity.
    + inversion IH as [? ? Heq | ? ? Hex]; subst.
      * left. exact Heq.
      * right. right. exact Hex.
Qed.

(** Zero-premise VPU [reciprocal] domain discharge for fused [BatchMatmul -> Online Softmax]:
    for ANY non-empty attention/BMM score row [x0 :: xs] shifted by its row max [m],
    every shifted score satisfies [s_j - m <= 0] with at least one [0], so for any
    non-negative bounded exponential map [exp_scaled] with [exp_scaled 0 = scale],
    [sum_j exp_scaled(s_j - m) >= scale] (i.e. [>= 1.0]) lies strictly inside
    [trn_in_domain_q env]. *)
Theorem trn_bmm_softmax_sum_in_reciprocal_domain :
  forall env scale (exp_scaled : Z -> Z) x0 xs,
    0 < scale ->
    0 < tde_lo_den env ->
    0 < tde_hi_den env ->
    tde_lo_num env <= tde_lo_den env ->
    Z.of_nat (length (x0 :: xs)) * tde_hi_den env <= tde_hi_num env ->
    exp_scaled 0 = scale ->
    (forall d, d <= 0 -> 0 <= exp_scaled d <= scale) ->
    let m := trn_row_max x0 xs in
    let exp_terms := map (fun s => exp_scaled (s - m)) (x0 :: xs) in
    trn_in_domain_q env (fold_right Z.add 0 exp_terms) scale.
Proof.
  intros env scale exp_scaled x0 xs Hscale Hlo_den Hhi_den Hlo Hhi Hexp0 Hexp_bnd m exp_terms.
  apply trn_softmax_sum_in_reciprocal_domain; try assumption.
  - subst exp_terms. rewrite length_map. exact Hhi.
  - subst exp_terms m.
    apply Forall_map.
    eapply Forall_impl; [|apply trn_row_max_ge_all].
    intros s Hs. cbn beta in Hs. apply Hexp_bnd. lia.
  - subst exp_terms m.
    apply Exists_map.
    eapply Exists_impl; [|apply trn_row_max_attained].
    intros s Hs. cbn beta in Hs. rewrite Hs, Z.sub_diag. exact Hexp0.
Qed.

Theorem trn_bmm_softmax_sum_in_trn1_reciprocal_domain :
  forall scale (exp_scaled : Z -> Z) x0 xs,
    0 < scale ->
    Z.of_nat (length (x0 :: xs)) <= 1000000 ->
    exp_scaled 0 = scale ->
    (forall d, d <= 0 -> 0 <= exp_scaled d <= scale) ->
    let m := trn_row_max x0 xs in
    let exp_terms := map (fun s => exp_scaled (s - m)) (x0 :: xs) in
    trn_in_domain_q (trn1_lut_params TrnActRecipVector) (fold_right Z.add 0 exp_terms) scale.
Proof.
  intros scale exp_scaled x0 xs Hscale Hlen Hexp0 Hexp_bnd m exp_terms.
  apply trn_bmm_softmax_sum_in_reciprocal_domain; try assumption;
    cbn [trn1_lut_params tde_lo_num tde_lo_den tde_hi_num tde_hi_den]; lia.
Qed.

(** Negative control: [0] is strictly outside both [trn1] [reciprocal] and
    [rsqrt] VPU domains. *)
Theorem trn_bmm_softmax_negative_control_zero_rejected :
  ~ trn_in_domain_q (trn1_lut_params TrnActRecipVector) 0 1 /\
  ~ trn_in_domain_q (trn1_lut_params TrnActRsqrt) 0 1.
Proof.
  split; apply neg_zero_outside_reciprocal_domain; cbn; lia.
Qed.

End FusedBmmSoftmax.
