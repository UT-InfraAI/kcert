(** * Parameter-Polymorphic Origin-Matched Refinements for Trainium (trn1@v0) NKI Kernels.

    Proves strictly closed ([Closed under the global context]) end-to-end
    soundness theorems conditioned on [print_trn_nki_kernel target cfg = Some code]:
    - [trn_nki_emit_rejects_cuda]: CUDA targets ([a100@v0] / [h100@v0]) are
      unconditionally rejected.
    - [trn_nki_emit_lifecycle_sound]: every emitted kernel satisfies
      [trn_lifecycle_inv] (2D SBUF disjointness + bounds) and drains all 8 PSUM
      banks back to [PsumEmpty] via NCv2-legal ports.
    - [trn_bf16_gemm_emit_refined_at] / [trn1_bf16_gemm_emit_refined]:
      stationary-LHS transpose equivalence, peeled tile completeness/disjointness,
      lifecycle soundness, and [MmaEnvelope] chained BF16->FP32 accumulation bound.
    - [trn_rmsnorm_emit_refined_at] / [trn1_rmsnorm_emit_refined]:
      peeled tile completeness/disjointness, lifecycle soundness, and [rsqrt]
      LUT domain discharge + relative error bound.
    - [trn_online_softmax_emit_refined_at] / [trn1_online_softmax_emit_refined]:
      peeled tile completeness/disjointness, lifecycle soundness, and zero-premise
      [reciprocal] LUT domain discharge + relative error bound.
    - [trn_fused_online_sdpa_emit_refined_at] / [trn1_fused_online_sdpa_emit_refined]:
      peeled tile completeness/disjointness, lifecycle soundness, [QK^T] & [PV]
      stationary-transpose + [MmaEnvelope] soundness, and zero-premise online
      softmax [reciprocal] LUT domain discharge + relative error bound. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Baseline MmaEnvelope MmaBFloatNumerics
  TrnScratchpad TrnTileLifecycle TrnTensorEngine TrnVectorActivation.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits Baseline.
From Kcert.Analyses.trainium Require Import TrnLifecycleTheory TrnLayoutAndPaddingTheory TrnDomainDischargeTheory.
From Kcert.Emit Require Import TrainiumNkiPrinter.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Target Isolation: CUDA Targets Unconditionally Rejected *)

Theorem trn_nki_emit_rejects_non_ncv2 : forall target cfg,
  selection_architecture (selected_identity target) <> "nc_v2"%string ->
  print_trn_nki_kernel target cfg = None.
Proof.
  intros target cfg Hneq.
  unfold print_trn_nki_kernel, trn_kernel_config_validb, trn_target_is_ncv2b.
  destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v2"%string) eqn:E.
  - apply String.eqb_eq in E. contradiction.
  - reflexivity.
Qed.

Theorem trn_nki_emit_rejects_cuda : forall device cfg,
  print_trn_nki_kernel (a100_default_target device) cfg = None /\
  print_trn_nki_kernel (a100_floating_default_target device) cfg = None /\
  print_trn_nki_kernel (h100_default_target device) cfg = None /\
  print_trn_nki_kernel (h100_floating_default_target device) cfg = None.
Proof.
  intros device cfg.
  repeat split; apply trn_nki_emit_rejects_non_ncv2; cbn; discriminate.
Qed.

(** ** 2. Universal Lifecycle Soundness for Any Emitted NKI Kernel *)

Theorem trn_nki_emit_lifecycle_sound : forall target cfg code,
  print_trn_nki_kernel target cfg = Some code ->
  selection_architecture (selected_identity target) = "nc_v2"%string /\
  exists st',
    trn_lifecycle_run TrnNCv2 trn1_sbuf_partition_bytes trn_lifecycle_init
      (trn_kernel_lifecycle_ops cfg) = Some st' /\
    trn_lifecycle_inv trn1_sbuf_partition_bytes st' /\
    (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty).
Proof.
  intros target cfg code Hemit.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [Harch [_ [_ Hlife]]].
  split; [exact Harch|].
  apply trn_lifecycle_checkb_sound. exact Hlife.
Qed.

(** ** 3. Chained [nc_matmul] Accumulation Soundness (Overwrite + Accumulate) *)

Inductive trn_nc_matmul_accum_chain
    (params : mma_envelope_parameters)
    (native_accum : mma_dot -> Z -> Prop)
    : Z -> list (list Z * list Z) -> Z -> Prop :=
| TrnAccDone : forall acc,
    trn_nc_matmul_accum_chain params native_accum acc [] acc
| TrnAccStep : forall acc lhs rhs mid rest final,
    mma_guardb bf16_mma_normal_spec params
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := acc |} = true ->
    native_accum {| mma_left := lhs; mma_right := rhs; mma_accumulator := acc |} mid ->
    trn_nc_matmul_accum_chain params native_accum mid rest final ->
    trn_nc_matmul_accum_chain params native_accum acc ((lhs, rhs) :: rest) final.

Inductive trn_nc_matmul_chain
    (params : mma_envelope_parameters)
    (native_overwrite : list Z -> list Z -> Z -> Prop)
    (native_accum : mma_dot -> Z -> Prop)
    : list (list Z * list Z) -> Z -> Prop :=
| TrnMatmulStart : forall lhs rhs first rest final,
    mma_guardb bf16_mma_normal_spec params
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := trn_fp32_pos_zero |} = true ->
    native_overwrite lhs rhs first ->
    trn_nc_matmul_accum_chain params native_accum first rest final ->
    trn_nc_matmul_chain params native_overwrite native_accum ((lhs, rhs) :: rest) final.

Local Lemma trn_fp32_pos_zero_units :
  floating_finite_units (mma_acc_format bf16_mma_normal_spec) trn_fp32_pos_zero = Some 0.
Proof.
  vm_compute. reflexivity.
Qed.

Local Lemma trn_accum_chain_to_mma_chain : forall params native_accum seed steps final,
  mma_numerical_conformance bf16_mma_normal_spec params native_accum ->
  trn_nc_matmul_accum_chain params native_accum seed steps final ->
  mma_chain bf16_mma_normal_spec params seed steps final.
Proof.
  intros params native_accum seed steps final Hconf Hch.
  induction Hch as [acc | acc lhs rhs mid rest final Hguard Hstep Hrest IH].
  - constructor.
  - eapply conforming_mma_chain_step; eassumption.
Qed.

Theorem trn_nc_matmul_chain_error_at : forall params native_overwrite native_accum steps final products,
  trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
  trn_nc_matmul_chain params native_overwrite native_accum steps final ->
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
  { econstructor; [exact Henv | eapply trn_accum_chain_to_mma_chain; eassumption]. }
  pose proof (mma_chain_error bf16_mma_normal_spec params trn_fp32_pos_zero ((lhs, rhs) :: rest)
    final products 0 Hmchain Hprod trn_fp32_pos_zero_units) as [final_units [Hfin Hbound]].
  replace (mma_scale (mma_seed_scale bf16_mma_normal_spec) 0) with 0 in Hbound
    by (rewrite mma_scale_mul; ring).
  rewrite Z.abs_0, !Z.add_0_l in Hbound.
  exists final_units. split; [exact Hfin | exact Hbound].
Qed.

(** ** 4. Helper for Peeled Tile Completeness & Disjointness *)

Definition trn_peel_ok (dim step : nat) : Prop :=
  (forall s l, In (s, l) (trn_peel_tiles dim step) -> (1 <= l <= step /\ s + l <= dim)%nat) /\
  (forall x, (x < dim)%nat -> exists s l, In (s, l) (trn_peel_tiles dim step) /\ (s <= x < s + l)%nat) /\
  (forall i1 i2 x, i1 <> i2 ->
     (i1 < length (trn_peel_tiles dim step))%nat ->
     (i2 < length (trn_peel_tiles dim step))%nat ->
     let '(s1, l1) := nth i1 (trn_peel_tiles dim step) (0%nat, 0%nat) in
     let '(s2, l2) := nth i2 (trn_peel_tiles dim step) (0%nat, 0%nat) in
     ~ (s1 <= x < s1 + l1 /\ s2 <= x < s2 + l2)%nat).

Local Lemma trn_peel_ok_proven : forall dim step,
  (0 < step)%nat -> trn_peel_ok dim step.
Proof.
  intros dim step Hstep.
  split; [|split].
  - intros s0 l0 Hin. apply trn_peel_tiles_valid; assumption.
  - intros x Hx. apply trn_peel_tiles_complete; assumption.
  - intros i1 i2 x Hneq H1 H2. apply trn_peel_tiles_disjoint; assumption.
Qed.

(** ** 5. BF16 GEMM Origin-Matched Refinement *)

Theorem trn_bf16_gemm_emit_refined_at :
  forall (params : mma_envelope_parameters)
         (native_overwrite : list Z -> list Z -> Z -> Prop)
         (native_accum : mma_dot -> Z -> Prop)
         target cfg code,
    tkc_kind cfg = TrnKindBf16Gemm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    selection_architecture (selected_identity target) = "nc_v2"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (exists st',
       trn_lifecycle_run TrnNCv2 trn1_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn1_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall steps final products,
       trn_nc_matmul_chain params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances params)
             (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products)).
Proof.
  intros params native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [Harch Hlife].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [Hdims _]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[Hm Hn] Hk].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  split; [exact Harch|].
  split; [repeat split; assumption|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [intros kp A B m n; apply trn_stationary_transpose_dot_eq|].
  split; [exact Hlife|].
  intros steps final products Hch Hprod.
  eapply trn_nc_matmul_chain_error_at; eassumption.
Qed.

Theorem trn1_bf16_gemm_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindBf16Gemm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    selection_architecture (selected_identity target) = "nc_v2"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (exists st',
       trn_lifecycle_run TrnNCv2 trn1_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn1_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall steps final products,
       trn_nc_matmul_chain trn1_bf16_matmul_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances trn1_bf16_matmul_params)
             (mma_denominator trn1_bf16_matmul_params) (mma_flush_noise trn1_bf16_matmul_params)
             (mma_abs_sum products)).
Proof.
  intros. eapply trn_bf16_gemm_emit_refined_at; eassumption.
Qed.

(** ** 6. RMSNorm Origin-Matched Refinement (with [rsqrt] LUT Domain Discharge) *)

Theorem trn_rmsnorm_emit_refined_at :
  forall (lut_params : trn_lut_profile_params) target cfg code,
    tkc_kind cfg = TrnKindRmsnorm ->
    print_trn_nki_kernel target cfg = Some code ->
    selection_architecture (selected_identity target) = "nc_v2"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat /\
    0 < tkc_eps_num cfg /\ 0 < tkc_eps_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    (exists st',
       trn_lifecycle_run TrnNCv2 trn1_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn1_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall scale B eps_scaled xs ideal hw,
       0 < scale ->
       0 <= B ->
       0 < eps_scaled ->
       xs <> [] ->
       let env := lut_params TrnActRsqrt in
       0 < tde_lo_den env ->
       0 < tde_hi_den env ->
       tde_lo_num env * (scale * scale) <= eps_scaled * tde_lo_den env ->
       (B * B + eps_scaled) * tde_hi_den env <= tde_hi_num env * (scale * scale) ->
       Forall (fun x => Z.abs x <= B) xs ->
       let n := Z.of_nat (length xs) in
       trn_activation_conformance lut_params TrnActRsqrt (n * (scale * scale)) ideal hw ->
       let denom_num := trn_sum_squares xs + n * eps_scaled in
       trn_in_domain_q env denom_num (n * (scale * scale)) /\
       0 < tde_rel_err_den env /\
       Z.abs (hw denom_num - ideal denom_num) * tde_rel_err_den env <=
         tde_rel_err_num env * Z.abs (ideal denom_num)).
Proof.
  intros lut_params target cfg code Hkind Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [Harch Hlife].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [Hdims _]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[Hm Hn] Hen] Hed].
  apply Nat.ltb_lt in Hm, Hn.
  apply Z.ltb_lt in Hen, Hed.
  split; [exact Harch|].
  split; [split; assumption|].
  split; [exact Hen|].
  split; [exact Hed|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [exact Hlife|].
  intros scale B eps_scaled xs ideal hw Hsc HB Heps Hne env Hlo_d Hhi_d Hlo Hhi Hall n Hconf denom_num.
  assert (Hdom : trn_in_domain_q env denom_num (n * (scale * scale))).
  { subst env n denom_num. eapply trn_rmsnorm_denom_in_rsqrt_domain; eassumption. }
  destruct (Hconf denom_num Hdom) as [Hden Herr].
  split; [exact Hdom | split; [exact Hden | exact Herr]].
Qed.

Theorem trn1_rmsnorm_emit_refined :
  forall target cfg code,
    tkc_kind cfg = TrnKindRmsnorm ->
    print_trn_nki_kernel target cfg = Some code ->
    selection_architecture (selected_identity target) = "nc_v2"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat /\
    0 < tkc_eps_num cfg /\ 0 < tkc_eps_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    (exists st',
       trn_lifecycle_run TrnNCv2 trn1_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn1_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall scale B eps_scaled xs ideal hw,
       0 < scale ->
       0 <= B ->
       0 < eps_scaled ->
       xs <> [] ->
       scale * scale <= eps_scaled * 1000000 ->
       B * B + eps_scaled <= 1000000 * (scale * scale) ->
       Forall (fun x => Z.abs x <= B) xs ->
       let n := Z.of_nat (length xs) in
       trn_activation_conformance trn1_lut_params TrnActRsqrt (n * (scale * scale)) ideal hw ->
       let denom_num := trn_sum_squares xs + n * eps_scaled in
       trn_in_domain_q (trn1_lut_params TrnActRsqrt) denom_num (n * (scale * scale)) /\
       Z.abs (hw denom_num - ideal denom_num) * 1024 <= 1 * Z.abs (ideal denom_num)).
Proof.
  intros target cfg code Hkind Hemit.
  pose proof (trn_rmsnorm_emit_refined_at trn1_lut_params target cfg code Hkind Hemit)
    as [Harch [[Hm Hn] [Hen [Hed [Hpm [Hpn [Hlife Hrsqrt]]]]]]].
  split; [exact Harch|].
  split; [split; assumption|].
  split; [exact Hen|].
  split; [exact Hed|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  split; [exact Hlife|].
  intros scale B eps_scaled xs ideal hw Hsc HB Heps Hne Hlo Hhi Hall n Hconf denom_num.
  destruct (Hrsqrt scale B eps_scaled xs ideal hw Hsc HB Heps Hne
              ltac:(cbn [trn1_lut_params tde_lo_den]; lia)
              ltac:(cbn [trn1_lut_params tde_hi_den]; lia)
              ltac:(cbn [trn1_lut_params tde_lo_num tde_lo_den]; rewrite Z.mul_1_l; exact Hlo)
              ltac:(cbn [trn1_lut_params tde_hi_num tde_hi_den]; rewrite Z.mul_1_r; exact Hhi)
              Hall Hconf) as [Hdom [_ Herr]].
  split; [exact Hdom | exact Herr].
Qed.

(** ** 7. Online Softmax Origin-Matched Refinement (Zero-Premise [reciprocal] Discharge) *)

Theorem trn_online_softmax_emit_refined_at :
  forall (lut_params : trn_lut_profile_params) target cfg code,
    tkc_kind cfg = TrnKindOnlineSoftmax ->
    print_trn_nki_kernel target cfg = Some code ->
    selection_architecture (selected_identity target) = "nc_v2"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 128%nat /\
    (exists st',
       trn_lifecycle_run TrnNCv2 trn1_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn1_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall scale terms ideal hw,
       0 < scale ->
       let env := lut_params TrnActRecipVector in
       0 < tde_lo_den env ->
       0 < tde_hi_den env ->
       tde_lo_num env <= tde_lo_den env ->
       Z.of_nat (length terms) * tde_hi_den env <= tde_hi_num env ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       trn_activation_conformance lut_params TrnActRecipVector scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       trn_in_domain_q env row_sum scale /\
       0 < tde_rel_err_den env /\
       Z.abs (hw row_sum - ideal row_sum) * tde_rel_err_den env <=
         tde_rel_err_num env * Z.abs (ideal row_sum)).
Proof.
  intros lut_params target cfg code Hkind Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [Harch Hlife].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [Hdims _]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  rewrite Bool.andb_true_iff in Hdims. destruct Hdims as [Hm Hn].
  apply Nat.ltb_lt in Hm, Hn.
  split; [exact Harch|].
  split; [split; assumption|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [exact Hlife|].
  intros scale terms ideal hw Hsc env Hlo_d Hhi_d Hlo Hhi Hall Hex Hconf row_sum.
  assert (Hdom : trn_in_domain_q env row_sum scale).
  { subst env row_sum. apply trn_softmax_sum_in_reciprocal_domain; assumption. }
  destruct (Hconf row_sum Hdom) as [Hden Herr].
  split; [exact Hdom | split; [exact Hden | exact Herr]].
Qed.

Theorem trn1_online_softmax_emit_refined :
  forall target cfg code,
    tkc_kind cfg = TrnKindOnlineSoftmax ->
    print_trn_nki_kernel target cfg = Some code ->
    selection_architecture (selected_identity target) = "nc_v2"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 128%nat /\
    (exists st',
       trn_lifecycle_run TrnNCv2 trn1_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn1_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall scale terms ideal hw,
       0 < scale ->
       Z.of_nat (length terms) <= 1000000 ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       trn_activation_conformance trn1_lut_params TrnActRecipVector scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       trn_in_domain_q (trn1_lut_params TrnActRecipVector) row_sum scale /\
       Z.abs (hw row_sum - ideal row_sum) * 1024 <= 1 * Z.abs (ideal row_sum)).
Proof.
  intros target cfg code Hkind Hemit.
  pose proof (trn_online_softmax_emit_refined_at trn1_lut_params target cfg code Hkind Hemit)
    as [Harch [[Hm Hn] [Hpm [Hpn [Hlife Hrec]]]]].
  split; [exact Harch|].
  split; [split; assumption|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  split; [exact Hlife|].
  intros scale terms ideal hw Hsc Hlen Hall Hex Hconf row_sum.
  destruct (Hrec scale terms ideal hw Hsc ltac:(cbn; lia) ltac:(cbn; lia)
              ltac:(cbn; lia) ltac:(cbn; lia) Hall Hex Hconf) as [Hdom [_ Herr]].
  split; [exact Hdom | exact Herr].
Qed.

(** ** 8. Fused Online SDPA (FlashAttention) Origin-Matched Refinement *)

Theorem trn_fused_online_sdpa_emit_refined_at :
  forall (params : mma_envelope_parameters)
         (lut_params : trn_lut_profile_params)
         (native_overwrite : list Z -> list Z -> Z -> Prop)
         (native_accum : mma_dot -> Z -> Prop)
         target cfg code,
    tkc_kind cfg = TrnKindFusedOnlineSdpa ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    selection_architecture (selected_identity target) = "nc_v2"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg /\ tkc_k cfg <= 128)%nat /\
    0 < tkc_scale_num cfg /\ 0 < tkc_scale_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (exists st',
       trn_lifecycle_run TrnNCv2 trn1_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn1_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall steps final products,
       trn_nc_matmul_chain params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances params)
             (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products)) /\
    (forall scale terms ideal hw,
       0 < scale ->
       let env := lut_params TrnActRecipVector in
       0 < tde_lo_den env ->
       0 < tde_hi_den env ->
       tde_lo_num env <= tde_lo_den env ->
       Z.of_nat (length terms) * tde_hi_den env <= tde_hi_num env ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       trn_activation_conformance lut_params TrnActRecipVector scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       trn_in_domain_q env row_sum scale /\
       0 < tde_rel_err_den env /\
       Z.abs (hw row_sum - ideal row_sum) * tde_rel_err_den env <=
         tde_rel_err_num env * Z.abs (ideal row_sum)).
Proof.
  intros params lut_params native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [Harch Hlife].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [Hdims _]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[[[Hm Hn] Hk] Hk_le] Hsn] Hsd].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  apply Nat.leb_le in Hk_le.
  apply Z.ltb_lt in Hsn, Hsd.
  split; [exact Harch|].
  split; [repeat split; assumption|].
  split; [exact Hsn|].
  split; [exact Hsd|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [intros kp A B m n; apply trn_stationary_transpose_dot_eq|].
  split; [exact Hlife|].
  split; [intros steps final products Hch Hprod; eapply trn_nc_matmul_chain_error_at; eassumption|].
  intros scale terms ideal hw Hsc env Hlo_d Hhi_d Hlo Hhi Hall Hex Hact row_sum.
  assert (Hdom : trn_in_domain_q env row_sum scale).
  { subst env row_sum. apply trn_softmax_sum_in_reciprocal_domain; assumption. }
  destruct (Hact row_sum Hdom) as [Hden Herr].
  split; [exact Hdom | split; [exact Hden | exact Herr]].
Qed.

Theorem trn1_fused_online_sdpa_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindFusedOnlineSdpa ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    selection_architecture (selected_identity target) = "nc_v2"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg /\ tkc_k cfg <= 128)%nat /\
    0 < tkc_scale_num cfg /\ 0 < tkc_scale_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (exists st',
       trn_lifecycle_run TrnNCv2 trn1_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn1_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall steps final products,
       trn_nc_matmul_chain trn1_bf16_matmul_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances trn1_bf16_matmul_params)
             (mma_denominator trn1_bf16_matmul_params) (mma_flush_noise trn1_bf16_matmul_params)
             (mma_abs_sum products)) /\
    (forall scale terms ideal hw,
       0 < scale ->
       Z.of_nat (length terms) <= 1000000 ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       trn_activation_conformance trn1_lut_params TrnActRecipVector scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       trn_in_domain_q (trn1_lut_params TrnActRecipVector) row_sum scale /\
       Z.abs (hw row_sum - ideal row_sum) * 1024 <= 1 * Z.abs (ideal row_sum)).
Proof.
  intros native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (trn_fused_online_sdpa_emit_refined_at trn1_bf16_matmul_params trn1_lut_params
                native_overwrite native_accum target cfg code Hkind Hemit Hconf)
    as [Harch [[Hm [Hn [Hk Hkle]]] [Hsn [Hsd [Hpm [Hpn [Hdot [Hlife [Hmma Hrec]]]]]]]]].
  split; [exact Harch|].
  split; [repeat split; assumption|].
  split; [exact Hsn|].
  split; [exact Hsd|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  split; [exact Hdot|].
  split; [exact Hlife|].
  split; [exact Hmma|].
  intros scale terms ideal hw Hsc Hlen Hall Hex Hact row_sum.
  destruct (Hrec scale terms ideal hw Hsc ltac:(cbn; lia) ltac:(cbn; lia)
              ltac:(cbn; lia) ltac:(cbn; lia) Hall Hex Hact) as [Hdom [_ Herr]].
  split; [exact Hdom | exact Herr].
Qed.
