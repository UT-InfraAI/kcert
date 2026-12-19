(** * Parameter-Polymorphic Origin-Matched Refinements for Trainium (trn1@v0 & trn2@v0) NKI Kernels.

    Proves strictly closed ([Closed under the global context]) end-to-end
    soundness theorems conditioned on [print_trn_nki_kernel target cfg = Some code]:
    - [trn_nki_emit_rejects_cuda]: CUDA targets ([a100@v0] / [h100@v0]) are
      unconditionally rejected.
    - [trn2_only_kinds_rejected_on_trn1]: [trn2@v0]-only kernels
      ([TrnKindLnc2Bf16Gemm], [TrnKindFp8DoubleRowGemm]) are unconditionally
      rejected on [trn1@v0] ([nc_v2]).
    - [trn_nki_emit_lifecycle_sound]: every emitted kernel satisfies
      [trn_lifecycle_inv] (2D SBUF disjointness + bounds) and drains all 8 PSUM
      banks back to [PsumEmpty] via architecture-legal ports.
    - [trn_bf16_gemm_emit_refined_at] / [trn1_bf16_gemm_emit_refined] /
      [trn2_bf16_gemm_emit_refined]: stationary-LHS transpose equivalence,
      peeled tile completeness/disjointness, lifecycle soundness, and
      [MmaEnvelope] chained BF16->FP32 accumulation bound.
    - [trn_rmsnorm_emit_refined_at] / [trn1_rmsnorm_emit_refined]:
      peeled tile completeness/disjointness, lifecycle soundness, and [rsqrt]
      LUT domain discharge + relative error bound.
    - [trn_online_softmax_emit_refined_at] / [trn1_online_softmax_emit_refined]:
      peeled tile completeness/disjointness, lifecycle soundness, and zero-premise
      [reciprocal] LUT domain discharge + relative error bound.
    - [trn_fused_online_sdpa_emit_refined_at] / [trn1_fused_online_sdpa_emit_refined]:
      peeled tile completeness/disjointness, lifecycle soundness, [QK^T] & [PV]
      stationary-transpose + [MmaEnvelope] soundness, and zero-premise online
      softmax [reciprocal] LUT domain discharge + relative error bound.
    - [trn2_lnc2_bf16_gemm_emit_refined_at] / [trn2_lnc2_bf16_gemm_emit_refined]:
      [nc_v3] isolation, [LNC=2] disjoint & complete outer-[M] partitioning,
      [core_barrier] validity, stationary transpose, lifecycle soundness, and
      chained BF16->FP32 accumulation bound.
    - [trn2_fp8_double_row_gemm_emit_refined_at] / [trn2_fp8_double_row_gemm_emit_refined]:
      [nc_v3] isolation, [K_p <= 256] [double_row] systolic half-split exactness,
      lifecycle soundness, and chained OCP [float8_e4m3fn] error bound over
      [Kcert.Spec.target.MmaFp8Numerics]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith QArith.QArith QArith.Qabs Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Baseline MmaEnvelope MmaBFloatNumerics MmaFp8Numerics
  TrnScratchpad TrnTileLifecycle TrnTensorEngine TrnVectorActivation Trn2Extensions.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits Baseline.
From Kcert.Analyses.trainium Require Import TrnLifecycleTheory TrnLayoutAndPaddingTheory
  TrnDomainDischargeTheory Trn2ExtensionsTheory TrnPerfLifecycleTheory TrnFusedNumericsTheory.
From Kcert.Emit Require Import TrainiumNkiPrinter.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Target Isolation: CUDA & Cross-Generation Targets Unconditionally Rejected *)

Theorem trn_nki_emit_rejects_non_trn : forall target cfg,
  selection_architecture (selected_identity target) <> "nc_v2"%string ->
  selection_architecture (selected_identity target) <> "nc_v3"%string ->
  print_trn_nki_kernel target cfg = None.
Proof.
  intros target cfg Hn2 Hn3.
  unfold print_trn_nki_kernel, trn_kernel_config_validb, trn_target_gen.
  destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v2"%string) eqn:E2.
  - apply String.eqb_eq in E2. contradiction.
  - destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v3"%string) eqn:E3.
    + apply String.eqb_eq in E3. contradiction.
    + reflexivity.
Qed.

Theorem trn_nki_emit_rejects_cuda : forall device cfg,
  print_trn_nki_kernel (a100_default_target device) cfg = None /\
  print_trn_nki_kernel (a100_floating_default_target device) cfg = None /\
  print_trn_nki_kernel (h100_default_target device) cfg = None /\
  print_trn_nki_kernel (h100_floating_default_target device) cfg = None.
Proof.
  intros device cfg.
  repeat split; apply trn_nki_emit_rejects_non_trn; cbn; discriminate.
Qed.

Theorem trn2_only_kinds_rejected_on_trn1 : forall device cfg,
  (tkc_kind cfg = TrnKindLnc2Bf16Gemm \/ tkc_kind cfg = TrnKindFp8DoubleRowGemm) ->
  print_trn_nki_kernel (trn1_default_target device) cfg = None /\
  print_trn_nki_kernel (trn1_floating_default_target device) cfg = None.
Proof.
  intros device cfg [Hk | Hk];
    unfold print_trn_nki_kernel, trn_kernel_config_validb, trn_target_gen;
    rewrite Hk;
    split;
    cbn [trn1_default_target trn1_floating_default_target selected_identity
         trn1_selection trn1_floating_selection selection_architecture
         String.eqb Ascii.eqb Bool.eqb trn_kind_supported_on_genb andb];
    reflexivity.
Qed.

(** ** 2. Universal Lifecycle Soundness for Any Emitted NKI Kernel *)

Theorem trn_nki_emit_lifecycle_sound : forall target cfg code,
  print_trn_nki_kernel target cfg = Some code ->
  exists gen,
    trn_target_gen target = Some gen /\
    trn_kind_supported_on_genb gen (tkc_kind cfg) = true /\
    exists st',
      trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
        (trn_kernel_lifecycle_ops cfg) = Some st' /\
      trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
      (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty).
Proof.
  intros target cfg code Hemit.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [gen [Hgen [Hsup [_ [_ Hlife]]]]].
  exists gen. split; [exact Hgen | split; [exact Hsup|]].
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

(** ** 5. BF16 GEMM Origin-Matched Refinement (trn1@v0 and trn2@v0) *)

Theorem trn_bf16_gemm_emit_refined_at :
  forall (params : mma_envelope_parameters)
         (native_overwrite : list Z -> list Z -> Z -> Prop)
         (native_accum : mma_dot -> Z -> Prop)
         target cfg code,
    tkc_kind cfg = TrnKindBf16Gemm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_kernel_lifecycle_ops cfg) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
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
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[Hm Hn] Hk].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  split; [exists gen; split; assumption|].
  split; [repeat split; assumption|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [intros kp A B m n; apply trn_stationary_transpose_dot_eq|].
  intros steps final products Hch Hprod.
  eapply trn_nc_matmul_chain_error_at; eassumption.
Qed.

Theorem trn1_bf16_gemm_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindBf16Gemm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_kernel_lifecycle_ops cfg) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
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

Theorem trn2_bf16_gemm_emit_refined :
  forall native_overwrite native_accum target cfg code,
    selection_architecture (selected_identity target) = "nc_v3"%string ->
    tkc_kind cfg = TrnKindBf16Gemm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn2_bf16_matmul_params native_overwrite native_accum ->
    (exists st',
       trn_lifecycle_run TrnNCv3 trn2_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn2_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (forall steps final products,
       trn_nc_matmul_chain trn2_bf16_matmul_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances trn2_bf16_matmul_params)
             (mma_denominator trn2_bf16_matmul_params) (mma_flush_noise trn2_bf16_matmul_params)
             (mma_abs_sum products)).
Proof.
  intros native_overwrite native_accum target cfg code Harch Hkind Hemit Hconf.
  pose proof (trn_bf16_gemm_emit_refined_at trn2_bf16_matmul_params
                native_overwrite native_accum target cfg code Hkind Hemit Hconf)
    as [[gen [Hgen Hlife]] [Hdims [Hpm [Hpn [Hpk [Hdot Hmma]]]]]].
  assert (Hgen3 : gen = TrnNCv3).
  { unfold trn_target_gen in Hgen. rewrite Harch in Hgen. cbn in Hgen. congruence. }
  subst gen. cbn [trn_target_sbuf_bytes] in Hlife.
  split; [exact Hlife|].
  split; [exact Hdims|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  split; [exact Hpk|].
  split; [exact Hdot|].
  exact Hmma.
Qed.

(** ** 6. RMSNorm Origin-Matched Refinement (with [rsqrt] LUT Domain Discharge) *)

Theorem trn_rmsnorm_emit_refined_at :
  forall (lut_params : trn_lut_profile_params) target cfg code,
    tkc_kind cfg = TrnKindRmsnorm ->
    print_trn_nki_kernel target cfg = Some code ->
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_kernel_lifecycle_ops cfg) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat /\
    0 < tkc_eps_num cfg /\ 0 < tkc_eps_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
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
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[Hm Hn] Hen] Hed].
  apply Nat.ltb_lt in Hm, Hn.
  apply Z.ltb_lt in Hen, Hed.
  split; [exists gen; split; assumption|].
  split; [split; assumption|].
  split; [exact Hen|].
  split; [exact Hed|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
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
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_kernel_lifecycle_ops cfg) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat /\
    0 < tkc_eps_num cfg /\ 0 < tkc_eps_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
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
    as [Hlife [[Hm Hn] [Hen [Hed [Hpm [Hpn Hrsqrt]]]]]].
  split; [exact Hlife|].
  split; [split; assumption|].
  split; [exact Hen|].
  split; [exact Hed|].
  split; [exact Hpm|].
  split; [exact Hpn|].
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
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_kernel_lifecycle_ops cfg) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 128%nat /\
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
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  rewrite Bool.andb_true_iff in Hdims. destruct Hdims as [Hm Hn].
  apply Nat.ltb_lt in Hm, Hn.
  split; [exists gen; split; assumption|].
  split; [split; assumption|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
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
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_kernel_lifecycle_ops cfg) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 128%nat /\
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
    as [Hlife [[Hm Hn] [Hpm [Hpn Hrec]]]].
  split; [exact Hlife|].
  split; [split; assumption|].
  split; [exact Hpm|].
  split; [exact Hpn|].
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
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_kernel_lifecycle_ops cfg) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg /\ tkc_k cfg <= 128)%nat /\
    0 < tkc_scale_num cfg /\ 0 < tkc_scale_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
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
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[[[Hm Hn] Hk] Hk_le] Hsn] Hsd].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  apply Nat.leb_le in Hk_le.
  apply Z.ltb_lt in Hsn, Hsd.
  split; [exists gen; split; assumption|].
  split; [repeat split; assumption|].
  split; [exact Hsn|].
  split; [exact Hsd|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [intros kp A B m n; apply trn_stationary_transpose_dot_eq|].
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
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_kernel_lifecycle_ops cfg) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg /\ tkc_k cfg <= 128)%nat /\
    0 < tkc_scale_num cfg /\ 0 < tkc_scale_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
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
    as [Hlife [[Hm [Hn [Hk Hkle]]] [Hsn [Hsd [Hpm [Hpn [Hdot [Hmma Hrec]]]]]]]].
  split; [exact Hlife|].
  split; [repeat split; assumption|].
  split; [exact Hsn|].
  split; [exact Hsd|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  split; [exact Hdot|].
  split; [exact Hmma|].
  intros scale terms ideal hw Hsc Hlen Hall Hex Hact row_sum.
  destruct (Hrec scale terms ideal hw Hsc ltac:(cbn; lia) ltac:(cbn; lia)
              ltac:(cbn; lia) ltac:(cbn; lia) Hall Hex Hact) as [Hdom [_ Herr]].
  split; [exact Hdom | exact Herr].
Qed.

(** ** 9. trn2@v0 LNC=2 Dual-Core BF16 GEMM Origin-Matched Refinement *)

Theorem trn2_lnc2_bf16_gemm_emit_refined_at :
  forall (params : mma_envelope_parameters)
         (native_overwrite : list Z -> list Z -> Z -> Prop)
         (native_accum : mma_dot -> Z -> Prop)
         target cfg code,
    tkc_kind cfg = TrnKindLnc2Bf16Gemm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    selection_architecture (selected_identity target) = "nc_v3"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    (let m := Z.of_nat (tkc_m cfg) in
     let s0 := trn2_lnc_slice_start trn2_lnc2_core0 m in
     let l0 := trn2_lnc_slice_len trn2_lnc2_core0 m in
     let s1 := trn2_lnc_slice_start trn2_lnc2_core1 m in
     let l1 := trn2_lnc_slice_len trn2_lnc2_core1 m in
     (forall i, ~ (s0 <= i < s0 + l0 /\ s1 <= i < s1 + l1)) /\
     (forall i, 0 <= i < m -> (s0 <= i < s0 + l0) \/ (s1 <= i < s1 + l1))) /\
    trn2_core_barrier_validb {| tcb_lnc_cores := 2; tcb_core_mask := [0; 1] |} = true /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (exists st',
       trn_lifecycle_run TrnNCv3 trn2_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn2_sbuf_partition_bytes st' /\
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
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [Hsup Hlife]]].
  rewrite Hkind in Hsup.
  destruct gen; [cbn in Hsup; discriminate|].
  pose proof (trn_target_gen_arch target TrnNCv3 Hgen) as Harch.
  cbn [trn_target_sbuf_bytes] in Hlife.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[Hm Hn] Hk].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  pose proof (trn2_lnc2_partition_complete_and_disjoint (Z.of_nat (tkc_m cfg)) ltac:(lia))
    as [_ [_ [_ [_ [_ [_ [_ [Hdisj Hcomp]]]]]]]].
  split; [exact Harch|].
  split; [repeat split; assumption|].
  split; [split; [exact Hdisj | exact Hcomp]|].
  split; [exact trn2_core_barrier_lnc2_valid|].
  split; [intros kp A B m n; apply trn_stationary_transpose_dot_eq|].
  split; [exact Hlife|].
  intros steps final products Hch Hprod.
  eapply trn_nc_matmul_chain_error_at; eassumption.
Qed.

Theorem trn2_lnc2_bf16_gemm_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindLnc2Bf16Gemm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn2_bf16_matmul_params native_overwrite native_accum ->
    selection_architecture (selected_identity target) = "nc_v3"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    (let m := Z.of_nat (tkc_m cfg) in
     let s0 := trn2_lnc_slice_start trn2_lnc2_core0 m in
     let l0 := trn2_lnc_slice_len trn2_lnc2_core0 m in
     let s1 := trn2_lnc_slice_start trn2_lnc2_core1 m in
     let l1 := trn2_lnc_slice_len trn2_lnc2_core1 m in
     (forall i, ~ (s0 <= i < s0 + l0 /\ s1 <= i < s1 + l1)) /\
     (forall i, 0 <= i < m -> (s0 <= i < s0 + l0) \/ (s1 <= i < s1 + l1))) /\
    trn2_core_barrier_validb {| tcb_lnc_cores := 2; tcb_core_mask := [0; 1] |} = true /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (exists st',
       trn_lifecycle_run TrnNCv3 trn2_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn2_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall steps final products,
       trn_nc_matmul_chain trn2_bf16_matmul_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances trn2_bf16_matmul_params)
             (mma_denominator trn2_bf16_matmul_params) (mma_flush_noise trn2_bf16_matmul_params)
             (mma_abs_sum products)).
Proof.
  intros. eapply trn2_lnc2_bf16_gemm_emit_refined_at; eassumption.
Qed.

(** ** 10. trn2@v0 OCP float8_e4m3fn double_row GEMM Origin-Matched Refinement *)

Theorem trn2_fp8_double_row_gemm_emit_refined_at :
  forall (params cap : mma_envelope_parameters)
         (native_overwrite : list Z -> list Z -> Z -> Prop)
         (native_accum : mma_dot -> Z -> Prop)
         target cfg code,
    mma_inner_dimension params = mma_inner_dimension cap ->
    tkc_kind cfg = TrnKindFp8DoubleRowGemm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn2_nc_matmul_fp8_conformance params cap native_overwrite native_accum ->
    selection_architecture (selected_identity target) = "nc_v3"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg /\ tkc_k cfg <= 256)%nat /\
    (trn2_double_row_lo_kp (tkc_k cfg) <= 128 /\
     trn2_double_row_hi_kp (tkc_k cfg) <= 128 /\
     trn2_double_row_lo_kp (tkc_k cfg) + trn2_double_row_hi_kp (tkc_k cfg) = tkc_k cfg)%nat /\
    (forall A B m n,
       trn2_double_row_split_dot (tkc_k cfg) (trn_stationary_transpose A) B m n =
       trn_logical_dot (tkc_k cfg) A B m n) /\
    (exists st',
       trn_lifecycle_run TrnNCv3 trn2_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn2_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall steps final products,
       trn2_fp8_matmul_chain params native_overwrite native_accum steps final ->
       mma_chain_products e4m3_mma_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format e4m3_mma_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale e4m3_mma_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances cap)
             (mma_denominator cap) (mma_flush_noise cap) (mma_abs_sum products)).
Proof.
  intros params cap native_overwrite native_accum target cfg code Hdim Hkind Hemit Hconf.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [Hsup Hlife]]].
  rewrite Hkind in Hsup.
  destruct gen; [cbn in Hsup; discriminate|].
  pose proof (trn_target_gen_arch target TrnNCv3 Hgen) as Harch.
  cbn [trn_target_sbuf_bytes] in Hlife.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[Hm Hn] Hk] Hkle].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  apply Nat.leb_le in Hkle.
  split; [exact Harch|].
  split; [repeat split; assumption|].
  split; [apply trn2_fp8_double_row_split_bounds; exact Hkle|].
  split; [intros A B m n; rewrite trn2_fp8_double_row_split_dot_eq; apply trn_stationary_transpose_dot_eq|].
  split; [exact Hlife|].
  intros steps final products Hch Hprod.
  eapply trn2_fp8_mma_chain_error; eassumption.
Qed.

Theorem trn2_fp8_double_row_gemm_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindFp8DoubleRowGemm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn2_nc_matmul_fp8_conformance trn2_fp8_double_row_params trn2_fp8_double_row_cap_params
      native_overwrite native_accum ->
    selection_architecture (selected_identity target) = "nc_v3"%string /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg /\ tkc_k cfg <= 256)%nat /\
    (trn2_double_row_lo_kp (tkc_k cfg) <= 128 /\
     trn2_double_row_hi_kp (tkc_k cfg) <= 128 /\
     trn2_double_row_lo_kp (tkc_k cfg) + trn2_double_row_hi_kp (tkc_k cfg) = tkc_k cfg)%nat /\
    (forall A B m n,
       trn2_double_row_split_dot (tkc_k cfg) (trn_stationary_transpose A) B m n =
       trn_logical_dot (tkc_k cfg) A B m n) /\
    (exists st',
       trn_lifecycle_run TrnNCv3 trn2_sbuf_partition_bytes trn_lifecycle_init
         (trn_kernel_lifecycle_ops cfg) = Some st' /\
       trn_lifecycle_inv trn2_sbuf_partition_bytes st' /\
       (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall steps final products,
       trn2_fp8_matmul_chain trn2_fp8_double_row_params native_overwrite native_accum steps final ->
       mma_chain_products e4m3_mma_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format e4m3_mma_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale e4m3_mma_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances trn2_fp8_double_row_cap_params)
             (mma_denominator trn2_fp8_double_row_cap_params) (mma_flush_noise trn2_fp8_double_row_cap_params)
             (mma_abs_sum products)).
Proof.
  intros. eapply trn2_fp8_double_row_gemm_emit_refined_at; [reflexivity | eassumption..].
Qed.

(** ** 11. 512-Wide K/V Tile Online SDPA Origin-Matched Refinement *)

Theorem trn1_sdpa_512_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindFusedOnlineSdpa ->
    trn_sdpa_512_fast_pathb cfg = true ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    trn_kernel_lifecycle_ops cfg = trn_sdpa_512_tile_ops /\
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_sdpa_512_tile_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 512 <= tkc_n cfg /\ tkc_n cfg mod 512 = 0 /\
     0 < tkc_k cfg /\ tkc_k cfg <= 128)%nat /\
    0 < tkc_scale_num cfg /\ 0 < tkc_scale_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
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
  intros native_overwrite native_accum target cfg code Hkind Hfast Hemit Hconf.
  pose proof (trn1_fused_online_sdpa_emit_refined native_overwrite native_accum target cfg code
                Hkind Hemit Hconf)
    as [Hlife [[Hm [Hn [Hk Hkle]]] [Hsn [Hsd [Hpm [_ [Hdot [Hmma Hrec]]]]]]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_sdpa_512_tile_ops).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind, Hfast. reflexivity. }
  rewrite Hops in Hlife.
  unfold trn_sdpa_512_fast_pathb in Hfast.
  repeat rewrite Bool.andb_true_iff in Hfast.
  destruct Hfast as [[Hn512 Hnmod] _].
  apply Nat.leb_le in Hn512.
  apply Nat.eqb_eq in Hnmod.
  split; [exact Hops|].
  split; [exact Hlife|].
  split; [repeat split; assumption|].
  split; [exact Hsn|].
  split; [exact Hsd|].
  split; [exact Hpm|].
  split; [apply trn_peel_512_tiles_complete_and_disjoint|].
  split; [exact Hdot|].
  split; [exact Hmma|].
  exact Hrec.
Qed.

(** ** 12. Fused [Add + RMSNorm + BF16 Matmul] Origin-Matched Refinement *)

Theorem trn1_add_rmsnorm_gemm_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindAddRmsnormGemm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    trn_kernel_lifecycle_ops cfg = trn_add_rmsnorm_gemm_lifecycle_ops /\
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_add_rmsnorm_gemm_lifecycle_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    0 < tkc_eps_num cfg /\ 0 < tkc_eps_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (forall scale Ba Bb eps_scaled a b ideal hw,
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
       trn_activation_conformance trn1_lut_params TrnActRsqrt (n * (scale * scale)) ideal hw ->
       let denom_num := trn_sum_squares (trn_vec_add a b) + n * eps_scaled in
       trn_in_domain_q (trn1_lut_params TrnActRsqrt) denom_num (n * (scale * scale)) /\
       Z.abs (hw denom_num - ideal denom_num) * 1024 <= 1 * Z.abs (ideal denom_num)) /\
    (forall steps final products (unit_scale eps_rms u_bf16 eta_bf16 : Q)
            (x_hw x_ref x_bf16 ws : list Q),
       trn_bf16_matmul_chain trn1_bf16_matmul_params native_overwrite native_accum steps final ->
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
           accumulation_error_budget (length steps * mma_rounding_allowances trn1_bf16_matmul_params)
             (mma_denominator trn1_bf16_matmul_params) (mma_flush_noise trn1_bf16_matmul_params)
             (mma_abs_sum products) in
         (Qabs (y_hw - y_ref) <=
           inject_Z mma_budget / unit_scale +
           q_abs_weighted_sum ws (q_fused_input_err_terms eps_rms u_bf16 eta_bf16 x_ref))%Q).
Proof.
  intros native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_add_rmsnorm_gemm_lifecycle_ops).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind. reflexivity. }
  rewrite Hops in Hlife.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[[Hm Hn] Hk] Hen] Hed].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  apply Z.ltb_lt in Hen, Hed.
  split; [exact Hops|].
  split; [exists gen; split; assumption|].
  split; [repeat split; assumption|].
  split; [exact Hen|].
  split; [exact Hed|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [intros kp A B m n; apply trn_stationary_transpose_dot_eq|].
  split.
  - intros scale Ba Bb eps_scaled a b ideal hw Hsc HBa HBb Heps Hlen Hne Hlo Hhi Ha Hb n Hact denom_num.
    assert (Hdom : trn_in_domain_q (trn1_lut_params TrnActRsqrt) denom_num (n * (scale * scale))).
    { subst n denom_num.
      apply (trn_add_rmsnorm_denom_in_trn1_rsqrt_domain scale Ba Bb eps_scaled a b); assumption. }
    destruct (Hact denom_num Hdom) as [_ Herr].
    split; [exact Hdom | exact Herr].
  - intros steps final products unit_scale eps_rms u_bf16 eta_bf16 x_hw x_ref x_bf16 ws
           Hchain Hprod Hunit Heps Hu Hlh Hlb Hlw Hrms Hbf Halign.
    apply (trn_add_rmsnorm_gemm_error_envelope trn1_bf16_matmul_params native_overwrite native_accum
             steps final products unit_scale eps_rms u_bf16 eta_bf16 x_hw x_ref x_bf16 ws); assumption.
Qed.

(** ** 13. Fused [BatchMatmul + Online Softmax] Origin-Matched Refinement *)

Theorem trn1_bmm_softmax_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindBmmSoftmax ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    trn_kernel_lifecycle_ops cfg = trn_bmm_softmax_lifecycle_ops /\
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_bmm_softmax_lifecycle_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_batch cfg /\ 0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    0 < tkc_scale_num cfg /\ 0 < tkc_scale_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (forall steps final products,
       trn_nc_matmul_chain trn1_bf16_matmul_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances trn1_bf16_matmul_params)
             (mma_denominator trn1_bf16_matmul_params) (mma_flush_noise trn1_bf16_matmul_params)
             (mma_abs_sum products)) /\
    (forall scale (exp_scaled : Z -> Z) x0 xs ideal hw,
       0 < scale ->
       Z.of_nat (length (x0 :: xs)) <= 1000000 ->
       exp_scaled 0 = scale ->
       (forall d, d <= 0 -> 0 <= exp_scaled d <= scale) ->
       trn_activation_conformance trn1_lut_params TrnActRecipVector scale ideal hw ->
       let m := trn_row_max x0 xs in
       let exp_terms := map (fun s => exp_scaled (s - m)) (x0 :: xs) in
       let row_sum := fold_right Z.add 0 exp_terms in
       trn_in_domain_q (trn1_lut_params TrnActRecipVector) row_sum scale /\
       Z.abs (hw row_sum - ideal row_sum) * 1024 <= 1 * Z.abs (ideal row_sum)).
Proof.
  intros native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_bmm_softmax_lifecycle_ops).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind. reflexivity. }
  rewrite Hops in Hlife.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[[[Hb Hm] Hn] Hk] Hsn] Hsd].
  apply Nat.ltb_lt in Hb, Hm, Hn, Hk.
  apply Z.ltb_lt in Hsn, Hsd.
  split; [exact Hops|].
  split; [exists gen; split; assumption|].
  split; [repeat split; assumption|].
  split; [exact Hsn|].
  split; [exact Hsd|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_512_tiles_complete_and_disjoint|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [intros kp A B m n; apply trn_stationary_transpose_dot_eq|].
  split; [intros steps final products Hch Hprod; eapply trn_nc_matmul_chain_error_at; eassumption|].
  intros scale exp_scaled x0 xs ideal hw Hsc Hlen Hexp0 Hexp_bnd Hact m exp_terms row_sum.
  assert (Hdom : trn_in_domain_q (trn1_lut_params TrnActRecipVector) row_sum scale).
  { subst m exp_terms row_sum.
    apply trn_bmm_softmax_sum_in_trn1_reciprocal_domain; assumption. }
  destruct (Hact row_sum Hdom) as [_ Herr].
  split; [exact Hdom | exact Herr].
Qed.

(** ** 14. BF16 I/O Output Rounding Composition Refinement *)

Theorem trn1_bf16_io_output_refined :
  forall target cfg code,
    tkc_bf16_out cfg = true ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_out_dtype_str cfg = "nl.bfloat16"%string /\
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_kernel_lifecycle_ops cfg) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall y y_ref y_bf16 eps eta_bf16 : Q,
       (0 <= eps)%Q ->
       (Qabs (y - y_ref) <= eps)%Q ->
       (Qabs (y_bf16 - y) <= trn_u_bf16 * Qabs y + eta_bf16)%Q ->
       (Qabs (y_bf16 - y_ref) <= (257 # 256) * eps + trn_u_bf16 * Qabs y_ref + eta_bf16)%Q).
Proof.
  intros target cfg code Hbf16 Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  split; [unfold trn_out_dtype_str; rewrite Hbf16; reflexivity|].
  split; [exists gen; split; assumption|].
  intros y y_ref y_bf16 eps eta_bf16 Heps Happrox Hround.
  apply (trn_bf16_output_round_error_concrete y y_ref y_bf16 eps eta_bf16 Heps Happrox Hround).
Qed.
