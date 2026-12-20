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
  TrnDomainDischargeTheory Trn2ExtensionsTheory TrnPerfLifecycleTheory TrnFusedNumericsTheory
  TrnNkibenchComputeTheory TrnNkibenchSeqTheory TrnRooflineV2Theory.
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

(** ** 15. Pass 1: 8-Bank Pre-Transposed GEMM / Schedule Generalization Refinement *)

Theorem trn1_gemm_8bank_pretransposed_emit_refined :
  forall native_overwrite native_accum target cfg code,
    (tkc_kind cfg = TrnKindTransposeMatmul \/
     (tkc_kind cfg = TrnKindBf16Gemm /\ tkc_lhs_transposed cfg = true)) ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    trn_kernel_lifecycle_ops cfg = trn_gemm_8bank_pretransposed_ops /\
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_gemm_8bank_pretransposed_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    (forall kp A_pre A B m n,
       (forall k, (k < kp)%nat -> A_pre k m = A m k) ->
       trn_systolic_dot kp A_pre B m n = trn_logical_dot kp A B m n) /\
    (forall b1 b2 M N m1 n1 m2 n2,
       0 < M -> 0 < N ->
       0 <= m1 < M -> 0 <= n1 < N ->
       0 <= m2 < M -> 0 <= n2 < N ->
       b1 <> b2 ->
       b1 * (M * N) + m1 * N + n1 <> b2 * (M * N) + m2 * N + n2) /\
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
  intros native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_gemm_8bank_pretransposed_ops).
  { unfold trn_kernel_lifecycle_ops.
    destruct Hkind as [Hk | [Hk Hlt]]; rewrite Hk; [reflexivity | rewrite Hlt; reflexivity]. }
  rewrite Hops in Hlife.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims.
  assert (Hmnk : (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat).
  { destruct Hkind as [Hk | [Hk _]]; rewrite Hk in Hdims;
      repeat rewrite Bool.andb_true_iff in Hdims;
      destruct Hdims as [[Hm Hn] Hk'];
      apply Nat.ltb_lt in Hm, Hn, Hk'; repeat split; assumption. }
  split; [exact Hops|].
  split; [exists gen; split; assumption|].
  split; [exact Hmnk|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_512_tiles_complete_and_disjoint|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [exact trn_pretransposed_dot_eq|].
  split; [exact trn_bmm_3d_index_disjoint|].
  intros steps final products Hch Hprod.
  eapply trn_nc_matmul_chain_error_at; eassumption.
Qed.

(** ** 16. Pass 2: Fused [Matmul + Add + RMSNorm] Epilogue Refinement *)

Theorem trn1_matmul_add_rmsnorm_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindMatmulAddRmsnorm ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    trn_kernel_lifecycle_ops cfg = trn_matmul_add_rmsnorm_ops /\
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_matmul_add_rmsnorm_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    0 < tkc_eps_num cfg /\ 0 < tkc_eps_den cfg /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (forall scale Bab Bc eps_scaled ab_row c_row ideal hw,
       0 < scale ->
       0 <= Bab ->
       0 <= Bc ->
       0 < eps_scaled ->
       length ab_row = length c_row ->
       ab_row <> [] ->
       scale * scale <= eps_scaled * 1000000 ->
       (Bab + Bc) * (Bab + Bc) + eps_scaled <= 1000000 * (scale * scale) ->
       Forall (fun x => Z.abs x <= Bab) ab_row ->
       Forall (fun y => Z.abs y <= Bc) c_row ->
       let n := Z.of_nat (length ab_row) in
       trn_activation_conformance trn1_lut_params TrnActRsqrt (n * (scale * scale)) ideal hw ->
       let denom_num := trn_sum_squares (trn_vec_add ab_row c_row) + n * eps_scaled in
       trn_in_domain_q (trn1_lut_params TrnActRsqrt) denom_num (n * (scale * scale)) /\
       Z.abs (hw denom_num - ideal denom_num) * 1024 <= 1 * Z.abs (ideal denom_num)) /\
    (forall steps final products
            (scale Bab Bc eps_scaled : Z) (ab_row c_row : list Z)
            (unit_scale c_val r_hw r_ref gamma y_bf16 eps_r u_bf16 eta_bf16 : Q),
       trn_bf16_matmul_chain trn1_bf16_matmul_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       0 < scale ->
       0 <= Bab ->
       0 <= Bc ->
       0 < eps_scaled ->
       length ab_row = length c_row ->
       ab_row <> [] ->
       scale * scale <= eps_scaled * 1000000 ->
       (Bab + Bc) * (Bab + Bc) + eps_scaled <= 1000000 * (scale * scale) ->
       Forall (fun x => Z.abs x <= Bab) ab_row ->
       Forall (fun y => Z.abs y <= Bc) c_row ->
       (0 < unit_scale)%Q ->
       (0 <= eps_r)%Q ->
       (0 <= u_bf16)%Q ->
       (Qabs (r_hw - r_ref) <= eps_r)%Q ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         let n := Z.of_nat (length ab_row) in
         trn_in_domain_q (trn1_lut_params TrnActRsqrt)
           (trn_sum_squares (trn_vec_add ab_row c_row) + n * eps_scaled)
           (n * (scale * scale)) /\
         let ab_hw := (inject_Z (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units) / unit_scale)%Q in
         let ab_ref := (inject_Z (mma_sum products) / unit_scale)%Q in
         let h_hw := (ab_hw + c_val)%Q in
         let h_ref := (ab_ref + c_val)%Q in
         let y_hw := (h_hw * r_hw * gamma)%Q in
         let y_ref := (h_ref * r_ref * gamma)%Q in
         let mma_budget :=
           accumulation_error_budget (length steps * mma_rounding_allowances trn1_bf16_matmul_params)
             (mma_denominator trn1_bf16_matmul_params) (mma_flush_noise trn1_bf16_matmul_params)
             (mma_abs_sum products) in
         let eps_mma := (inject_Z mma_budget / unit_scale)%Q in
         let eps_norm := ((eps_mma * Qabs r_hw + Qabs h_ref * eps_r) * Qabs gamma)%Q in
         (Qabs (y_bf16 - y_hw) <= u_bf16 * Qabs y_hw + eta_bf16)%Q ->
         (Qabs (y_bf16 - y_ref) <=
           (1 + u_bf16) * eps_norm + u_bf16 * Qabs y_ref + eta_bf16)%Q).
Proof.
  intros native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_matmul_add_rmsnorm_ops).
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
  split; [apply trn_peel_512_tiles_complete_and_disjoint|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [intros kp A B m n; apply trn_stationary_transpose_dot_eq|].
  split.
  - intros scale Bab Bc eps_scaled ab_row c_row ideal hw Hsc HBab HBc Heps Hlen Hne Hlo Hhi Hab Hc n Hact denom_num.
    assert (Hdom : trn_in_domain_q (trn1_lut_params TrnActRsqrt) denom_num (n * (scale * scale))).
    { subst n denom_num.
      apply (trn_matmul_add_rmsnorm_denom_in_trn1_rsqrt_domain scale Bab Bc eps_scaled ab_row c_row); assumption. }
    destruct (Hact denom_num Hdom) as [_ Herr].
    split; [exact Hdom | exact Herr].
  - intros steps final products scale Bab Bc eps_scaled ab_row c_row
           unit_scale c_val r_hw r_ref gamma y_bf16 eps_r u_bf16 eta_bf16
           Hchain Hprod Hsc HBab HBc Heps Hlen Hne Hlo Hhi Hab Hc Hunit Hepsr Hu Hr_err.
    apply (trn_matmul_add_rmsnorm_error_envelope trn1_bf16_matmul_params native_overwrite native_accum
             steps final products scale Bab Bc eps_scaled ab_row c_row
             unit_scale c_val r_hw r_ref gamma y_bf16 eps_r u_bf16 eta_bf16); assumption.
Qed.

(** ** 17. Pass 3: Dual-Projection SwiGLU Fusion Refinement *)

Theorem trn1_swiglu_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindSwiGlu ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    trn_kernel_lifecycle_ops cfg = trn_swiglu_dual_proj_ops /\
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_swiglu_dual_proj_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    (forall kp A B m n,
       trn_systolic_dot kp (trn_stationary_transpose A) B m n = trn_logical_dot kp A B m n) /\
    (forall g_num scale ideal hw,
       0 < scale ->
       Z.abs g_num <= 16 * scale ->
       trn_activation_conformance trn1_lut_params TrnActSilu scale ideal hw ->
       trn_in_domain_q (trn1_lut_params TrnActSilu) g_num scale /\
       Z.abs (hw g_num - ideal g_num) * 1024 <= Z.abs (ideal g_num)) /\
    (forall gate_steps gate_final gate_products up_steps up_final up_products
            (g_num scale : Z)
            (unit_scale s_ref s_hw eps_silu y_bf16 u_bf16 eta_bf16 : Q),
       trn_bf16_matmul_chain trn1_bf16_matmul_params native_overwrite native_accum gate_steps gate_final ->
       mma_chain_products bf16_mma_normal_spec gate_steps = Some gate_products ->
       trn_bf16_matmul_chain trn1_bf16_matmul_params native_overwrite native_accum up_steps up_final ->
       mma_chain_products bf16_mma_normal_spec up_steps = Some up_products ->
       0 < scale ->
       Z.abs g_num <= 16 * scale ->
       (0 < unit_scale)%Q ->
       (0 <= eps_silu)%Q ->
       (0 <= u_bf16)%Q ->
       (Qabs (s_hw - s_ref) <= eps_silu)%Q ->
       exists gate_units up_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) gate_final = Some gate_units /\
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) up_final = Some up_units /\
         trn_in_domain_q (trn1_lut_params TrnActSilu) g_num scale /\
         let u_hw := (inject_Z (mma_scale (mma_seed_scale bf16_mma_normal_spec) up_units) / unit_scale)%Q in
         let u_ref := (inject_Z (mma_sum up_products) / unit_scale)%Q in
         let up_budget :=
           accumulation_error_budget (length up_steps * mma_rounding_allowances trn1_bf16_matmul_params)
             (mma_denominator trn1_bf16_matmul_params) (mma_flush_noise trn1_bf16_matmul_params)
             (mma_abs_sum up_products) in
         let eps_up := (inject_Z up_budget / unit_scale)%Q in
         let y_hw := (s_hw * u_hw)%Q in
         let y_ref := (s_ref * u_ref)%Q in
         let eps_swiglu := (eps_silu * Qabs u_hw + Qabs s_ref * eps_up)%Q in
         (Qabs (y_hw - y_ref) <= eps_swiglu)%Q /\
         ((Qabs (y_bf16 - y_hw) <= u_bf16 * Qabs y_hw + eta_bf16)%Q ->
          (Qabs (y_bf16 - y_ref) <=
            (1 + u_bf16) * eps_swiglu + u_bf16 * Qabs y_ref + eta_bf16)%Q)).
Proof.
  intros native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_swiglu_dual_proj_ops).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind. reflexivity. }
  rewrite Hops in Hlife.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[Hm Hn] Hk].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  split; [exact Hops|].
  split; [exists gen; split; assumption|].
  split; [repeat split; assumption|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_512_tiles_complete_and_disjoint|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [intros kp A B m n; apply trn_stationary_transpose_dot_eq|].
  split.
  - intros g_num scale ideal hw Hsc Hg Hact.
    split.
    + apply TrnNkibenchComputeTheory.trn_silu_in_trn1_domain; assumption.
    + apply (trn_silu_trn1_rel_error g_num scale ideal hw); assumption.
  - intros gate_steps gate_final gate_products up_steps up_final up_products
           g_num scale unit_scale s_ref s_hw eps_silu y_bf16 u_bf16 eta_bf16
           Hg_ch Hg_pr Hu_ch Hu_pr Hsc Hg Hunit Hsilu Hu Hs_err.
    apply (trn_swiglu_error_envelope trn1_bf16_matmul_params native_overwrite native_accum
             gate_steps gate_final gate_products up_steps up_final up_products
             g_num scale unit_scale s_ref s_hw eps_silu y_bf16 u_bf16 eta_bf16); assumption.
Qed.

(** ** 18. Pass 4: Fused Low-Rank LoRA Refinement *)

Theorem trn1_lora_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindLora ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    trn_kernel_lifecycle_ops cfg = trn_lora_fused_ops /\
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_lora_fused_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg /\ 0 < tkc_rank cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    trn_peel_ok (tkc_k cfg) 128%nat /\
    trn_peel_ok (tkc_rank cfg) 128%nat /\
    (forall kp rank X W A B m n,
       trn_logical_dot kp X W m n +
       trn_logical_dot rank (fun m' r => trn_logical_dot kp X A m' r) B m n =
       trn_logical_dot kp X (fun k n' => W k n' + trn_logical_dot rank A B k n') m n) /\
    (forall steps final products
            (unit_scale eps_h u_bf16 eta_bf16 : Q)
            (h_hw h_ref h_bf16 b_col x_row w_col : list Q),
       trn_bf16_matmul_chain trn1_bf16_matmul_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       (0 < unit_scale)%Q ->
       (0 <= eps_h)%Q ->
       (0 <= u_bf16)%Q ->
       length h_hw = length h_ref ->
       length h_bf16 = length h_ref ->
       length b_col = length h_ref ->
       Forall (fun p => (Qabs (fst p - snd p) <= eps_h)%Q) (combine h_hw h_ref) ->
       Forall (fun p => (Qabs (fst p - snd p) <= u_bf16 * Qabs (snd p) + eta_bf16)%Q) (combine h_bf16 h_hw) ->
       (inject_Z (mma_sum products) / unit_scale == q_dot h_bf16 b_col + q_dot x_row w_col)%Q ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         let y_hw := (inject_Z (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units) / unit_scale)%Q in
         let y_ref := (q_dot x_row w_col + q_dot h_ref b_col)%Q in
         let mma_budget :=
           accumulation_error_budget (length steps * mma_rounding_allowances trn1_bf16_matmul_params)
             (mma_denominator trn1_bf16_matmul_params) (mma_flush_noise trn1_bf16_matmul_params)
             (mma_abs_sum products) in
         (Qabs (y_hw - y_ref) <=
           inject_Z mma_budget / unit_scale +
           q_abs_weighted_sum b_col (q_fused_input_err_terms eps_h u_bf16 eta_bf16 h_ref))%Q).
Proof.
  intros native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_lora_fused_ops).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind. reflexivity. }
  rewrite Hops in Hlife.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[Hm Hn] Hk] Hr].
  apply Nat.ltb_lt in Hm, Hn, Hk, Hr.
  split; [exact Hops|].
  split; [exists gen; split; assumption|].
  split; [repeat split; assumption|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_512_tiles_complete_and_disjoint|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [exact trn_lora_exact_linearity|].
  intros steps final products unit_scale eps_h u_bf16 eta_bf16 h_hw h_ref h_bf16 b_col x_row w_col
         Hchain Hprod Hunit Hepsh Hu Hlh Hlb Hlw Hherr Hbf Halign.
  apply (trn_lora_error_envelope trn1_bf16_matmul_params native_overwrite native_accum
           steps final products unit_scale eps_h u_bf16 eta_bf16
           h_hw h_ref h_bf16 b_col x_row w_col); assumption.
Qed.

(** ** 19. Pass 5: Wide-KV GQA & Causal SDPA Refinement *)

Theorem trn1_gqa_causal_sdpa_emit_refined :
  forall native_overwrite native_accum target cfg code,
    tkc_kind cfg = TrnKindGqaCausalSdpa ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_nc_matmul_bf16_conformance trn1_bf16_matmul_params native_overwrite native_accum ->
    trn_kernel_lifecycle_ops cfg = trn_gqa_wide_kv_ops_for (Z.of_nat (tkc_kv_w cfg)) /\
    In (Z.of_nat (tkc_kv_w cfg)) [512; 1024; 2048] /\
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_gqa_wide_kv_ops_for (Z.of_nat (tkc_kv_w cfg))) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_batch cfg /\ 0 < tkc_m cfg /\ 0 < tkc_n cfg /\
     0 < tkc_k cfg /\ tkc_k cfg <= 128 /\
     0 < tkc_n_kv_heads cfg /\ 0 < tkc_n_q_heads cfg /\
     tkc_n_q_heads cfg mod tkc_n_kv_heads cfg = 0)%nat /\
    0 < tkc_scale_num cfg /\ 0 < tkc_scale_den cfg /\
    (forall n_kv_heads g n_q_heads qh,
       0 < n_kv_heads -> 0 < g -> n_q_heads = g * n_kv_heads ->
       0 <= qh < n_q_heads -> 0 <= qh / g < n_kv_heads) /\
    (forall n_q_heads slice_elems b1 qh1 b2 qh2 idx,
       0 < n_q_heads -> 0 < slice_elems ->
       0 <= qh1 < n_q_heads -> 0 <= qh2 < n_q_heads ->
       (b1, qh1) <> (b2, qh2) ->
       let off1 := trn_gqa_output_offset n_q_heads slice_elems b1 qh1 in
       let off2 := trn_gqa_output_offset n_q_heads slice_elems b2 qh2 in
       ~ (off1 <= idx < off1 + slice_elems /\ off2 <= idx < off2 + slice_elems)) /\
    (forall q_pos q_end k_start (k_len : nat) (f : Z -> Z),
       q_pos <= q_end -> q_end < k_start ->
       fold_right Z.add 0
         (map (fun j => trn_causal_mask_term q_pos (k_start + Z.of_nat j)
                          (f (k_start + Z.of_nat j)))
              (seq 0 k_len)) = 0) /\
    (forall (q_pos seq_len : nat) (scale : Z) (scores : nat -> Z) (exp_scaled : Z -> Z) ideal hw,
       (q_pos < seq_len)%nat ->
       Z.of_nat seq_len <= 1000000 ->
       0 < scale ->
       exp_scaled 0 = scale ->
       (forall d, d <= 0 -> 0 <= exp_scaled d <= scale) ->
       trn_activation_conformance trn1_lut_params TrnActRecipVector scale ideal hw ->
       let m := trn_row_max (scores 0%nat) (map scores (seq 1 q_pos)) in
       let full_terms :=
         map (fun k => trn_causal_mask_term (Z.of_nat q_pos) (Z.of_nat k)
                         (exp_scaled (scores k - m)))
             (seq 0 seq_len) in
       let row_sum := fold_right Z.add 0 full_terms in
       trn_in_domain_q (trn1_lut_params TrnActRecipVector) row_sum scale /\
       Z.abs (hw row_sum - ideal row_sum) * 1024 <= 1 * Z.abs (ideal row_sum)) /\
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
  intros native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[[[[[[[[Hb Hm] Hn] Hk] Hkle] Hnkv] Hnq] Hmod] Hkvw] Hsn] Hsd].
  apply Nat.ltb_lt in Hb, Hm, Hn, Hk, Hnkv, Hnq.
  apply Nat.leb_le in Hkle.
  apply Nat.eqb_eq in Hmod.
  apply Z.ltb_lt in Hsn, Hsd.
  unfold trn_gqa_kv_w_validb in Hkvw.
  repeat rewrite Bool.orb_true_iff in Hkvw.
  assert (Hkvw_cases : tkc_kv_w cfg = 512%nat \/ tkc_kv_w cfg = 1024%nat \/ tkc_kv_w cfg = 2048%nat).
  { destruct Hkvw as [[H512 | H1024] | H2048];
      [left; apply Nat.eqb_eq; exact H512 |
       right; left; apply Nat.eqb_eq; exact H1024 |
       right; right; apply Nat.eqb_eq; exact H2048]. }
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_gqa_wide_kv_ops_for (Z.of_nat (tkc_kv_w cfg))).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind.
    destruct Hkvw_cases as [H512 | [H1024 | H2048]]; rewrite ?H512, ?H1024, ?H2048; reflexivity. }
  assert (Hkvw_in : In (Z.of_nat (tkc_kv_w cfg)) [512; 1024; 2048]).
  { destruct Hkvw_cases as [H512 | [H1024 | H2048]]; rewrite ?H512, ?H1024, ?H2048; cbn; auto. }
  rewrite Hops in Hlife.
  split; [exact Hops|].
  split; [exact Hkvw_in|].
  split; [exists gen; split; assumption|].
  split; [repeat split; assumption|].
  split; [exact Hsn|].
  split; [exact Hsd|].
  split; [exact trn_gqa_kv_head_in_bounds|].
  split; [exact trn_gqa_output_slices_disjoint|].
  split; [exact trn_causal_upper_tile_skip_exact|].
  split.
  - intros q_pos seq_len scale scores exp_scaled ideal hw Hq Hlen Hsc Hexp0 Hexp_bnd Hact m full_terms row_sum.
    assert (Hdom : trn_in_domain_q (trn1_lut_params TrnActRecipVector) row_sum scale).
    { subst m full_terms row_sum.
      apply trn_causal_softmax_sum_in_trn1_reciprocal_domain; assumption. }
    destruct (Hact row_sum Hdom) as [_ Herr].
    split; [exact Hdom | exact Herr].
  - intros steps final products Hch Hprod.
    eapply trn_nc_matmul_chain_error_at; eassumption.
Qed.

(** ** 20. Pass 6: 0-PSUM SBUF Vector Streaming Refinement ([silu], [rope], [adamw]) *)

Theorem trn1_sbuf_vector_streaming_emit_refined :
  forall target cfg code,
    (tkc_kind cfg = TrnKindSilu \/ tkc_kind cfg = TrnKindRope \/ tkc_kind cfg = TrnKindAdamW) ->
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
    trn_peel_ok (tkc_n cfg) 512%nat /\
    (forall x_num x_den ideal hw,
       0 < x_den ->
       Z.abs x_num <= 16 * x_den ->
       trn_activation_conformance trn1_lut_params TrnActSilu x_den ideal hw ->
       trn_in_domain_q (trn1_lut_params TrnActSilu) x_num x_den /\
       Z.abs (hw x_num - ideal x_num) * 1024 <= Z.abs (ideal x_num)) /\
    (forall (y_hw y_ref y_bf16 eta_bf16 : Q),
       (Qabs (y_hw - y_ref) <= (1 # 1024) * Qabs y_ref)%Q ->
       (Qabs (y_bf16 - y_hw) <= trn_u_bf16 * Qabs y_hw + eta_bf16)%Q ->
       (Qabs (y_bf16 - y_ref) <= (1281 # 262144) * Qabs y_ref + eta_bf16)%Q) /\
    (forall x0 x1 c s : Q,
       (c * c + s * s == 1)%Q ->
       let y0 := (x0 * c - x1 * s)%Q in
       let y1 := (x0 * s + x1 * c)%Q in
       (y0 * y0 + y1 * y1 == x0 * x0 + x1 * x1)%Q) /\
    (forall v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den ideal hw,
       0 <= v0_num -> 0 < v0_den -> 0 < g_den ->
       0 < beta2_num -> beta2_num < beta2_den ->
       0 < bc2_num -> bc2_num <= bc2_den ->
       0 < eps_num -> 0 < eps_den ->
       eps_den <= eps_num * 1000000 ->
       let d_num := trn_adamw_denom_num v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den in
       let d_den := trn_adamw_denom_den v0_den g_den beta2_den bc2_num eps_den in
       d_num <= 1000000 * d_den ->
       trn_activation_conformance trn1_lut_params TrnActRsqrt d_den ideal hw ->
       trn_in_domain_q (trn1_lut_params TrnActRsqrt) d_num d_den /\
       Z.abs (hw d_num - ideal d_num) * 1024 <= 1 * Z.abs (ideal d_num)) /\
    (forall (p lr wd m_hw m_ref inv_hw inv_ref eps_m eps_inv : Q),
       (0 <= lr)%Q -> (0 <= eps_m)%Q -> (0 <= eps_inv)%Q ->
       (Qabs (m_hw - m_ref) <= eps_m)%Q ->
       (Qabs (inv_hw - inv_ref) <= eps_inv)%Q ->
       let p_hw  := ((1 - lr * wd) * p - lr * m_hw * inv_hw)%Q in
       let p_ref := ((1 - lr * wd) * p - lr * m_ref * inv_ref)%Q in
       (Qabs (p_hw - p_ref) <=
         lr * (Qabs m_ref * eps_inv + (Qabs inv_ref + eps_inv) * eps_m))%Q).
Proof.
  intros target cfg code Hkind Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims.
  assert (Hmn : (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat).
  { destruct Hkind as [Hk | [Hk | Hk]]; rewrite Hk in Hdims;
      repeat rewrite Bool.andb_true_iff in Hdims.
    - destruct Hdims as [Hm Hn]. apply Nat.ltb_lt in Hm, Hn. split; assumption.
    - destruct Hdims as [[Hm Hn] _]. apply Nat.ltb_lt in Hm, Hn. split; assumption.
    - destruct Hdims as [[[Hm Hn] _] _]. apply Nat.ltb_lt in Hm, Hn. split; assumption. }
  split; [exists gen; split; assumption|].
  split; [exact Hmn|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_512_tiles_complete_and_disjoint|].
  split.
  - intros x_num x_den ideal hw Hden Habs Hact.
    split; [apply TrnNkibenchSeqTheory.trn_silu_in_trn1_domain; assumption |
            apply (trn_silu_trn1_rel_error x_num x_den ideal hw); assumption].
  - split; [exact trn_silu_bf16_error_envelope|].
    split; [exact trn_rope_givens_unit_norm_preserved|].
    split.
    + intros v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den ideal hw
             Hv0 Hv0d Hgd Hb2p Hb2l Hbc2p Hbc2l Hepsp Hepsd Hlo d_num d_den Hhi Hact.
      assert (Hdom : trn_in_domain_q (trn1_lut_params TrnActRsqrt) d_num d_den).
      { subst d_num d_den. apply trn_adamw_denom_in_trn1_rsqrt_domain; assumption. }
      destruct (Hact d_num Hdom) as [_ Herr].
      split; [exact Hdom | exact Herr].
    + exact trn_adamw_update_error_bound.
Qed.

(** ** 21. Pass 7: Selective Scan ([mamba] / [nisa.tensor_tensor_scan]) Refinement *)

Theorem trn1_mamba_scan_emit_refined :
  forall target cfg code,
    tkc_kind cfg = TrnKindMambaScan ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_kernel_lifecycle_ops cfg = trn_mamba_scan_ops /\
    (exists gen,
       trn_target_gen target = Some gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_mamba_scan_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    trn_peel_ok (tkc_m cfg) 128%nat /\
    trn_peel_ok (tkc_n cfg) 512%nat /\
    (forall h0 xs ys,
       trn_affine_scan h0 (xs ++ ys)%list =
       (trn_affine_scan h0 xs ++ trn_affine_scan (last (trn_affine_scan h0 xs) h0) ys)%list) /\
    (forall delta_num d_den a_num a_den ideal hw,
       0 < d_den ->
       0 < a_den ->
       0 <= delta_num ->
       a_num <= 0 ->
       (-88) * (d_den * a_den) <= delta_num * a_num ->
       trn_activation_conformance trn1_lut_params TrnActExp (d_den * a_den) ideal hw ->
       trn_in_domain_q (trn1_lut_params TrnActExp) (delta_num * a_num) (d_den * a_den) /\
       Z.abs (hw (delta_num * a_num) - ideal (delta_num * a_num)) * 1024 <=
         1 * Z.abs (ideal (delta_num * a_num))) /\
    (forall h0 xs errs eps,
       (0 <= eps)%Q ->
       length xs = length errs ->
       Forall (fun ab => (0 <= fst ab <= 1)%Q) xs ->
       Forall (fun e => (Qabs e <= eps)%Q) errs ->
       (Qabs (last (trn_affine_scan_perturbed h0 xs errs) h0 -
              last (trn_affine_scan h0 xs) h0)
         <= inject_Z (Z.of_nat (length xs)) * eps)%Q /\
       Forall (fun p => (Qabs (fst p - snd p) <= inject_Z (Z.of_nat (length xs)) * eps)%Q)
         (combine (trn_affine_scan_perturbed h0 xs errs) (trn_affine_scan h0 xs))).
Proof.
  intros target cfg code Hkind Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [_ Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_mamba_scan_ops).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind. reflexivity. }
  rewrite Hops in Hlife.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[Hm Hn] Hk].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  split; [exact Hops|].
  split; [exists gen; split; assumption|].
  split; [repeat split; assumption|].
  split; [apply trn_peel_ok_proven; lia|].
  split; [apply trn_peel_512_tiles_complete_and_disjoint|].
  split; [exact trn_affine_scan_tiled_equiv|].
  split.
  - intros delta_num d_den a_num a_den ideal hw Hdd Had Hdel Ha Hlo Hact.
    assert (Hdom : trn_in_domain_q (trn1_lut_params TrnActExp) (delta_num * a_num) (d_den * a_den)).
    { apply trn_mamba_exp_in_trn1_domain; assumption. }
    destruct (Hact (delta_num * a_num) Hdom) as [_ Herr].
    split; [exact Hdom | exact Herr].
  - exact trn_mamba_scan_contraction_stability.
Qed.

(** ** 22. Pass 8: [trn.sbuf_ssa_unpin] SBUF Address Erasure & Capacity Refinement *)

Theorem trn1_sbuf_ssa_unpin_emit_refined :
  forall target cfg code,
    tkc_sbuf_ssa_unpin cfg = true ->
    print_trn_nki_kernel target cfg = Some code ->
    (forall off, trn_sbuf_addr_suffix (tkc_sbuf_ssa_unpin cfg) off = ""%string) /\
    (forall off_z, trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) off_z = ""%string) /\
    (exists gen,
       trn_target_gen target = Some gen /\
       trn_kind_supported_on_genb gen (tkc_kind cfg) = true /\
       trn_sbuf_ssa_capacity_feasible gen
         (trn_trace_erase_sbuf_addr (trn_kernel_lifecycle_ops cfg)) /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           (trn_kernel_lifecycle_ops cfg) = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall id r z, In (id, r, z) (tls_sbuf_live st') ->
            0 <= sbuf_p_start r /\ 0 < sbuf_p_len r /\
            sbuf_p_start r + sbuf_p_len r <= trn_sbuf_partitions /\
            0 <= sbuf_f_byte_start r /\ 0 < sbuf_f_byte_len r /\
            sbuf_f_byte_start r + sbuf_f_byte_len r <= trn_sbuf_part_bytes gen /\
            sbuf_rect_area r <= trn_sbuf_bytes gen) /\
         sbuf_live_bytes (tls_sbuf_live st') <= trn_sbuf_bytes gen /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)).
Proof.
  intros target cfg code Hunpin Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit)
    as [gen [Hgen [Hsup _]]].
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit
    as [gen' [Hgen' [_ [_ [_ Hchk]]]]].
  rewrite Hgen in Hgen'. injection Hgen' as <-.
  assert (Hpart : trn_target_sbuf_bytes gen = trn_sbuf_part_bytes gen)
    by (destruct gen; reflexivity).
  rewrite Hpart in Hchk.
  pose proof (trn_sbuf_ssa_unpin_capacity_sound gen (trn_kernel_lifecycle_ops cfg) Hchk)
    as [st' [Hrun [Hinv [Hrects [Htot Hempty]]]]].
  pose proof (trn_sbuf_ssa_unpin_preserves_semantics gen (trn_kernel_lifecycle_ops cfg) Hchk)
    as Hfeas.
  split; [intro off; rewrite Hunpin; reflexivity|].
  split; [intro off_z; rewrite Hunpin; reflexivity|].
  exists gen.
  split; [exact Hgen|].
  split; [exact Hsup|].
  split; [exact Hfeas|].
  exists st'.
  rewrite Hpart.
  split; [exact Hrun|].
  split; [exact Hinv|].
  split; [exact Hrects|].
  split; [exact Htot|].
  exact Hempty.
Qed.

(** ** 23. Roofline V2 Pass Refinements (Passes V2-1 .. V2-5) *)

(** *** 23.1 Pass V2-1: [trn.dual_engine_psum_drain] Refinement *)
Theorem trn1_dual_engine_psum_drain_refined :
  forall target cfg code,
    print_trn_nki_kernel target cfg = Some code ->
    (exists gen,
       trn_target_gen target = Some gen /\
       trn_kind_supported_on_genb gen (tkc_kind cfg) = true /\
       (exists st_base,
          trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
            (trn_kernel_lifecycle_ops cfg) = Some st_base /\
          trn_lifecycle_inv (trn_target_sbuf_bytes gen) st_base /\
          (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_base b = PsumEmpty)) /\
       trn_port_legalb gen TrnVector TrnOpTensorCopy = true /\
       trn_port_legalb gen TrnScalar (TrnOpActivation TrnPsum TrnSbuf) = true /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_dual_engine_psum_drain_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall (A : Type) (split : Z) (banks : list Z) (psum : Z -> A),
       trn_drain_dual_engine split banks psum = trn_drain_all_ve banks psum) /\
    (forall (split : Z) (banks : list Z) (psum : Z -> Q),
       Forall2 Qeq
         (map (fun b => if b <? split then psum b else (1 * psum b + 0)%Q) banks)
         (map psum banks)).
Proof.
  intros target cfg code Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [Hsup Hlife]]].
  split.
  - exists gen.
    destruct (trn_dual_engine_drain_ports_legal gen) as [Hve [_ [Hse _]]].
    split; [exact Hgen|].
    split; [exact Hsup|].
    split; [exact Hlife|].
    split; [exact Hve|].
    split; [exact Hse|].
    apply trn_lifecycle_checkb_sound.
    destruct gen; cbn [trn_target_sbuf_bytes].
    + exact trn_dual_engine_psum_drain_lifecycle_ok.
    + exact trn_dual_engine_psum_drain_lifecycle_valid_on_trn2.
  - split.
    + exact trn_dual_engine_psum_drain_value_eq.
    + exact trn_dual_engine_psum_drain_q_eq.
Qed.

(** *** 23.2 Pass V2-2: [trn.vec_to_scalar_offload] ([adamw]) Refinement *)
Theorem trn1_vec_to_scalar_offload_adamw_refined :
  forall target cfg code,
    tkc_kind cfg = TrnKindAdamW ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_kernel_lifecycle_ops cfg = trn_adamw_inplace_ops /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat /\
    (exists gen,
       trn_target_gen target = Some gen /\
       trn_kind_supported_on_genb gen TrnKindAdamW = true /\
       (exists st_base,
          trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
            trn_adamw_inplace_ops = Some st_base /\
          trn_lifecycle_inv (trn_target_sbuf_bytes gen) st_base /\
          (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_base b = PsumEmpty)) /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_adamw_se_offload_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall g : Q, (trn_se_square_q g == trn_ve_square_q g)%Q) /\
    (forall c x : Q, (trn_se_copy_scale_q c x == trn_ve_scale_q c x)%Q) /\
    (forall v bc2 inv_bc2 : Q,
       (~ bc2 == 0)%Q ->
       (inv_bc2 * bc2 == 1)%Q ->
       (trn_se_v_hat_q inv_bc2 v == trn_ve_v_hat_q v bc2)%Q) /\
    (forall v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den ideal hw,
       0 <= v0_num -> 0 < v0_den -> 0 < g_den ->
       0 < beta2_num -> beta2_num < beta2_den ->
       0 < bc2_num -> bc2_num <= bc2_den ->
       0 < eps_num -> 0 < eps_den ->
       eps_den <= eps_num * 1000000 ->
       let d_num := trn_adamw_denom_num v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den in
       let d_den := trn_adamw_denom_den v0_den g_den beta2_den bc2_num eps_den in
       d_num <= 1000000 * d_den ->
       trn_activation_conformance trn1_lut_params TrnActRsqrt d_den ideal hw ->
       trn_in_domain_q (trn1_lut_params TrnActRsqrt) d_num d_den /\
       Z.abs (hw d_num - ideal d_num) * 1024 <= 1 * Z.abs (ideal d_num)) /\
    (forall (p lr wd m_hw m_ref inv_hw inv_ref eps_m eps_inv : Q),
       (0 <= lr)%Q -> (0 <= eps_m)%Q -> (0 <= eps_inv)%Q ->
       (Qabs (m_hw - m_ref) <= eps_m)%Q ->
       (Qabs (inv_hw - inv_ref) <= eps_inv)%Q ->
       let p_hw  := ((1 - lr * wd) * p - lr * m_hw * inv_hw)%Q in
       let p_ref := ((1 - lr * wd) * p - lr * m_ref * inv_ref)%Q in
       (Qabs (p_hw - p_ref) <=
         lr * (Qabs m_ref * eps_inv + (Qabs inv_ref + eps_inv) * eps_m))%Q).
Proof.
  intros target cfg code Hkind Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [Hsup Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_adamw_inplace_ops).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind. reflexivity. }
  rewrite Hops in Hlife.
  rewrite Hkind in Hsup.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[Hm Hn] _] _].
  apply Nat.ltb_lt in Hm, Hn.
  destruct trn_adamw_se_offload_alg_equiv as [Hsq [Hsc Hvh]].
  split; [exact Hops|].
  split; [split; assumption|].
  split.
  - exists gen.
    split; [exact Hgen|].
    split; [exact Hsup|].
    split; [exact Hlife|].
    apply trn_lifecycle_checkb_sound.
    destruct gen; cbn [trn_target_sbuf_bytes].
    + exact trn_adamw_se_offload_lifecycle_ok.
    + exact trn_adamw_se_offload_lifecycle_valid_on_trn2.
  - split; [exact Hsq|].
    split; [exact Hsc|].
    split; [exact Hvh|].
    split.
    + intros v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den ideal hw
             Hv0 Hv0d Hgd Hb2p Hb2l Hbc2p Hbc2l Hepsp Hepsd Hlo d_num d_den Hhi Hact.
      assert (Hdom : trn_in_domain_q (trn1_lut_params TrnActRsqrt) d_num d_den).
      { subst d_num d_den. apply trn_adamw_denom_in_trn1_rsqrt_domain; assumption. }
      destruct (Hact d_num Hdom) as [_ Herr].
      split; [exact Hdom | exact Herr].
    + exact trn_adamw_update_error_bound.
Qed.

(** *** 23.3 Pass V2-3: [trn.partition_pack_128] ([rope_single_freq_apply]) Refinement *)
Theorem trn1_partition_pack_128_rope_refined :
  forall target cfg code,
    tkc_kind cfg = TrnKindRope ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_kernel_lifecycle_ops cfg = trn_rope_streaming_ops /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg)%nat /\
    (exists gen,
       trn_target_gen target = Some gen /\
       trn_kind_supported_on_genb gen TrnKindRope = true /\
       (exists st_base,
          trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
            trn_rope_streaming_ops = Some st_base /\
          trn_lifecycle_inv (trn_target_sbuf_bytes gen) st_base /\
          (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_base b = PsumEmpty)) /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_rope_pack128_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall tile_l : nat,
       (forall chunk p l, (p < 64)%nat -> (l < tile_l)%nat ->
          let '(P, l') := trn_pack128_fwd chunk p l in
          (P < 128)%nat /\ (l' < tile_l)%nat /\ trn_pack128_inv P l' = (chunk, p, l)) /\
       (forall P l, (P < 128)%nat -> (l < tile_l)%nat ->
          let '(chunk, p, l') := trn_pack128_inv P l in
          (p < 64)%nat /\ (l' < tile_l)%nat /\ trn_pack128_fwd chunk p l' = (P, l))) /\
    (forall (tile_l : nat) (x0_pack x1_pack cos_pack sin_pack : nat -> nat -> Q)
            (chunk : bool) (p l : nat),
       (p < 64)%nat ->
       (l < tile_l)%nat ->
       let '(P, l') := trn_pack128_fwd chunk p l in
       let c := cos_pack P l' in
       let s := sin_pack P l' in
       (c * c + s * s == 1)%Q ->
       let y0 := (x0_pack P l' * c - x1_pack P l' * s)%Q in
       let y1 := (x0_pack P l' * s + x1_pack P l' * c)%Q in
       (P < 128)%nat /\
       trn_pack128_inv P l' = (chunk, p, l) /\
       (y0 * y0 + y1 * y1 == x0_pack P l' * x0_pack P l' + x1_pack P l' * x1_pack P l')%Q).
Proof.
  intros target cfg code Hkind Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [Hsup Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_rope_streaming_ops).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind. reflexivity. }
  rewrite Hops in Hlife.
  rewrite Hkind in Hsup.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[Hm Hn] _].
  apply Nat.ltb_lt in Hm, Hn.
  split; [exact Hops|].
  split; [split; assumption|].
  split.
  - exists gen.
    split; [exact Hgen|].
    split; [exact Hsup|].
    split; [exact Hlife|].
    apply trn_lifecycle_checkb_sound.
    destruct gen; cbn [trn_target_sbuf_bytes].
    + exact trn_rope_pack128_lifecycle_ok.
    + exact trn_rope_pack128_lifecycle_valid_on_trn2.
  - split.
    + exact trn_rope_pack128_bijection.
    + exact trn_rope_pack128_norm_preserved.
Qed.

(** *** 23.4 Pass V2-4: [trn.swiglu_all_weights_sbuf] Refinement *)
Theorem trn1_swiglu_all_weights_sbuf_refined :
  forall target cfg code,
    tkc_kind cfg = TrnKindSwiGlu ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_kernel_lifecycle_ops cfg = trn_swiglu_dual_proj_ops /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    trn_swiglu_weights_bytes = 18 * 1024 * 1024 /\
    (exists gen,
       trn_target_gen target = Some gen /\
       trn_kind_supported_on_genb gen TrnKindSwiGlu = true /\
       (exists st_base,
          trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
            trn_swiglu_dual_proj_ops = Some st_base /\
          trn_lifecycle_inv (trn_target_sbuf_bytes gen) st_base /\
          (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_base b = PsumEmpty)) /\
       trn_swiglu_all_weights_total_bytes < trn_sbuf_bytes gen /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_swiglu_all_weights_sbuf_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall params native_overwrite native_accum
            gate_steps gate_final gate_products
            up_steps up_final up_products
            (g_num scale : Z)
            (unit_scale s_ref s_hw eps_silu y_bf16 u_bf16 eta_bf16 : Q),
       trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
       trn_bf16_matmul_chain params native_overwrite native_accum gate_steps gate_final ->
       mma_chain_products bf16_mma_normal_spec gate_steps = Some gate_products ->
       trn_bf16_matmul_chain params native_overwrite native_accum up_steps up_final ->
       mma_chain_products bf16_mma_normal_spec up_steps = Some up_products ->
       0 < scale ->
       Z.abs g_num <= 16 * scale ->
       (0 < unit_scale)%Q ->
       (0 <= eps_silu)%Q ->
       (0 <= u_bf16)%Q ->
       (Qabs (s_hw - s_ref) <= eps_silu)%Q ->
       exists gate_units up_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) gate_final = Some gate_units /\
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) up_final = Some up_units /\
         trn_in_domain_q (trn1_lut_params TrnActSilu) g_num scale /\
         let u_hw := (inject_Z (mma_scale (mma_seed_scale bf16_mma_normal_spec) up_units) / unit_scale)%Q in
         let u_ref := (inject_Z (mma_sum up_products) / unit_scale)%Q in
         let up_budget :=
           accumulation_error_budget (length up_steps * mma_rounding_allowances params)
             (mma_denominator params) (mma_flush_noise params) (mma_abs_sum up_products) in
         let eps_up := (inject_Z up_budget / unit_scale)%Q in
         let y_hw := (s_hw * u_hw)%Q in
         let y_ref := (s_ref * u_ref)%Q in
         let eps_swiglu := (eps_silu * Qabs u_hw + Qabs s_ref * eps_up)%Q in
         (Qabs (y_hw - y_ref) <= eps_swiglu)%Q /\
         ((Qabs (y_bf16 - y_hw) <= u_bf16 * Qabs y_hw + eta_bf16)%Q ->
          (Qabs (y_bf16 - y_ref) <=
            (1 + u_bf16) * eps_swiglu + u_bf16 * Qabs y_ref + eta_bf16)%Q)).
Proof.
  intros target cfg code Hkind Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [Hsup Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_swiglu_dual_proj_ops).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind. reflexivity. }
  rewrite Hops in Hlife.
  rewrite Hkind in Hsup.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[Hm Hn] Hk].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  destruct trn_swiglu_all_weights_sbuf_capacity_ok as [Hw [Hcap2 Hcap3]].
  split; [exact Hops|].
  split; [repeat split; assumption|].
  split; [exact Hw|].
  split.
  - exists gen.
    split; [exact Hgen|].
    split; [exact Hsup|].
    split; [exact Hlife|].
    split.
    + destruct gen; [exact Hcap2 | exact Hcap3].
    + apply trn_lifecycle_checkb_sound.
      destruct gen; cbn [trn_target_sbuf_bytes].
      * exact trn_swiglu_all_weights_sbuf_lifecycle_ok.
      * exact trn_swiglu_all_weights_sbuf_lifecycle_valid_on_trn2.
  - exact trn_swiglu_all_weights_sbuf_preserves_error_envelope.
Qed.

(** *** 23.5 Pass V2-5: [trn.mamba_fused_exp_scale_and_shuffle] Refinement *)
Theorem trn1_mamba_fused_exp_scale_refined :
  forall target cfg code,
    tkc_kind cfg = TrnKindMambaScan ->
    print_trn_nki_kernel target cfg = Some code ->
    trn_kernel_lifecycle_ops cfg = trn_mamba_scan_ops /\
    (0 < tkc_m cfg /\ 0 < tkc_n cfg /\ 0 < tkc_k cfg)%nat /\
    (exists gen,
       trn_target_gen target = Some gen /\
       trn_kind_supported_on_genb gen TrnKindMambaScan = true /\
       (exists st_base,
          trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
            trn_mamba_scan_ops = Some st_base /\
          trn_lifecycle_inv (trn_target_sbuf_bytes gen) st_base /\
          (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st_base b = PsumEmpty)) /\
       exists st',
         trn_lifecycle_run gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
           trn_mamba_fused_exp_ops = Some st' /\
         trn_lifecycle_inv (trn_target_sbuf_bytes gen) st' /\
         (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty)) /\
    (forall delta a : Q, (trn_mamba_fused_exp_arg delta a == trn_mamba_unfused_exp_arg delta a)%Q) /\
    (forall delta_num d_den a_num a_den ideal hw,
       0 < d_den ->
       0 < a_den ->
       0 <= delta_num ->
       a_num <= 0 ->
       (-88) * (a_den * d_den) <= a_num * delta_num ->
       trn_activation_conformance trn1_lut_params TrnActExp (a_den * d_den) ideal hw ->
       trn_in_domain_q (trn1_lut_params TrnActExp) (a_num * delta_num) (a_den * d_den) /\
       Z.abs (hw (a_num * delta_num) - ideal (a_num * delta_num)) * 1024 <=
         1 * Z.abs (ideal (a_num * delta_num))) /\
    (forall (A : Type) (s : Z) (src : Z -> A),
       0 <= s < 16 ->
       trn_shuffle_mask_validb 16 (trn_mamba_shuffle_mask s) = true /\
       length (trn_stream_shuffle_apply src (trn_mamba_shuffle_mask s)) = 32%nat /\
       (forall (i : nat) (d : A),
          (i < 32)%nat ->
          nth i (trn_stream_shuffle_apply src (trn_mamba_shuffle_mask s)) d = src s)) /\
    (forall h0 xs errs eps,
       (0 <= eps)%Q ->
       length xs = length errs ->
       Forall (fun ab => (0 <= fst ab <= 1)%Q) xs ->
       Forall (fun e => (Qabs e <= eps)%Q) errs ->
       (Qabs (last (trn_affine_scan_perturbed h0 xs errs) h0 -
              last (trn_affine_scan h0 xs) h0)
         <= inject_Z (Z.of_nat (length xs)) * eps)%Q /\
       Forall (fun p => (Qabs (fst p - snd p) <= inject_Z (Z.of_nat (length xs)) * eps)%Q)
         (combine (trn_affine_scan_perturbed h0 xs errs) (trn_affine_scan h0 xs))).
Proof.
  intros target cfg code Hkind Hemit.
  pose proof (trn_nki_emit_lifecycle_sound target cfg code Hemit) as [gen [Hgen [Hsup Hlife]]].
  assert (Hops : trn_kernel_lifecycle_ops cfg = trn_mamba_scan_ops).
  { unfold trn_kernel_lifecycle_ops. rewrite Hkind. reflexivity. }
  rewrite Hops in Hlife.
  rewrite Hkind in Hsup.
  apply print_trn_nki_kernel_some_valid in Hemit.
  apply trn_kernel_config_validb_parts in Hemit as [_ [_ [_ [_ [Hdims _]]]]].
  unfold trn_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[Hm Hn] Hk].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  split; [exact Hops|].
  split; [repeat split; assumption|].
  split.
  - exists gen.
    split; [exact Hgen|].
    split; [exact Hsup|].
    split; [exact Hlife|].
    apply trn_lifecycle_checkb_sound.
    destruct gen; cbn [trn_target_sbuf_bytes].
    + exact trn_mamba_fused_exp_lifecycle_ok.
    + exact trn_mamba_fused_exp_lifecycle_valid_on_trn2.
  - split; [exact trn_mamba_fused_exp_arg_eq|].
    split.
    + intros delta_num d_den a_num a_den ideal hw Hdd Had Hdel Ha Hlo Hact.
      assert (Hdom : trn_in_domain_q (trn1_lut_params TrnActExp) (a_num * delta_num) (a_den * d_den)).
      { apply trn_mamba_fused_exp_in_trn1_domain; assumption. }
      destruct (Hact (a_num * delta_num) Hdom) as [_ Herr].
      split; [exact Hdom | exact Herr].
    + split; [exact trn_mamba_shuffle_broadcast_sound|].
      exact trn_mamba_scan_contraction_stability.
Qed.
