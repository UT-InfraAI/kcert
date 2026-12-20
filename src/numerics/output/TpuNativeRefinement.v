(** * Parameter-Polymorphic Origin-Matched Refinements for Google TPU (tpu_v5e@v0 & tpu_v6e@v0) Mosaic MLIR Kernels.

    Proves strictly closed ([Closed under the global context]) end-to-end
    soundness theorems conditioned on [print_tpu_mosaic_kernel target cfg = Some code]:
    - [tpu_mosaic_emit_rejects_non_tpu] / [tpu_mosaic_emit_rejects_cuda_and_trn]:
      CUDA ([a100@v0] / [h100@v0]) and Trainium ([trn1@v0] / [trn2@v0]) targets
      are unconditionally rejected.
    - [tpu_mosaic_emit_dma_lifecycle_sound]: every emitted Mosaic MLIR kernel
      satisfies [tpu_dma_inv] (4096B-aligned, VMEM-bounded, pairwise disjoint
      VMEM allocations) and drains all 8 async DMA semaphores back to [DmaIdle].
    - [tpu_mxu_chain_error_at]: chained BF16->FP32 systolic MXU accumulation
      bound composing [MmaEnvelope.mma_chain_error].
    - [tpu_bf16_gemm_emit_refined_at] / [tpu_v5e_bf16_gemm_emit_refined] /
      [tpu_v6e_bf16_gemm_emit_refined]: DMA lifecycle soundness, peeled tile
      completeness & disjointness (128 on v5e, 256 on v6e), zero-padded MXU dot
      equivalence, and chained [MmaEnvelope] BF16->FP32 error bound.
    - [tpu_rmsnorm_emit_refined_at] / [tpu_v5e_rmsnorm_emit_refined] /
      [tpu_v6e_rmsnorm_emit_refined]: DMA lifecycle soundness, peeled tile
      completeness & disjointness, and [rsqrt] VPU domain discharge + relative
      error bound.
    - [tpu_online_softmax_emit_refined_at] / [tpu_v5e_online_softmax_emit_refined] /
      [tpu_v6e_online_softmax_emit_refined]: DMA lifecycle soundness, peeled tile
      completeness & disjointness, and zero-premise [reciprocal] VPU domain
      discharge ([l_i in [1, N]]) + relative error bound.
    - [tpu_fused_online_sdpa_emit_refined_at] / [tpu_v5e_fused_online_sdpa_emit_refined] /
      [tpu_v6e_fused_online_sdpa_emit_refined]: DMA lifecycle soundness, peeled
      tile completeness & disjointness, XLU transpose involution, zero-padded MXU
      dot equivalence, chained [MmaEnvelope] error bound, and zero-premise
      [reciprocal] VPU domain discharge + relative error bound. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Baseline MmaEnvelope MmaBFloatNumerics
  TpuScratchpad TpuDmaLifecycle TpuMxuNumerics TpuVpuApprox.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Limits Baseline.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory TpuTileAndXluTheory
  TpuDomainDischargeTheory.
From Kcert.Emit Require Import TpuMosaicPrinter.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Target Isolation: Non-TPU, CUDA, and Trainium Targets Unconditionally Rejected *)

Theorem tpu_mosaic_emit_rejects_non_tpu : forall target cfg,
  selection_architecture (selected_identity target) <> "tpu_v5e"%string ->
  selection_architecture (selected_identity target) <> "tpu_v6e"%string ->
  print_tpu_mosaic_kernel target cfg = None.
Proof.
  intros target cfg Hn5 Hn6.
  unfold print_tpu_mosaic_kernel, tpu_target_gen.
  destruct (String.eqb (selection_architecture (selected_identity target)) "tpu_v5e"%string) eqn:E5.
  - apply String.eqb_eq in E5. contradiction.
  - destruct (String.eqb (selection_architecture (selected_identity target)) "tpu_v6e"%string) eqn:E6.
    + apply String.eqb_eq in E6. contradiction.
    + reflexivity.
Qed.

Theorem tpu_mosaic_emit_rejects_cuda_and_trn : forall device cfg,
  print_tpu_mosaic_kernel (a100_default_target device) cfg = None /\
  print_tpu_mosaic_kernel (a100_floating_default_target device) cfg = None /\
  print_tpu_mosaic_kernel (h100_default_target device) cfg = None /\
  print_tpu_mosaic_kernel (h100_floating_default_target device) cfg = None /\
  print_tpu_mosaic_kernel (trn1_default_target device) cfg = None /\
  print_tpu_mosaic_kernel (trn1_floating_default_target device) cfg = None /\
  print_tpu_mosaic_kernel (trn2_default_target device) cfg = None /\
  print_tpu_mosaic_kernel (trn2_floating_default_target device) cfg = None.
Proof.
  intros device cfg.
  repeat split; apply tpu_mosaic_emit_rejects_non_tpu; cbn; discriminate.
Qed.

(** ** 2. Universal VMEM & Async DMA Semaphore Lifecycle Soundness *)

Theorem tpu_mosaic_emit_dma_lifecycle_sound : forall target cfg code,
  print_tpu_mosaic_kernel target cfg = Some code ->
  exists gen,
    tpu_target_gen target = Some gen /\
    exists st',
      tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init
        (tpu_kernel_dma_ops gen cfg) = Some st' /\
      tpu_dma_inv (tpu_vmem_bytes_limit gen) st' /\
      (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle).
Proof.
  intros target cfg code Hemit.
  apply print_tpu_mosaic_kernel_some_valid in Hemit.
  apply tpu_kernel_config_validb_parts in Hemit as [gen [Hgen [_ [_ Hdma]]]].
  exists gen. split; [exact Hgen|].
  apply tpu_dma_checkb_sound. exact Hdma.
Qed.

(** ** 3. Chained Systolic MXU Accumulation Soundness (Overwrite + Accumulate) *)

Inductive tpu_mxu_accum_chain
    (params : mma_envelope_parameters)
    (native_accum : mma_dot -> Z -> Prop)
    : Z -> list (list Z * list Z) -> Z -> Prop :=
| TpuAccDone : forall acc,
    tpu_mxu_accum_chain params native_accum acc [] acc
| TpuAccStep : forall acc lhs rhs mid rest final,
    mma_guardb bf16_mma_normal_spec params
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := acc |} = true ->
    native_accum {| mma_left := lhs; mma_right := rhs; mma_accumulator := acc |} mid ->
    tpu_mxu_accum_chain params native_accum mid rest final ->
    tpu_mxu_accum_chain params native_accum acc ((lhs, rhs) :: rest) final.

Inductive tpu_mxu_chain
    (params : mma_envelope_parameters)
    (native_overwrite : list Z -> list Z -> Z -> Prop)
    (native_accum : mma_dot -> Z -> Prop)
    : list (list Z * list Z) -> Z -> Prop :=
| TpuMatmulStart : forall lhs rhs first rest final,
    mma_guardb bf16_mma_normal_spec params
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := tpu_fp32_pos_zero |} = true ->
    native_overwrite lhs rhs first ->
    tpu_mxu_accum_chain params native_accum first rest final ->
    tpu_mxu_chain params native_overwrite native_accum ((lhs, rhs) :: rest) final.

Local Lemma tpu_fp32_pos_zero_units :
  floating_finite_units (mma_acc_format bf16_mma_normal_spec) tpu_fp32_pos_zero = Some 0.
Proof.
  vm_compute. reflexivity.
Qed.

Local Lemma tpu_accum_chain_to_mma_chain : forall params native_accum seed steps final,
  mma_numerical_conformance bf16_mma_normal_spec params native_accum ->
  tpu_mxu_accum_chain params native_accum seed steps final ->
  mma_chain bf16_mma_normal_spec params seed steps final.
Proof.
  intros params native_accum seed steps final Hconf Hch.
  induction Hch as [acc | acc lhs rhs mid rest final Hguard Hstep Hrest IH].
  - constructor.
  - eapply conforming_mma_chain_step; eassumption.
Qed.

Theorem tpu_mxu_chain_error_at : forall params native_overwrite native_accum steps final products,
  tpu_mxu_bf16_conformance params native_overwrite native_accum ->
  tpu_mxu_chain params native_overwrite native_accum steps final ->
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
    {| mma_left := lhs; mma_right := rhs; mma_accumulator := tpu_fp32_pos_zero |} first).
  { apply Hov; [exact Hguard | split; [reflexivity | exact Hfirst]]. }
  assert (Hmchain : mma_chain bf16_mma_normal_spec params tpu_fp32_pos_zero ((lhs, rhs) :: rest) final).
  { econstructor; [exact Henv | eapply tpu_accum_chain_to_mma_chain; eassumption]. }
  pose proof (mma_chain_error bf16_mma_normal_spec params tpu_fp32_pos_zero ((lhs, rhs) :: rest)
    final products 0 Hmchain Hprod tpu_fp32_pos_zero_units) as [final_units [Hfin Hbound]].
  replace (mma_scale (mma_seed_scale bf16_mma_normal_spec) 0) with 0 in Hbound
    by (rewrite mma_scale_mul; ring).
  rewrite Z.abs_0, !Z.add_0_l in Hbound.
  exists final_units. split; [exact Hfin | exact Hbound].
Qed.

(** ** 4. Helper for Peeled Tile Completeness & Disjointness *)

Definition tpu_peel_ok (dim step : nat) : Prop :=
  (forall s l, In (s, l) (tpu_peel_tiles dim step) -> (1 <= l <= step /\ s + l <= dim)%nat) /\
  (forall x, (x < dim)%nat -> exists s l, In (s, l) (tpu_peel_tiles dim step) /\ (s <= x < s + l)%nat) /\
  (forall i1 i2 x, i1 <> i2 ->
     (i1 < length (tpu_peel_tiles dim step))%nat ->
     (i2 < length (tpu_peel_tiles dim step))%nat ->
     let '(s1, l1) := nth i1 (tpu_peel_tiles dim step) (0%nat, 0%nat) in
     let '(s2, l2) := nth i2 (tpu_peel_tiles dim step) (0%nat, 0%nat) in
     ~ (s1 <= x < s1 + l1 /\ s2 <= x < s2 + l2)%nat).

Local Lemma tpu_peel_ok_proven : forall dim step,
  (0 < step)%nat -> tpu_peel_ok dim step.
Proof.
  intros dim step Hstep.
  split; [|split].
  - intros s0 l0 Hin. apply tpu_peel_tiles_valid; assumption.
  - intros x Hx. apply tpu_peel_tiles_complete; assumption.
  - intros i1 i2 x Hneq H1 H2. apply tpu_peel_tiles_disjoint; assumption.
Qed.

Local Lemma tpu_mxu_tile_pos : forall gen, (0 < tpu_mxu_tile_nat gen)%nat.
Proof. destruct gen; cbn; lia. Qed.

Local Lemma tpu_target_gen_v5e : forall target gen,
  selection_architecture (selected_identity target) = "tpu_v5e"%string ->
  tpu_target_gen target = Some gen ->
  gen = TpuV5e.
Proof.
  intros target gen Harch Hgen.
  unfold tpu_target_gen in Hgen. rewrite Harch in Hgen. cbn in Hgen. congruence.
Qed.

Local Lemma tpu_target_gen_v6e : forall target gen,
  selection_architecture (selected_identity target) = "tpu_v6e"%string ->
  tpu_target_gen target = Some gen ->
  gen = TpuV6e.
Proof.
  intros target gen Harch Hgen.
  unfold tpu_target_gen in Hgen. rewrite Harch in Hgen. cbn in Hgen. congruence.
Qed.

(** ** 5. BF16 GEMM Origin-Matched Refinement (tpu_v5e@v0 & tpu_v6e@v0) *)

Theorem tpu_bf16_gemm_emit_refined_at :
  forall (params : mma_envelope_parameters)
         (native_overwrite : list Z -> list Z -> Z -> Prop)
         (native_accum : mma_dot -> Z -> Prop)
         target cfg code,
    tk_kind cfg = TpuKindBf16Gemm ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    tpu_mxu_bf16_conformance params native_overwrite native_accum ->
    (exists gen,
       tpu_target_gen target = Some gen /\
       tpu_peel_ok (tk_m cfg) (tpu_mxu_tile_nat gen) /\
       tpu_peel_ok (tk_n cfg) (tpu_mxu_tile_nat gen) /\
       tpu_peel_ok (tk_k cfg) (tpu_mxu_tile_nat gen) /\
       exists st',
         tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init
           (tpu_kernel_dma_ops gen cfg) = Some st' /\
         tpu_dma_inv (tpu_vmem_bytes_limit gen) st' /\
         (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg /\ 0 < tk_k cfg)%nat /\
    (forall dim k_active a b,
       (k_active <= dim)%nat ->
       tpu_padded_mxu_dot dim k_active a b = tpu_exact_dot k_active a b) /\
    (forall steps final products,
       tpu_mxu_chain params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances params)
             (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products)).
Proof.
  intros params native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (tpu_mosaic_emit_dma_lifecycle_sound target cfg code Hemit) as [gen [Hgen Hdma]].
  apply print_tpu_mosaic_kernel_some_valid in Hemit.
  apply tpu_kernel_config_validb_parts in Hemit as [gen' [Hgen' [_ [Hdims _]]]].
  assert (gen' = gen) by congruence; subst gen'.
  unfold tpu_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[Hm Hn] Hk].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  split.
  - exists gen.
    split; [exact Hgen|].
    split; [apply tpu_peel_ok_proven, tpu_mxu_tile_pos|].
    split; [apply tpu_peel_ok_proven, tpu_mxu_tile_pos|].
    split; [apply tpu_peel_ok_proven, tpu_mxu_tile_pos|].
    exact Hdma.
  - split; [repeat split; assumption|].
    split; [intros dim k_active a b Hle; apply tpu_zero_padded_mxu_dot_eq; exact Hle|].
    intros steps final products Hch Hprod.
    eapply tpu_mxu_chain_error_at; eassumption.
Qed.

Theorem tpu_v5e_bf16_gemm_emit_refined :
  forall native_overwrite native_accum target cfg code,
    selection_architecture (selected_identity target) = "tpu_v5e"%string ->
    tk_kind cfg = TpuKindBf16Gemm ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    tpu_mxu_bf16_conformance tpu_v5e_bf16_mxu_params native_overwrite native_accum ->
    (exists st',
       tpu_dma_run tpu_v5e_vmem_bytes tpu_dma_init
         (tpu_kernel_dma_ops TpuV5e cfg) = Some st' /\
       tpu_dma_inv tpu_v5e_vmem_bytes st' /\
       (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg /\ 0 < tk_k cfg)%nat /\
    tpu_peel_ok (tk_m cfg) 128%nat /\
    tpu_peel_ok (tk_n cfg) 128%nat /\
    tpu_peel_ok (tk_k cfg) 128%nat /\
    (forall dim k_active a b,
       (k_active <= dim)%nat ->
       tpu_padded_mxu_dot dim k_active a b = tpu_exact_dot k_active a b) /\
    (forall steps final products,
       tpu_mxu_chain tpu_v5e_bf16_mxu_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances tpu_v5e_bf16_mxu_params)
             (mma_denominator tpu_v5e_bf16_mxu_params) (mma_flush_noise tpu_v5e_bf16_mxu_params)
             (mma_abs_sum products)).
Proof.
  intros native_overwrite native_accum target cfg code Harch Hkind Hemit Hconf.
  pose proof (tpu_bf16_gemm_emit_refined_at tpu_v5e_bf16_mxu_params
                native_overwrite native_accum target cfg code Hkind Hemit Hconf)
    as [[gen [Hgen [Hpm [Hpn [Hpk Hdma]]]]] [Hdims [Hpad Hmma]]].
  pose proof (tpu_target_gen_v5e target gen Harch Hgen) as ->.
  cbn [tpu_mxu_tile_nat tpu_vmem_bytes_limit] in *.
  split; [exact Hdma|].
  split; [exact Hdims|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  split; [exact Hpk|].
  split; [exact Hpad|].
  exact Hmma.
Qed.

Theorem tpu_v6e_bf16_gemm_emit_refined :
  forall native_overwrite native_accum target cfg code,
    selection_architecture (selected_identity target) = "tpu_v6e"%string ->
    tk_kind cfg = TpuKindBf16Gemm ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    tpu_mxu_bf16_conformance tpu_v6e_bf16_mxu_params native_overwrite native_accum ->
    (exists st',
       tpu_dma_run tpu_v6e_vmem_bytes tpu_dma_init
         (tpu_kernel_dma_ops TpuV6e cfg) = Some st' /\
       tpu_dma_inv tpu_v6e_vmem_bytes st' /\
       (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg /\ 0 < tk_k cfg)%nat /\
    tpu_peel_ok (tk_m cfg) 256%nat /\
    tpu_peel_ok (tk_n cfg) 256%nat /\
    tpu_peel_ok (tk_k cfg) 256%nat /\
    (forall dim k_active a b,
       (k_active <= dim)%nat ->
       tpu_padded_mxu_dot dim k_active a b = tpu_exact_dot k_active a b) /\
    (forall steps final products,
       tpu_mxu_chain tpu_v6e_bf16_mxu_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances tpu_v6e_bf16_mxu_params)
             (mma_denominator tpu_v6e_bf16_mxu_params) (mma_flush_noise tpu_v6e_bf16_mxu_params)
             (mma_abs_sum products)).
Proof.
  intros native_overwrite native_accum target cfg code Harch Hkind Hemit Hconf.
  pose proof (tpu_bf16_gemm_emit_refined_at tpu_v6e_bf16_mxu_params
                native_overwrite native_accum target cfg code Hkind Hemit Hconf)
    as [[gen [Hgen [Hpm [Hpn [Hpk Hdma]]]]] [Hdims [Hpad Hmma]]].
  pose proof (tpu_target_gen_v6e target gen Harch Hgen) as ->.
  cbn [tpu_mxu_tile_nat tpu_vmem_bytes_limit] in *.
  split; [exact Hdma|].
  split; [exact Hdims|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  split; [exact Hpk|].
  split; [exact Hpad|].
  exact Hmma.
Qed.

(** ** 6. RMSNorm Origin-Matched Refinement (with [rsqrt] VPU Domain Discharge) *)

Theorem tpu_rmsnorm_emit_refined_at :
  forall (vpu_params : tpu_vpu_profile_params) target cfg code,
    tk_kind cfg = TpuKindRmsnorm ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    (exists gen,
       tpu_target_gen target = Some gen /\
       tpu_peel_ok (tk_m cfg) (tpu_mxu_tile_nat gen) /\
       exists st',
         tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init
           (tpu_kernel_dma_ops gen cfg) = Some st' /\
         tpu_dma_inv (tpu_vmem_bytes_limit gen) st' /\
         (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg)%nat /\
    0 < tk_eps_num cfg /\ 0 < tk_eps_den cfg /\
    (forall scale B eps_scaled xs ideal hw,
       0 < scale ->
       0 <= B ->
       0 < eps_scaled ->
       xs <> [] ->
       let env := vpu_params TpuVpuRsqrt in
       0 < tpu_lo_den env ->
       0 < tpu_hi_den env ->
       tpu_lo_num env * (scale * scale) <= eps_scaled * tpu_lo_den env ->
       (B * B + eps_scaled) * tpu_hi_den env <= tpu_hi_num env * (scale * scale) ->
       Forall (fun x => Z.abs x <= B) xs ->
       let n := Z.of_nat (length xs) in
       tpu_vpu_conformance vpu_params TpuVpuRsqrt (n * (scale * scale)) ideal hw ->
       let denom_num := tpu_sum_squares xs + n * eps_scaled in
       tpu_in_domain_q env denom_num (n * (scale * scale)) /\
       0 < tpu_rel_err_den env /\
       Z.abs (hw denom_num - ideal denom_num) * tpu_rel_err_den env <=
         tpu_rel_err_num env * Z.abs (ideal denom_num)).
Proof.
  intros vpu_params target cfg code Hkind Hemit.
  pose proof (tpu_mosaic_emit_dma_lifecycle_sound target cfg code Hemit) as [gen [Hgen Hdma]].
  apply print_tpu_mosaic_kernel_some_valid in Hemit.
  apply tpu_kernel_config_validb_parts in Hemit as [gen' [Hgen' [_ [Hdims _]]]].
  assert (gen' = gen) by congruence; subst gen'.
  unfold tpu_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[[Hm Hn] Hen] Hed] _].
  apply Nat.ltb_lt in Hm, Hn.
  apply Z.ltb_lt in Hen, Hed.
  split.
  - exists gen.
    split; [exact Hgen|].
    split; [apply tpu_peel_ok_proven, tpu_mxu_tile_pos|].
    exact Hdma.
  - split; [split; assumption|].
    split; [exact Hen|].
    split; [exact Hed|].
    intros scale B eps_scaled xs ideal hw Hsc HB Heps Hne env Hlo_d Hhi_d Hlo Hhi Hall n Hconf denom_num.
    assert (Hdom : tpu_in_domain_q env denom_num (n * (scale * scale))).
    { subst env n denom_num. eapply tpu_rmsnorm_denom_in_rsqrt_domain; eassumption. }
    destruct (Hconf denom_num Hdom) as [Hden Herr].
    split; [exact Hdom | split; [exact Hden | exact Herr]].
Qed.

Theorem tpu_v5e_rmsnorm_emit_refined :
  forall target cfg code,
    selection_architecture (selected_identity target) = "tpu_v5e"%string ->
    tk_kind cfg = TpuKindRmsnorm ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    (exists st',
       tpu_dma_run tpu_v5e_vmem_bytes tpu_dma_init
         (tpu_kernel_dma_ops TpuV5e cfg) = Some st' /\
       tpu_dma_inv tpu_v5e_vmem_bytes st' /\
       (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg)%nat /\
    0 < tk_eps_num cfg /\ 0 < tk_eps_den cfg /\
    tpu_peel_ok (tk_m cfg) 128%nat /\
    (forall scale B eps_scaled xs ideal hw,
       0 < scale ->
       0 <= B ->
       0 < eps_scaled ->
       xs <> [] ->
       scale * scale <= eps_scaled * 1000000 ->
       B * B + eps_scaled <= 1000000 * (scale * scale) ->
       Forall (fun x => Z.abs x <= B) xs ->
       let n := Z.of_nat (length xs) in
       tpu_vpu_conformance tpu_vpu_params TpuVpuRsqrt (n * (scale * scale)) ideal hw ->
       let denom_num := tpu_sum_squares xs + n * eps_scaled in
       tpu_in_domain_q (tpu_vpu_params TpuVpuRsqrt) denom_num (n * (scale * scale)) /\
       Z.abs (hw denom_num - ideal denom_num) * 1024 <= 1 * Z.abs (ideal denom_num)).
Proof.
  intros target cfg code Harch Hkind Hemit.
  pose proof (tpu_rmsnorm_emit_refined_at tpu_vpu_params target cfg code Hkind Hemit)
    as [[gen [Hgen [Hpm Hdma]]] [[Hm Hn] [Hen [Hed Hrsqrt]]]].
  pose proof (tpu_target_gen_v5e target gen Harch Hgen) as ->.
  cbn [tpu_mxu_tile_nat tpu_vmem_bytes_limit] in Hpm, Hdma.
  split; [exact Hdma|].
  split; [split; assumption|].
  split; [exact Hen|].
  split; [exact Hed|].
  split; [exact Hpm|].
  intros scale B eps_scaled xs ideal hw Hsc HB Heps Hne Hlo Hhi Hall n Hconf denom_num.
  destruct (Hrsqrt scale B eps_scaled xs ideal hw Hsc HB Heps Hne
              ltac:(cbn [tpu_vpu_params tpu_lo_den]; lia)
              ltac:(cbn [tpu_vpu_params tpu_hi_den]; lia)
              ltac:(cbn [tpu_vpu_params tpu_lo_num tpu_lo_den]; rewrite Z.mul_1_l; exact Hlo)
              ltac:(cbn [tpu_vpu_params tpu_hi_num tpu_hi_den]; rewrite Z.mul_1_r; exact Hhi)
              Hall Hconf) as [Hdom [_ Herr]].
  split; [exact Hdom | exact Herr].
Qed.

Theorem tpu_v6e_rmsnorm_emit_refined :
  forall target cfg code,
    selection_architecture (selected_identity target) = "tpu_v6e"%string ->
    tk_kind cfg = TpuKindRmsnorm ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    (exists st',
       tpu_dma_run tpu_v6e_vmem_bytes tpu_dma_init
         (tpu_kernel_dma_ops TpuV6e cfg) = Some st' /\
       tpu_dma_inv tpu_v6e_vmem_bytes st' /\
       (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg)%nat /\
    0 < tk_eps_num cfg /\ 0 < tk_eps_den cfg /\
    tpu_peel_ok (tk_m cfg) 256%nat /\
    (forall scale B eps_scaled xs ideal hw,
       0 < scale ->
       0 <= B ->
       0 < eps_scaled ->
       xs <> [] ->
       scale * scale <= eps_scaled * 1000000 ->
       B * B + eps_scaled <= 1000000 * (scale * scale) ->
       Forall (fun x => Z.abs x <= B) xs ->
       let n := Z.of_nat (length xs) in
       tpu_vpu_conformance tpu_v6e_vpu_params TpuVpuRsqrt (n * (scale * scale)) ideal hw ->
       let denom_num := tpu_sum_squares xs + n * eps_scaled in
       tpu_in_domain_q (tpu_v6e_vpu_params TpuVpuRsqrt) denom_num (n * (scale * scale)) /\
       Z.abs (hw denom_num - ideal denom_num) * 1024 <= 1 * Z.abs (ideal denom_num)).
Proof.
  intros target cfg code Harch Hkind Hemit.
  pose proof (tpu_rmsnorm_emit_refined_at tpu_v6e_vpu_params target cfg code Hkind Hemit)
    as [[gen [Hgen [Hpm Hdma]]] [[Hm Hn] [Hen [Hed Hrsqrt]]]].
  pose proof (tpu_target_gen_v6e target gen Harch Hgen) as ->.
  cbn [tpu_mxu_tile_nat tpu_vmem_bytes_limit] in Hpm, Hdma.
  split; [exact Hdma|].
  split; [split; assumption|].
  split; [exact Hen|].
  split; [exact Hed|].
  split; [exact Hpm|].
  intros scale B eps_scaled xs ideal hw Hsc HB Heps Hne Hlo Hhi Hall n Hconf denom_num.
  destruct (Hrsqrt scale B eps_scaled xs ideal hw Hsc HB Heps Hne
              ltac:(cbn [tpu_v6e_vpu_params tpu_vpu_params tpu_lo_den]; lia)
              ltac:(cbn [tpu_v6e_vpu_params tpu_vpu_params tpu_hi_den]; lia)
              ltac:(cbn [tpu_v6e_vpu_params tpu_vpu_params tpu_lo_num tpu_lo_den]; rewrite Z.mul_1_l; exact Hlo)
              ltac:(cbn [tpu_v6e_vpu_params tpu_vpu_params tpu_hi_num tpu_hi_den]; rewrite Z.mul_1_r; exact Hhi)
              Hall Hconf) as [Hdom [_ Herr]].
  split; [exact Hdom | exact Herr].
Qed.

(** ** 7. Online Softmax Origin-Matched Refinement (Zero-Premise [reciprocal] Discharge) *)

Theorem tpu_online_softmax_emit_refined_at :
  forall (vpu_params : tpu_vpu_profile_params) target cfg code,
    tk_kind cfg = TpuKindOnlineSoftmax ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    (exists gen,
       tpu_target_gen target = Some gen /\
       tpu_peel_ok (tk_m cfg) (tpu_mxu_tile_nat gen) /\
       tpu_peel_ok (tk_n cfg) (tpu_mxu_tile_nat gen) /\
       exists st',
         tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init
           (tpu_kernel_dma_ops gen cfg) = Some st' /\
         tpu_dma_inv (tpu_vmem_bytes_limit gen) st' /\
         (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg)%nat /\
    (forall scale terms ideal hw,
       0 < scale ->
       let env := vpu_params TpuVpuRecip in
       0 < tpu_lo_den env ->
       0 < tpu_hi_den env ->
       tpu_lo_num env <= tpu_lo_den env ->
       Z.of_nat (length terms) * tpu_hi_den env <= tpu_hi_num env ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       tpu_vpu_conformance vpu_params TpuVpuRecip scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       tpu_in_domain_q env row_sum scale /\
       0 < tpu_rel_err_den env /\
       Z.abs (hw row_sum - ideal row_sum) * tpu_rel_err_den env <=
         tpu_rel_err_num env * Z.abs (ideal row_sum)).
Proof.
  intros vpu_params target cfg code Hkind Hemit.
  pose proof (tpu_mosaic_emit_dma_lifecycle_sound target cfg code Hemit) as [gen [Hgen Hdma]].
  apply print_tpu_mosaic_kernel_some_valid in Hemit.
  apply tpu_kernel_config_validb_parts in Hemit as [gen' [Hgen' [_ [Hdims _]]]].
  assert (gen' = gen) by congruence; subst gen'.
  unfold tpu_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  rewrite Bool.andb_true_iff in Hdims. destruct Hdims as [Hm Hn].
  apply Nat.ltb_lt in Hm, Hn.
  split.
  - exists gen.
    split; [exact Hgen|].
    split; [apply tpu_peel_ok_proven, tpu_mxu_tile_pos|].
    split; [apply tpu_peel_ok_proven, tpu_mxu_tile_pos|].
    exact Hdma.
  - split; [split; assumption|].
    intros scale terms ideal hw Hsc env Hlo_d Hhi_d Hlo Hhi Hall Hex Hconf row_sum.
    assert (Hdom : tpu_in_domain_q env row_sum scale).
    { subst env row_sum. apply tpu_softmax_sum_in_reciprocal_domain; assumption. }
    destruct (Hconf row_sum Hdom) as [Hden Herr].
    split; [exact Hdom | split; [exact Hden | exact Herr]].
Qed.

Theorem tpu_v5e_online_softmax_emit_refined :
  forall target cfg code,
    selection_architecture (selected_identity target) = "tpu_v5e"%string ->
    tk_kind cfg = TpuKindOnlineSoftmax ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    (exists st',
       tpu_dma_run tpu_v5e_vmem_bytes tpu_dma_init
         (tpu_kernel_dma_ops TpuV5e cfg) = Some st' /\
       tpu_dma_inv tpu_v5e_vmem_bytes st' /\
       (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg)%nat /\
    tpu_peel_ok (tk_m cfg) 128%nat /\
    tpu_peel_ok (tk_n cfg) 128%nat /\
    (forall scale terms ideal hw,
       0 < scale ->
       Z.of_nat (length terms) <= 1000000 ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       tpu_vpu_conformance tpu_vpu_params TpuVpuRecip scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       tpu_in_domain_q (tpu_vpu_params TpuVpuRecip) row_sum scale /\
       Z.abs (hw row_sum - ideal row_sum) * 1024 <= 1 * Z.abs (ideal row_sum)).
Proof.
  intros target cfg code Harch Hkind Hemit.
  pose proof (tpu_online_softmax_emit_refined_at tpu_vpu_params target cfg code Hkind Hemit)
    as [[gen [Hgen [Hpm [Hpn Hdma]]]] [[Hm Hn] Hrec]].
  pose proof (tpu_target_gen_v5e target gen Harch Hgen) as ->.
  cbn [tpu_mxu_tile_nat tpu_vmem_bytes_limit] in Hpm, Hpn, Hdma.
  split; [exact Hdma|].
  split; [split; assumption|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  intros scale terms ideal hw Hsc Hlen Hall Hex Hconf row_sum.
  destruct (Hrec scale terms ideal hw Hsc ltac:(cbn; lia) ltac:(cbn; lia)
              ltac:(cbn; lia) ltac:(cbn; lia) Hall Hex Hconf) as [Hdom [_ Herr]].
  split; [exact Hdom | exact Herr].
Qed.

Theorem tpu_v6e_online_softmax_emit_refined :
  forall target cfg code,
    selection_architecture (selected_identity target) = "tpu_v6e"%string ->
    tk_kind cfg = TpuKindOnlineSoftmax ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    (exists st',
       tpu_dma_run tpu_v6e_vmem_bytes tpu_dma_init
         (tpu_kernel_dma_ops TpuV6e cfg) = Some st' /\
       tpu_dma_inv tpu_v6e_vmem_bytes st' /\
       (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg)%nat /\
    tpu_peel_ok (tk_m cfg) 256%nat /\
    tpu_peel_ok (tk_n cfg) 256%nat /\
    (forall scale terms ideal hw,
       0 < scale ->
       Z.of_nat (length terms) <= 1000000 ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       tpu_vpu_conformance tpu_v6e_vpu_params TpuVpuRecip scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       tpu_in_domain_q (tpu_v6e_vpu_params TpuVpuRecip) row_sum scale /\
       Z.abs (hw row_sum - ideal row_sum) * 1024 <= 1 * Z.abs (ideal row_sum)).
Proof.
  intros target cfg code Harch Hkind Hemit.
  pose proof (tpu_online_softmax_emit_refined_at tpu_v6e_vpu_params target cfg code Hkind Hemit)
    as [[gen [Hgen [Hpm [Hpn Hdma]]]] [[Hm Hn] Hrec]].
  pose proof (tpu_target_gen_v6e target gen Harch Hgen) as ->.
  cbn [tpu_mxu_tile_nat tpu_vmem_bytes_limit] in Hpm, Hpn, Hdma.
  split; [exact Hdma|].
  split; [split; assumption|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  intros scale terms ideal hw Hsc Hlen Hall Hex Hconf row_sum.
  destruct (Hrec scale terms ideal hw Hsc ltac:(cbn; lia) ltac:(cbn; lia)
              ltac:(cbn; lia) ltac:(cbn; lia) Hall Hex Hconf) as [Hdom [_ Herr]].
  split; [exact Hdom | exact Herr].
Qed.

(** ** 8. Fused Online SDPA (FlashAttention-2) Origin-Matched Refinement *)

Theorem tpu_fused_online_sdpa_emit_refined_at :
  forall (params : mma_envelope_parameters)
         (vpu_params : tpu_vpu_profile_params)
         (native_overwrite : list Z -> list Z -> Z -> Prop)
         (native_accum : mma_dot -> Z -> Prop)
         target cfg code,
    tk_kind cfg = TpuKindFusedOnlineSdpa ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    tpu_mxu_bf16_conformance params native_overwrite native_accum ->
    (exists gen,
       tpu_target_gen target = Some gen /\
       (tk_k cfg <= tpu_mxu_tile_nat gen)%nat /\
       tpu_peel_ok (tk_m cfg) (tpu_mxu_tile_nat gen) /\
       tpu_peel_ok (tk_n cfg) (tpu_mxu_tile_nat gen) /\
       exists st',
         tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init
           (tpu_kernel_dma_ops gen cfg) = Some st' /\
         tpu_dma_inv (tpu_vmem_bytes_limit gen) st' /\
         (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg /\ 0 < tk_k cfg)%nat /\
    0 < tk_scale_num cfg /\ 0 < tk_scale_den cfg /\
    (forall p, tpu_xlu_transpose_idx (tpu_xlu_transpose_idx p) = p) /\
    (forall dim k_active a b,
       (k_active <= dim)%nat ->
       tpu_padded_mxu_dot dim k_active a b = tpu_exact_dot k_active a b) /\
    (forall steps final products,
       tpu_mxu_chain params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances params)
             (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products)) /\
    (forall scale terms ideal hw,
       0 < scale ->
       let env := vpu_params TpuVpuRecip in
       0 < tpu_lo_den env ->
       0 < tpu_hi_den env ->
       tpu_lo_num env <= tpu_lo_den env ->
       Z.of_nat (length terms) * tpu_hi_den env <= tpu_hi_num env ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       tpu_vpu_conformance vpu_params TpuVpuRecip scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       tpu_in_domain_q env row_sum scale /\
       0 < tpu_rel_err_den env /\
       Z.abs (hw row_sum - ideal row_sum) * tpu_rel_err_den env <=
         tpu_rel_err_num env * Z.abs (ideal row_sum)).
Proof.
  intros params vpu_params native_overwrite native_accum target cfg code Hkind Hemit Hconf.
  pose proof (tpu_mosaic_emit_dma_lifecycle_sound target cfg code Hemit) as [gen [Hgen Hdma]].
  apply print_tpu_mosaic_kernel_some_valid in Hemit.
  apply tpu_kernel_config_validb_parts in Hemit as [gen' [Hgen' [_ [Hdims _]]]].
  assert (gen' = gen) by congruence; subst gen'.
  unfold tpu_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  repeat rewrite Bool.andb_true_iff in Hdims.
  destruct Hdims as [[[[[Hm Hn] Hk] Hkle] Hsn] Hsd].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  apply Nat.leb_le in Hkle.
  apply Z.ltb_lt in Hsn, Hsd.
  split.
  - exists gen.
    split; [exact Hgen|].
    split; [exact Hkle|].
    split; [apply tpu_peel_ok_proven, tpu_mxu_tile_pos|].
    split; [apply tpu_peel_ok_proven, tpu_mxu_tile_pos|].
    exact Hdma.
  - split; [repeat split; assumption|].
    split; [exact Hsn|].
    split; [exact Hsd|].
    split; [exact tpu_xlu_transpose_idx_involution|].
    split; [intros dim k_active a b Hle; apply tpu_zero_padded_mxu_dot_eq; exact Hle|].
    split; [intros steps final products Hch Hprod; eapply tpu_mxu_chain_error_at; eassumption|].
    intros scale terms ideal hw Hsc env Hlo_d Hhi_d Hlo Hhi Hall Hex Hvpu row_sum.
    assert (Hdom : tpu_in_domain_q env row_sum scale).
    { subst env row_sum. apply tpu_softmax_sum_in_reciprocal_domain; assumption. }
    destruct (Hvpu row_sum Hdom) as [Hden Herr].
    split; [exact Hdom | split; [exact Hden | exact Herr]].
Qed.

Theorem tpu_v5e_fused_online_sdpa_emit_refined :
  forall native_overwrite native_accum target cfg code,
    selection_architecture (selected_identity target) = "tpu_v5e"%string ->
    tk_kind cfg = TpuKindFusedOnlineSdpa ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    tpu_mxu_bf16_conformance tpu_v5e_bf16_mxu_params native_overwrite native_accum ->
    (exists st',
       tpu_dma_run tpu_v5e_vmem_bytes tpu_dma_init
         (tpu_kernel_dma_ops TpuV5e cfg) = Some st' /\
       tpu_dma_inv tpu_v5e_vmem_bytes st' /\
       (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg /\ 0 < tk_k cfg /\ tk_k cfg <= 128)%nat /\
    0 < tk_scale_num cfg /\ 0 < tk_scale_den cfg /\
    tpu_peel_ok (tk_m cfg) 128%nat /\
    tpu_peel_ok (tk_n cfg) 128%nat /\
    (forall p, tpu_xlu_transpose_idx (tpu_xlu_transpose_idx p) = p) /\
    (forall dim k_active a b,
       (k_active <= dim)%nat ->
       tpu_padded_mxu_dot dim k_active a b = tpu_exact_dot k_active a b) /\
    (forall steps final products,
       tpu_mxu_chain tpu_v5e_bf16_mxu_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances tpu_v5e_bf16_mxu_params)
             (mma_denominator tpu_v5e_bf16_mxu_params) (mma_flush_noise tpu_v5e_bf16_mxu_params)
             (mma_abs_sum products)) /\
    (forall scale terms ideal hw,
       0 < scale ->
       Z.of_nat (length terms) <= 1000000 ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       tpu_vpu_conformance tpu_vpu_params TpuVpuRecip scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       tpu_in_domain_q (tpu_vpu_params TpuVpuRecip) row_sum scale /\
       Z.abs (hw row_sum - ideal row_sum) * 1024 <= 1 * Z.abs (ideal row_sum)).
Proof.
  intros native_overwrite native_accum target cfg code Harch Hkind Hemit Hconf.
  pose proof (tpu_fused_online_sdpa_emit_refined_at tpu_v5e_bf16_mxu_params tpu_vpu_params
                native_overwrite native_accum target cfg code Hkind Hemit Hconf)
    as [[gen [Hgen [Hkle [Hpm [Hpn Hdma]]]]] [[Hm [Hn Hk]] [Hsn [Hsd [Hxlu [Hpad [Hmma Hrec]]]]]]].
  pose proof (tpu_target_gen_v5e target gen Harch Hgen) as ->.
  cbn [tpu_mxu_tile_nat tpu_vmem_bytes_limit] in Hkle, Hpm, Hpn, Hdma.
  split; [exact Hdma|].
  split; [repeat split; assumption|].
  split; [exact Hsn|].
  split; [exact Hsd|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  split; [exact Hxlu|].
  split; [exact Hpad|].
  split; [exact Hmma|].
  intros scale terms ideal hw Hsc Hlen Hall Hex Hvpu row_sum.
  destruct (Hrec scale terms ideal hw Hsc ltac:(cbn; lia) ltac:(cbn; lia)
              ltac:(cbn; lia) ltac:(cbn; lia) Hall Hex Hvpu) as [Hdom [_ Herr]].
  split; [exact Hdom | exact Herr].
Qed.

Theorem tpu_v6e_fused_online_sdpa_emit_refined :
  forall native_overwrite native_accum target cfg code,
    selection_architecture (selected_identity target) = "tpu_v6e"%string ->
    tk_kind cfg = TpuKindFusedOnlineSdpa ->
    print_tpu_mosaic_kernel target cfg = Some code ->
    tpu_mxu_bf16_conformance tpu_v6e_bf16_mxu_params native_overwrite native_accum ->
    (exists st',
       tpu_dma_run tpu_v6e_vmem_bytes tpu_dma_init
         (tpu_kernel_dma_ops TpuV6e cfg) = Some st' /\
       tpu_dma_inv tpu_v6e_vmem_bytes st' /\
       (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle)) /\
    (0 < tk_m cfg /\ 0 < tk_n cfg /\ 0 < tk_k cfg /\ tk_k cfg <= 256)%nat /\
    0 < tk_scale_num cfg /\ 0 < tk_scale_den cfg /\
    tpu_peel_ok (tk_m cfg) 256%nat /\
    tpu_peel_ok (tk_n cfg) 256%nat /\
    (forall p, tpu_xlu_transpose_idx (tpu_xlu_transpose_idx p) = p) /\
    (forall dim k_active a b,
       (k_active <= dim)%nat ->
       tpu_padded_mxu_dot dim k_active a b = tpu_exact_dot k_active a b) /\
    (forall steps final products,
       tpu_mxu_chain tpu_v6e_bf16_mxu_params native_overwrite native_accum steps final ->
       mma_chain_products bf16_mma_normal_spec steps = Some products ->
       exists final_units,
         floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
         Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units - mma_sum products) <=
           accumulation_error_budget (length steps * mma_rounding_allowances tpu_v6e_bf16_mxu_params)
             (mma_denominator tpu_v6e_bf16_mxu_params) (mma_flush_noise tpu_v6e_bf16_mxu_params)
             (mma_abs_sum products)) /\
    (forall scale terms ideal hw,
       0 < scale ->
       Z.of_nat (length terms) <= 1000000 ->
       Forall (fun t => 0 <= t <= scale) terms ->
       Exists (fun t => t = scale) terms ->
       tpu_vpu_conformance tpu_v6e_vpu_params TpuVpuRecip scale ideal hw ->
       let row_sum := fold_right Z.add 0 terms in
       tpu_in_domain_q (tpu_v6e_vpu_params TpuVpuRecip) row_sum scale /\
       Z.abs (hw row_sum - ideal row_sum) * 1024 <= 1 * Z.abs (ideal row_sum)).
Proof.
  intros native_overwrite native_accum target cfg code Harch Hkind Hemit Hconf.
  pose proof (tpu_fused_online_sdpa_emit_refined_at tpu_v6e_bf16_mxu_params tpu_v6e_vpu_params
                native_overwrite native_accum target cfg code Hkind Hemit Hconf)
    as [[gen [Hgen [Hkle [Hpm [Hpn Hdma]]]]] [[Hm [Hn Hk]] [Hsn [Hsd [Hxlu [Hpad [Hmma Hrec]]]]]]].
  pose proof (tpu_target_gen_v6e target gen Harch Hgen) as ->.
  cbn [tpu_mxu_tile_nat tpu_vmem_bytes_limit] in Hkle, Hpm, Hpn, Hdma.
  split; [exact Hdma|].
  split; [repeat split; assumption|].
  split; [exact Hsn|].
  split; [exact Hsd|].
  split; [exact Hpm|].
  split; [exact Hpn|].
  split; [exact Hxlu|].
  split; [exact Hpad|].
  split; [exact Hmma|].
  intros scale terms ideal hw Hsc Hlen Hall Hex Hvpu row_sum.
  destruct (Hrec scale terms ideal hw Hsc ltac:(cbn; lia) ltac:(cbn; lia)
              ltac:(cbn; lia) ltac:(cbn; lia) Hall Hex Hvpu) as [Hdom [_ Herr]].
  split; [exact Hdom | exact Herr].
Qed.
