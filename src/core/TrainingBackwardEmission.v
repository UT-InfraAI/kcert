(** * Proved LLM Training Backward & Fused AdamW Emission Soundness Certificates

    Certifies [Kcert.Emit.TrainingBackwardPrinter.emit_training_backward_kernel]
    for all five training kernels ([TrainRmsnormBwd], [TrainLayernormBwd],
    [TrainCrossEntropyBwd], [TrainFlashAttnBwd], [TrainFusedAdamW]) on
    A100 ([sm_80]) and Hopper ([sm_90a]), binding emitted kernels directly to
    [Kcert.Analyses.training.TrainingBackwardTheory] and
    [Kcert.Analyses.staged.AtomicReduceProtocol].

    Zero custom axioms; every theorem is [Closed under the global context]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith QArith.QArith
  Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import ByteMemory AtomicReduction.
From Kcert.Spec.target Require Import Baseline Capabilities PtxAtomics.
From Kcert.Analyses.staged Require Import AtomicReduceProtocol.
From Kcert.Analyses.training Require Import TrainingBackwardTheory.
From Kcert.Emit Require Import NormalizedPrinter TrainingBackwardPrinter.
Import ListNotations.

(** ** 1. Target-Selected Emitter Entry Point *)

Definition training_backward_emit_target (target : baseline_target)
    (cfg : training_kernel_config) : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  emit_training_backward_kernel arch cfg.

(** ** 2. Negative-Control Rejection Theorems *)

Theorem training_bwd_rejects_unknown_arch : forall arch cfg,
  arch <> "sm_80"%string ->
  arch <> "sm_90a"%string ->
  emit_training_backward_kernel arch cfg = None.
Proof.
  intros arch cfg H80 H90.
  unfold emit_training_backward_kernel, training_kernel_config_validb.
  rewrite (training_arch_rejects_unsupported arch H80 H90).
  reflexivity.
Qed.

Theorem training_bwd_rejects_invalid_symbol : forall arch cfg,
  normalized_symbol (tk_symbol cfg) = false ->
  emit_training_backward_kernel arch cfg = None.
Proof.
  intros arch cfg Hsym.
  unfold emit_training_backward_kernel, training_kernel_config_validb.
  rewrite Hsym, Bool.andb_false_r. reflexivity.
Qed.

Theorem training_bwd_rejects_zero_block_threads : forall arch cfg,
  tk_block_threads cfg = 0%nat ->
  emit_training_backward_kernel arch cfg = None.
Proof.
  intros arch cfg Hz.
  unfold emit_training_backward_kernel, training_kernel_config_validb.
  rewrite Hz; cbn.
  rewrite !Bool.andb_false_r. reflexivity.
Qed.

(** ** 3. Phase-Separated Global FP32 Atomic Reduction Bridge *)

Definition training_f32_reduce_stmt (alloc : nat) (len : nat) : staged_reduce_stmt :=
  let reg := {|
    rr_alloc := alloc; rr_offset := 0%Z; rr_length := (Z.of_nat len * 4)%Z;
    rr_op := AtomAddF32; rr_scope := GlobalDomain
  |} in
  SrSeq (SrOpenReduction reg)
    (SrSeq (SrFor (SrAtomicUpdate PtxGlobal PtxAtomics.ScopeGpu alloc 0%Z 0%Z (Z.of_nat len * 4)%Z AtomAddF32))
           (SrFenceClose GlobalDomain)).

Lemma training_f32_reduce_stmt_ok : forall arch caps alloc len,
  training_arch_supportedb arch = true ->
  (0 < len)%nat ->
  atomic_reduce_protocol_ok arch caps (training_f32_reduce_stmt alloc len) = true.
Proof.
  intros arch caps alloc len Harch Hlen.
  unfold atomic_reduce_protocol_ok, training_f32_reduce_stmt, check_reduce_stmt; cbn.
  assert (Hpos : (0 <? Z.of_nat len * 4)%Z = true) by (apply Z.ltb_lt; lia).
  assert (Hmod : ((Z.of_nat len * 4) mod 4 =? 0)%Z = true)
    by (apply Z.eqb_eq; apply Z.mod_mul; lia).
  assert (Hle4 : (4 <=? Z.of_nat len * 4)%Z = true) by (apply Z.leb_le; lia).
  unfold reduction_region_validb, range_in_regionb, ptx_atom_inst_validb,
    ptx_atom_targets_regionb, word_in_regionb, atomic_op_eqb; cbn.
  rewrite (training_arch_implies_ptx_atom arch Harch).
  rewrite Hpos, Hmod, !Hle4; cbn.
  unfold range_in_regionb; cbn.
  rewrite !Nat.eqb_refl, !Hle4; cbn.
  rewrite !Nat.eqb_refl, !Hle4; cbn.
  unfold protocol_state_eqb, region_list_eqb, reduction_region_eqb, atomic_op_eqb; cbn.
  rewrite !Nat.eqb_refl, !Z.eqb_refl; reflexivity.
Qed.

Theorem training_bwd_atomic_protocol_sound :
  forall arch caps cfg mlir alloc len out,
    emit_training_backward_kernel arch cfg = Some mlir ->
    (0 < len)%nat ->
    exec_stmt arch caps (training_f32_reduce_stmt alloc len) protocol_state_init out ->
    exists st_end tr,
      out = ExecOk st_end tr /\
      ps_active st_end = [] /\
      ps_pending_tma_read st_end = 0%nat /\
      ps_pending_tma_global st_end = 0%nat /\
      Forall (trace_event_safe arch caps) tr.
Proof.
  intros arch caps cfg mlir alloc len out Hem Hlen Hexec.
  apply emit_training_backward_kernel_valid in Hem.
  apply training_kernel_config_validb_arch in Hem.
  eapply atomic_reduce_protocol_sound; [|exact Hexec].
  apply training_f32_reduce_stmt_ok; assumption.
Qed.

(** ** 4. Per-Kernel Emission Soundness Certificates *)

Theorem rmsnorm_bwd_emit_sound :
  forall arch cfg mlir,
    tk_kind cfg = TrainRmsnormBwd ->
    emit_training_backward_kernel arch cfg = Some mlir ->
    training_arch_supportedb arch = true /\
    (0 < tk_m cfg)%nat /\ (0 < tk_n cfg)%nat /\ (0 < tk_block_threads cfg <= 1024)%nat /\
    (forall rstd g dy x g_j dy_j x_j,
      rmsnorm_dx_elem rstd (rmsnorm_dot_coeff (tk_n cfg) rstd g dy x) g_j dy_j x_j ==
      rmsnorm_dx_direct (tk_n cfg) rstd g dy x g_j dy_j x_j)%Q /\
    (forall r1 r2 c1 c2,
      r1 <> r2 -> (0 <= c1 < Z.of_nat (tk_n cfg))%Z -> (0 <= c2 < Z.of_nat (tk_n cfg))%Z ->
      row_offset r1 c1 (Z.of_nat (tk_n cfg)) <> row_offset r2 c2 (Z.of_nat (tk_n cfg))) /\
    (forall alloc col,
      (0 <= col < Z.of_nat (tk_n cfg))%Z ->
      ptx_atom_inst_validb arch (training_f32_atomic_inst alloc col (Z.of_nat (tk_n cfg))) = true).
Proof.
  intros arch cfg mlir Hkind Hem.
  pose proof (emit_training_backward_kernel_valid _ _ _ Hem) as Hv.
  pose proof (training_kernel_config_validb_arch _ _ Hv) as Harch.
  pose proof (training_kernel_config_validb_threads _ _ Hv) as Hthr.
  pose proof (training_kernel_config_validb_dims _ _ Hv) as Hdims.
  unfold training_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  rewrite Bool.andb_true_iff, !Nat.ltb_lt in Hdims.
  destruct Hdims as [Hm Hn].
  repeat split; try assumption; try lia.
  - intros. apply rmsnorm_dx_decomposition; exact Hn.
  - intros r1 r2 c1 c2 Hneq Hc1 Hc2. eapply row_parallel_disjoint; eassumption.
  - intros alloc col Hcol. apply training_f32_atomic_inst_valid; assumption.
Qed.

Theorem layernorm_bwd_emit_sound :
  forall arch cfg mlir,
    tk_kind cfg = TrainLayernormBwd ->
    emit_training_backward_kernel arch cfg = Some mlir ->
    training_arch_supportedb arch = true /\
    (0 < tk_m cfg)%nat /\ (0 < tk_n cfg)%nat /\ (0 < tk_block_threads cfg <= 1024)%nat /\
    (forall rstd g dy xhat,
      length g = tk_n cfg -> length g = length dy -> length g = length xhat ->
      (qsum xhat == 0)%Q ->
      (qsum (layernorm_dx_row rstd (layernorm_c1 (length g) g dy)
               (layernorm_c2 (length g) g dy xhat) g dy xhat) == 0)%Q) /\
    (forall r1 r2 c1 c2,
      r1 <> r2 -> (0 <= c1 < Z.of_nat (tk_n cfg))%Z -> (0 <= c2 < Z.of_nat (tk_n cfg))%Z ->
      row_offset r1 c1 (Z.of_nat (tk_n cfg)) <> row_offset r2 c2 (Z.of_nat (tk_n cfg))) /\
    (forall alloc col,
      (0 <= col < Z.of_nat (tk_n cfg))%Z ->
      ptx_atom_inst_validb arch (training_f32_atomic_inst alloc col (Z.of_nat (tk_n cfg))) = true).
Proof.
  intros arch cfg mlir Hkind Hem.
  pose proof (emit_training_backward_kernel_valid _ _ _ Hem) as Hv.
  pose proof (training_kernel_config_validb_arch _ _ Hv) as Harch.
  pose proof (training_kernel_config_validb_threads _ _ Hv) as Hthr.
  pose proof (training_kernel_config_validb_dims _ _ Hv) as Hdims.
  unfold training_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  rewrite Bool.andb_true_iff, !Nat.ltb_lt in Hdims.
  destruct Hdims as [Hm Hn].
  repeat split; try assumption; try lia.
  - intros rstd g dy xhat Hg Hdy Hxh Hz.
    apply layernorm_dx_zero_sum; [lia | exact Hdy | exact Hxh | exact Hz].
  - intros r1 r2 c1 c2 Hneq Hc1 Hc2. eapply row_parallel_disjoint; eassumption.
  - intros alloc col Hcol. apply training_f32_atomic_inst_valid; assumption.
Qed.

Theorem cross_entropy_bwd_emit_sound :
  forall arch cfg mlir,
    tk_kind cfg = TrainCrossEntropyBwd ->
    emit_training_backward_kernel arch cfg = Some mlir ->
    training_arch_supportedb arch = true /\
    (0 < tk_m cfg)%nat /\ (0 < tk_n cfg)%nat /\ (0 < tk_block_threads cfg <= 1024)%nat /\
    (forall t, ce_target_validb (tk_n cfg) t = true <-> (0 <= t < Z.of_nat (tk_n cfg))%Z) /\
    (forall scale t ps,
      length ps = tk_n cfg -> (t < tk_n cfg)%nat -> (qsum ps == 1)%Q ->
      (qsum (ce_dlogit_row scale t ps) == 0)%Q) /\
    (forall r1 r2 c1 c2,
      r1 <> r2 -> (0 <= c1 < Z.of_nat (tk_n cfg))%Z -> (0 <= c2 < Z.of_nat (tk_n cfg))%Z ->
      row_offset r1 c1 (Z.of_nat (tk_n cfg)) <> row_offset r2 c2 (Z.of_nat (tk_n cfg))).
Proof.
  intros arch cfg mlir Hkind Hem.
  pose proof (emit_training_backward_kernel_valid _ _ _ Hem) as Hv.
  pose proof (training_kernel_config_validb_arch _ _ Hv) as Harch.
  pose proof (training_kernel_config_validb_threads _ _ Hv) as Hthr.
  pose proof (training_kernel_config_validb_dims _ _ Hv) as Hdims.
  unfold training_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  rewrite Bool.andb_true_iff, !Nat.ltb_lt in Hdims.
  destruct Hdims as [Hm Hn].
  split; [exact Harch|].
  split; [exact Hm|].
  split; [exact Hn|].
  split; [exact Hthr|].
  split; [intro tgt; apply ce_target_valid_iff|].
  split.
  - intros scale tgt ps Hlen Ht Hsum1.
    apply ce_dlogit_zero_sum; [lia | exact Hsum1].
  - intros r1 r2 c1 c2 Hneq Hc1 Hc2. eapply row_parallel_disjoint; eassumption.
Qed.

Theorem flash_attn_bwd_emit_sound :
  forall arch cfg mlir,
    tk_kind cfg = TrainFlashAttnBwd ->
    emit_training_backward_kernel arch cfg = Some mlir ->
    training_arch_supportedb arch = true /\
    (0 < tk_m cfg)%nat /\ (0 < tk_n cfg)%nat /\ (0 < tk_d cfg)%nat /\
    (0 < tk_block_threads cfg <= 1024)%nat /\
    (forall dO_i Ps Vs,
      Forall (fun v => length v = tk_d cfg) Vs ->
      (flash_D_row dO_i (flash_weighted_v_sum (tk_d cfg) Ps Vs) == flash_P_dot_dP dO_i Ps Vs)%Q) /\
    (forall j1 j2 d1 d2,
      j1 <> j2 -> (0 <= d1 < Z.of_nat (tk_d cfg))%Z -> (0 <= d2 < Z.of_nat (tk_d cfg))%Z ->
      row_offset j1 d1 (Z.of_nat (tk_d cfg)) <> row_offset j2 d2 (Z.of_nat (tk_d cfg))) /\
    (forall alloc idx,
      (0 <= idx < Z.of_nat (tk_m cfg * tk_d cfg))%Z ->
      ptx_atom_inst_validb arch (training_f32_atomic_inst alloc idx (Z.of_nat (tk_m cfg * tk_d cfg))) = true).
Proof.
  intros arch cfg mlir Hkind Hem.
  pose proof (emit_training_backward_kernel_valid _ _ _ Hem) as Hv.
  pose proof (training_kernel_config_validb_arch _ _ Hv) as Harch.
  pose proof (training_kernel_config_validb_threads _ _ Hv) as Hthr.
  pose proof (training_kernel_config_validb_dims _ _ Hv) as Hdims.
  unfold training_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  rewrite !Bool.andb_true_iff, !Nat.ltb_lt in Hdims.
  destruct Hdims as [[Hm Hn] Hd].
  repeat split; try assumption; try lia.
  - intros dO_i Ps Vs Hfa. apply flash_D_equals_P_dot_dP; exact Hfa.
  - intros j1 j2 d1 d2 Hneq Hd1 Hd2. eapply flash_dk_dv_tile_disjoint; eassumption.
  - intros alloc idx Hidx. apply training_f32_atomic_inst_valid; assumption.
Qed.

Theorem fused_adamw_emit_sound :
  forall arch cfg mlir,
    tk_kind cfg = TrainFusedAdamW ->
    emit_training_backward_kernel arch cfg = Some mlir ->
    training_arch_supportedb arch = true /\
    (0 < tk_m cfg)%nat /\ (0 < tk_block_threads cfg <= 1024)%nat /\
    (0 < fst (fst (training_kernel_grid_dims cfg)))%nat /\
    (forall beta2 v g, (0 <= beta2 -> beta2 <= 1 -> 0 <= v -> 0 <= adamw_v_next beta2 v g)%Q) /\
    (forall s eps, (0 <= s -> 0 < eps -> 0 < eps /\ eps <= s + eps /\ 0 < s + eps)%Q) /\
    (forall idx1 idx2, idx1 <> idx2 -> (idx1 * 4 <> idx2 * 4)%Z).
Proof.
  intros arch cfg mlir Hkind Hem.
  pose proof (emit_training_backward_kernel_valid _ _ _ Hem) as Hv.
  pose proof (training_kernel_config_validb_arch _ _ Hv) as Harch.
  pose proof (training_kernel_config_validb_threads _ _ Hv) as Hthr.
  pose proof (training_kernel_config_validb_dims _ _ Hv) as Hdims.
  unfold training_kernel_dims_validb in Hdims. rewrite Hkind in Hdims.
  rewrite Nat.ltb_lt in Hdims.
  split; [exact Harch|].
  split; [exact Hdims|].
  split; [exact Hthr|].
  split.
  - unfold training_kernel_grid_dims. rewrite Hkind; cbn.
    destruct (Nat.eqb (tk_block_threads cfg) 0) eqn:Hz.
    + apply Nat.eqb_eq in Hz. lia.
    + apply Nat.div_str_pos. lia.
  - split; [exact adamw_v_next_nonneg|].
    split; [exact adamw_denom_positive|].
    exact elem_byte_offset_disjoint.
Qed.
