(** * Derived Soundness & Forward-Compatibility Proofs for Trainium2 (NeuronCore-v3).

    All theorems in this module are derived without axioms or admitted proofs
    (100% [Closed under the global context]):
    - [trn1_valid_lifecycle_valid_on_trn2]: every valid [trn1@v0] (NCv2, 192 KiB/part)
      SBUF/PSUM lifecycle trace is provably valid on [trn2@v0] (NCv3, 224 KiB/part).
    - [trn2_lnc2_partition_complete_and_disjoint]: [LNC=2] core 0 and core 1 write
      disjoint HBM output slices covering [[0, M)] completely.
    - [trn2_fp8_double_row_split_dot_eq] & [trn2_fp8_mma_chain_error]: splitting
      a [K_p <= 256] [double_row] dot into two [<= 128] systolic halves preserves
      exact real dot product and composes multi-step FP8 MMA error over
      [Kcert.Spec.target.MmaFp8Numerics].
    - [trn2_ncv3_lifts_ncv2_restrictions]: [TrnScalar] [TrnOpTensorCopy] and
      [TrnTensor] bit-exact [TrnOpTranspose true] are legal on [TrnNCv3] while
      remaining rejected on [TrnNCv2].
    - Negative controls: [lnc_cores = 3], [K_p = 257] for [double_row],
      [TrnPerfNone], and [LNC=1] [core_barrier] are rejected. *)

From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaEnvelope MmaFp8Numerics
  TrnScratchpad TrnTileLifecycle TrnTensorEngine Trn2Extensions.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Forward Compatibility: Every Valid trn1 Lifecycle Trace is Valid on trn2 *)

Lemma trn_port_legalb_ncv2_to_ncv3 : forall eng op,
  trn_port_legalb TrnNCv2 eng op = true ->
  trn_port_legalb TrnNCv3 eng op = true.
Proof.
  intros eng op H.
  destruct eng, op; cbn in *; try exact H; try discriminate.
  destruct bit_exact; cbn in *; reflexivity.
Qed.

Lemma trn_sbuf_rect_validb_mono : forall b1 b2 r,
  b1 <= b2 ->
  trn_sbuf_rect_validb b1 r = true ->
  trn_sbuf_rect_validb b2 r = true.
Proof.
  intros b1 b2 r Hle Hval.
  unfold trn_sbuf_rect_validb in *.
  repeat rewrite Bool.andb_true_iff in *.
  repeat rewrite Z.leb_le in *.
  repeat rewrite Z.ltb_lt in *.
  lia.
Qed.

Lemma trn_lifecycle_stepb_ncv2_to_ncv3 : forall b1 b2 st op st',
  b1 <= b2 ->
  trn_lifecycle_stepb TrnNCv2 b1 st op = Some st' ->
  trn_lifecycle_stepb TrnNCv3 b2 st op = Some st'.
Proof.
  intros b1 b2 st op st' Hle Hstep.
  destruct op as [id r zeroed | id | id | b | b | b eng pop]; cbn in *.
  - destruct (trn_sbuf_rect_validb b1 r) eqn:Hr;
    destruct (sbuf_id_liveb id (tls_sbuf_live st)) eqn:Hid;
    destruct (sbuf_disjoint_allb r (tls_sbuf_live st)) eqn:Hdisj;
    cbn in Hstep; try discriminate.
    rewrite (trn_sbuf_rect_validb_mono b1 b2 r Hle Hr).
    cbn. exact Hstep.
  - exact Hstep.
  - exact Hstep.
  - exact Hstep.
  - exact Hstep.
  - destruct (trn_psum_bank_validb b) eqn:Hb;
    destruct (trn_op_reads_psumb pop) eqn:Hr;
    destruct (trn_port_legalb TrnNCv2 eng pop) eqn:Hp;
    cbn in Hstep; try discriminate.
    rewrite (trn_port_legalb_ncv2_to_ncv3 eng pop Hp).
    cbn. exact Hstep.
Qed.

Lemma trn_lifecycle_run_ncv2_to_ncv3 : forall b1 b2 ops st st',
  b1 <= b2 ->
  trn_lifecycle_run TrnNCv2 b1 st ops = Some st' ->
  trn_lifecycle_run TrnNCv3 b2 st ops = Some st'.
Proof.
  intros b1 b2 ops.
  induction ops as [|op rest IH]; intros st st' Hle Hrun; cbn in *.
  - exact Hrun.
  - destruct (trn_lifecycle_stepb TrnNCv2 b1 st op) as [st1|] eqn:Hstep; [|discriminate].
    rewrite (trn_lifecycle_stepb_ncv2_to_ncv3 b1 b2 st op st1 Hle Hstep).
    apply IH; assumption.
Qed.

Theorem trn1_valid_lifecycle_valid_on_trn2 : forall ops,
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init ops = true ->
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init ops = true.
Proof.
  intros ops Hchk.
  unfold trn_lifecycle_checkb in *.
  destruct (trn_lifecycle_run TrnNCv2 196608 trn_lifecycle_init ops) as [st'|] eqn:Hrun; [|discriminate].
  rewrite (trn_lifecycle_run_ncv2_to_ncv3 196608 229376 ops trn_lifecycle_init st' ltac:(lia) Hrun).
  exact Hchk.
Qed.

(** ** 2. LNC=2 Dual-Core SPMD Partition Completeness & Disjointness *)

Definition trn2_lnc2_core0 : trn2_lnc_config := {| lnc_cores := 2; lnc_core_id := 0 |}.
Definition trn2_lnc2_core1 : trn2_lnc_config := {| lnc_cores := 2; lnc_core_id := 1 |}.

Theorem trn2_lnc2_partition_complete_and_disjoint : forall m,
  0 <= m ->
  let s0 := trn2_lnc_slice_start trn2_lnc2_core0 m in
  let l0 := trn2_lnc_slice_len trn2_lnc2_core0 m in
  let s1 := trn2_lnc_slice_start trn2_lnc2_core1 m in
  let l1 := trn2_lnc_slice_len trn2_lnc2_core1 m in
  trn2_lnc_config_validb trn2_lnc2_core0 = true /\
  trn2_lnc_config_validb trn2_lnc2_core1 = true /\
  s0 = 0 /\ 0 <= l0 /\ s1 = s0 + l0 /\ 0 <= l1 /\ s1 + l1 = m /\
  (forall i, ~ (s0 <= i < s0 + l0 /\ s1 <= i < s1 + l1)) /\
  (forall i, 0 <= i < m -> (s0 <= i < s0 + l0) \/ (s1 <= i < s1 + l1)).
Proof.
  intros m Hm s0 l0 s1 l1.
  subst s0 l0 s1 l1.
  unfold trn2_lnc_slice_start, trn2_lnc_slice_len, trn2_lnc_config_validb,
         trn2_lnc2_core0, trn2_lnc2_core1; cbn.
  pose proof (Z.div_pos m 2 Hm ltac:(lia)) as Hdiv_lo.
  pose proof (Z.div_le_upper_bound m 2 m ltac:(lia) ltac:(lia)) as Hdiv_hi.
  repeat split; try reflexivity; try lia; intros i ?; lia.
Qed.

Theorem trn2_core_barrier_lnc2_valid :
  trn2_core_barrier_validb {| tcb_lnc_cores := 2; tcb_core_mask := [0; 1] |} = true.
Proof. vm_compute. reflexivity. Qed.

(** ** 3. OCP float8_e4m3fn double_row Split Equivalence & Chained FP8 Error *)

Local Lemma fold_right_Zadd_app : forall l1 l2,
  fold_right Z.add 0 (l1 ++ l2) = fold_right Z.add 0 l1 + fold_right Z.add 0 l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2; cbn; [lia|rewrite IH; lia].
Qed.

Local Lemma seq_shift_map : forall (A : Type) (f : nat -> A) start len,
  map f (seq start len) = map (fun k => f (start + k)%nat) (seq 0 len).
Proof.
  intros A f start len.
  revert start. induction len as [|len IH]; intro start; cbn; [reflexivity|].
  f_equal; [f_equal; lia|].
  rewrite IH.
  replace (seq 1 len) with (map S (seq 0 len)) by (rewrite <- seq_shift; reflexivity).
  rewrite map_map. apply map_ext. intro k. f_equal. lia.
Qed.

Theorem trn2_fp8_double_row_split_bounds : forall kp,
  (kp <= 256)%nat ->
  (trn2_double_row_lo_kp kp <= 128)%nat /\
  (trn2_double_row_hi_kp kp <= 128)%nat /\
  (trn2_double_row_lo_kp kp + trn2_double_row_hi_kp kp = kp)%nat.
Proof.
  intros kp Hkp. unfold trn2_double_row_lo_kp, trn2_double_row_hi_kp. lia.
Qed.

Theorem trn2_fp8_double_row_split_dot_eq : forall kp a_stat b_mov m n,
  trn2_double_row_split_dot kp a_stat b_mov m n =
  trn_systolic_dot kp a_stat b_mov m n.
Proof.
  intros kp a_stat b_mov m n.
  unfold trn2_double_row_split_dot, trn_systolic_dot,
         trn2_double_row_lo_kp, trn2_double_row_hi_kp.
  set (lo := Nat.min kp 128).
  set (hi := (kp - lo)%nat).
  assert (Hsum : kp = (lo + hi)%nat) by (subst lo hi; lia).
  rewrite Hsum.
  rewrite seq_app, map_app, fold_right_Zadd_app.
  f_equal.
  replace (0 + lo)%nat with lo by lia.
  rewrite (seq_shift_map _ (fun k => a_stat k m * b_mov k n) lo hi). reflexivity.
Qed.

(** Multi-step OCP [float8_e4m3fn] [nc_matmul] accumulation chain over [MmaFp8Numerics]. *)
Inductive trn2_fp8_matmul_accum_chain
    (params : mma_envelope_parameters)
    (native_accum : mma_dot -> Z -> Prop)
    : Z -> list (list Z * list Z) -> Z -> Prop :=
| Trn2Fp8AccDone : forall acc,
    trn2_fp8_matmul_accum_chain params native_accum acc [] acc
| Trn2Fp8AccStep : forall acc lhs rhs mid rest final,
    mma_guardb e4m3_mma_spec params
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := acc |} = true ->
    native_accum {| mma_left := lhs; mma_right := rhs; mma_accumulator := acc |} mid ->
    trn2_fp8_matmul_accum_chain params native_accum mid rest final ->
    trn2_fp8_matmul_accum_chain params native_accum acc ((lhs, rhs) :: rest) final.

Inductive trn2_fp8_matmul_chain
    (params : mma_envelope_parameters)
    (native_overwrite : list Z -> list Z -> Z -> Prop)
    (native_accum : mma_dot -> Z -> Prop)
    : list (list Z * list Z) -> Z -> Prop :=
| Trn2Fp8MatmulStart : forall lhs rhs first rest final,
    mma_guardb e4m3_mma_spec params
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := trn_fp32_pos_zero |} = true ->
    native_overwrite lhs rhs first ->
    trn2_fp8_matmul_accum_chain params native_accum first rest final ->
    trn2_fp8_matmul_chain params native_overwrite native_accum ((lhs, rhs) :: rest) final.

Local Lemma decode_mma_dot_same_dim : forall spec p1 p2 input,
  mma_inner_dimension p1 = mma_inner_dimension p2 ->
  decode_mma_dot spec p1 input = decode_mma_dot spec p2 input.
Proof.
  intros spec p1 p2 input Hdim.
  unfold decode_mma_dot. rewrite Hdim. reflexivity.
Qed.

Lemma fp8_mma_output_envelope_to_cap : forall spec params cap input actual,
  mma_inner_dimension params = mma_inner_dimension cap ->
  fp8_mma_output_envelope spec params cap input actual ->
  mma_output_envelope spec cap input actual.
Proof.
  intros spec params cap input actual Hdim [decoded [units [Hdec [Hval [Hun Herr]]]]].
  exists decoded, units.
  rewrite <- (decode_mma_dot_same_dim spec params cap input Hdim).
  split; [exact Hdec|].
  split; [exact Hval|].
  split; [exact Hun|].
  unfold fp8_mma_error in Herr.
  pose proof (Z.le_min_r (mma_error params (Z.max (mma_norm decoded) (fp8_mma_binade spec input)))
                         (mma_error cap (mma_norm decoded))).
  lia.
Qed.

Local Lemma trn2_fp8_pos_zero_units :
  floating_finite_units (mma_acc_format e4m3_mma_spec) trn_fp32_pos_zero = Some 0.
Proof. vm_compute. reflexivity. Qed.

Local Lemma trn2_fp8_accum_chain_to_mma_chain : forall params cap native_accum seed steps final,
  mma_inner_dimension params = mma_inner_dimension cap ->
  fp8_mma_numerical_conformance e4m3_mma_spec params cap native_accum ->
  trn2_fp8_matmul_accum_chain params native_accum seed steps final ->
  mma_chain e4m3_mma_spec cap seed steps final.
Proof.
  intros params cap native_accum seed steps final Hdim Hconf Hch.
  induction Hch as [acc | acc lhs rhs mid rest final Hguard Hstep Hrest IH].
  - constructor.
  - econstructor.
    + eapply fp8_mma_output_envelope_to_cap; [exact Hdim|].
      eapply Hconf; eassumption.
    + exact IH.
Qed.

Theorem trn2_fp8_mma_chain_error : forall params cap native_overwrite native_accum steps final products,
  mma_inner_dimension params = mma_inner_dimension cap ->
  trn2_nc_matmul_fp8_conformance params cap native_overwrite native_accum ->
  trn2_fp8_matmul_chain params native_overwrite native_accum steps final ->
  mma_chain_products e4m3_mma_spec steps = Some products ->
  exists final_units,
    floating_finite_units (mma_acc_format e4m3_mma_spec) final = Some final_units /\
    Z.abs (mma_scale (mma_seed_scale e4m3_mma_spec) final_units - mma_sum products) <=
      accumulation_error_budget (length steps * mma_rounding_allowances cap)
        (mma_denominator cap) (mma_flush_noise cap) (mma_abs_sum products).
Proof.
  intros params cap native_overwrite native_accum steps final products Hdim [Hov Hacc] Hchain Hprod.
  inversion Hchain as [lhs rhs first rest final' Hguard Hfirst Hrest Heq1 Heq2]; subst.
  assert (Henv : mma_output_envelope e4m3_mma_spec cap
    {| mma_left := lhs; mma_right := rhs; mma_accumulator := trn_fp32_pos_zero |} first).
  { eapply fp8_mma_output_envelope_to_cap; [exact Hdim|].
    apply Hov; [exact Hguard | split; [reflexivity | exact Hfirst]]. }
  assert (Hmchain : mma_chain e4m3_mma_spec cap trn_fp32_pos_zero ((lhs, rhs) :: rest) final).
  { econstructor; [exact Henv | eapply trn2_fp8_accum_chain_to_mma_chain; eassumption]. }
  pose proof (mma_chain_error e4m3_mma_spec cap trn_fp32_pos_zero ((lhs, rhs) :: rest)
    final products 0 Hmchain Hprod trn2_fp8_pos_zero_units) as [final_units [Hfin Hbound]].
  replace (mma_scale (mma_seed_scale e4m3_mma_spec) 0) with 0 in Hbound
    by (rewrite mma_scale_mul; ring).
  rewrite Z.abs_0, !Z.add_0_l in Hbound.
  exists final_units. split; [exact Hfin | exact Hbound].
Qed.

(** ** 4. NeuronCore-v3 Lifts NeuronCore-v2 Port Restrictions *)

Theorem trn2_ncv3_lifts_ncv2_restrictions :
  trn_port_legalb TrnNCv2 TrnScalar TrnOpTensorCopy = false /\
  trn_port_legalb TrnNCv3 TrnScalar TrnOpTensorCopy = true /\
  trn_port_legalb TrnNCv2 TrnTensor (TrnOpTranspose true) = false /\
  trn_port_legalb TrnNCv3 TrnTensor (TrnOpTranspose true) = true /\
  trn1_sbuf_partition_bytes < trn2_sbuf_partition_bytes.
Proof.
  vm_compute. repeat split; discriminate || reflexivity.
Qed.

(** ** 5. Negative-Control Theorems *)

Theorem neg_trn2_lnc_cores_3_rejected :
  trn2_lnc_config_validb {| lnc_cores := 3; lnc_core_id := 0 |} = false /\
  trn2_lnc_config_validb {| lnc_cores := 2; lnc_core_id := 2 |} = false /\
  trn2_lnc_config_validb {| lnc_cores := 0; lnc_core_id := 0 |} = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem neg_trn2_fp8_double_row_kp_257_rejected :
  trn2_fp8_double_row_geom_validb
    {| tdr_kp := 257%nat; tdr_mf := 128%nat; tdr_nf := 512%nat; tdr_perf_mode := TrnPerfDoubleRow |} = false /\
  trn2_fp8_double_row_geom_validb
    {| tdr_kp := 256%nat; tdr_mf := 128%nat; tdr_nf := 512%nat; tdr_perf_mode := TrnPerfNone |} = false /\
  trn2_fp8_double_row_geom_validb
    {| tdr_kp := 256%nat; tdr_mf := 128%nat; tdr_nf := 512%nat; tdr_perf_mode := TrnPerfDoubleRow |} = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem neg_trn2_core_barrier_lnc1_rejected :
  trn2_core_barrier_validb {| tcb_lnc_cores := 1; tcb_core_mask := [0] |} = false /\
  trn2_core_barrier_validb {| tcb_lnc_cores := 2; tcb_core_mask := [0] |} = false.
Proof.
  vm_compute. split; reflexivity.
Qed.
