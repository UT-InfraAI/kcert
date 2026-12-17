(** * Proved Specialized Tensor Core Emission Certificates
    Certifies [Kcert.Emit.SpecializedTcPrinter] against:
    1. [Int8MmaTiling.int8_mma_guarded_exact_refines] &
       [Int8MmaTiling.int8_wgmma_guarded_exact_refines] (INT8 MMA & Hopper WGMMA);
    2. [MmaSparseAndInt4Theory.int4_mma_chain_no_overflow] &
       [MmaSparseAndInt4Theory.mma_int4_d_lane_bijective] (INT4 MMA);
    3. [MmaSparseAndInt4Theory.mma_sp_exact_dense_dot] &
       [MmaSparseAndInt4Theory.wgmma_sp_exact_dense_dot] (2:4 Structured Sparse);
    4. [Fp64AndAtsTheory.a100_dmma_f64_matrix_sound] &
       [Fp64AndAtsTheory.h100_dmma_f64_matrix_sound] (FP64 DMMA).

    Zero custom axioms; every theorem is [Closed under the global context]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Baseline Capabilities MmaInt8Numerics MmaSparseAndInt4 MmaFp64AndAts.
From Kcert.Spec.profiles.a100_v0 Require Import Capabilities.
From Kcert.Analyses.ordered_gemm Require Import Int8MmaTiling MmaSparseAndInt4Theory.
From Kcert.Analyses.staged Require Import Fp64AndAtsTheory.
From Kcert.Emit Require Import NormalizedPrinter SpecializedTcPrinter.
Open Scope Z_scope.

(** ** 1. INT8 Ampere MMA & Hopper WGMMA certificates *)

Definition int8_mma_emit (target : baseline_target) (entry : string)
    (sa sb : int8_sign) (M N K acc0_bound : Z) : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  print_int8_mma_kernel arch entry sa sb M N K acc0_bound.

Definition int8_wgmma_emit (target : baseline_target) (entry : string)
    (sa sb : int8_sign) (M N K acc0_bound : Z) : option string :=
  let caps := baseline_capabilities (selected_contract target) in
  let arch := capability_architecture caps in
  print_int8_wgmma_kernel caps arch entry sa sb M N K acc0_bound.

Theorem int8_mma_emit_proved_sound :
  forall arch entry sa sb M N K acc0_bound text A B C,
    print_int8_mma_kernel arch entry sa sb M N K acc0_bound = Some text ->
    (forall row col, 0 <= row < M -> 0 <= col < N -> Z.abs (C row col) <= acc0_bound) ->
    (arch = "sm_80"%string \/ arch = "sm_90a"%string) /\
    int8_mma_tile_guard_ok sa sb M N K acc0_bound = true /\
    forall row col,
      0 <= row < M -> 0 <= col < N ->
      in_s32_range (int8_gemm_ref_Z sa sb K A B C row col) /\
      int8_mma_gemm_tile_exec_s32 sa sb K A B C row col =
      int8_gemm_ref_Z sa sb K A B C row col.
Proof.
  intros arch entry sa sb M N K acc0_bound text A B C Hem HC.
  unfold print_int8_mma_kernel in Hem.
  destruct (int8_mma_params_okb arch entry sa sb M N K acc0_bound) eqn:Hok; [|discriminate].
  unfold int8_mma_params_okb, tc_arch_supportedb in Hok.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !String.eqb_eq in Hok.
  destruct Hok as [[[[[[Harch _] Hguard] _] _] _] _].
  split; [exact Harch|split; [exact Hguard|]].
  exact (int8_mma_guarded_exact_refines sa sb M N K acc0_bound A B C Hguard HC).
Qed.

Theorem int8_wgmma_emit_proved_sound :
  forall caps arch entry sa sb M N K acc0_bound text A B C,
    print_int8_wgmma_kernel caps arch entry sa sb M N K acc0_bound = Some text ->
    (forall row col, 0 <= row < M -> 0 <= col < N -> Z.abs (C row col) <= acc0_bound) ->
    arch = "sm_90a"%string /\
    capability_wgmma caps = true /\
    int8_wgmma_tile_guard_ok sa sb 16 M N K acc0_bound = true /\
    forall row col,
      0 <= row < M -> 0 <= col < N ->
      in_s32_range (int8_gemm_ref_Z sa sb K A B C row col) /\
      int8_wgmma_gemm_tile_exec_s32 sa sb 16 K A B C row col =
      int8_gemm_ref_Z sa sb K A B C row col.
Proof.
  intros caps arch entry sa sb M N K acc0_bound text A B C Hem HC.
  unfold print_int8_wgmma_kernel in Hem.
  destruct (int8_wgmma_params_okb caps arch entry sa sb M N K acc0_bound) eqn:Hok; [|discriminate].
  unfold int8_wgmma_params_okb, capability_selectedb in Hok.
  rewrite !Bool.andb_true_iff, !String.eqb_eq in Hok.
  destruct Hok as [[[[[[[Harch [Hwg _]] _] Hguard] _] _] _] _].
  split; [exact Harch | split; [exact Hwg | split; [exact Hguard|]]].
  exact (int8_wgmma_guarded_exact_refines sa sb 16 M N K acc0_bound A B C Hguard HC).
Qed.

Theorem int8_wgmma_emit_refused_on_a100 :
  forall arch entry sa sb M N K acc0_bound,
    print_int8_wgmma_kernel a100_target_capabilities arch entry sa sb M N K acc0_bound = None.
Proof.
  intros arch entry sa sb M N K acc0_bound.
  unfold print_int8_wgmma_kernel, int8_wgmma_params_okb, capability_selectedb.
  cbn [capability_wgmma a100_target_capabilities].
  rewrite Bool.andb_false_r. reflexivity.
Qed.

(** ** 2. INT4 Ampere MMA certificate *)

Definition int4_mma_emit (target : baseline_target) (entry : string)
    (sa sb : int4_sign) (k_tiles : nat) (acc0_bound : Z) : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  print_int4_mma_kernel arch entry sa sb k_tiles acc0_bound.

Theorem int4_mma_emit_proved_sound :
  forall arch entry sa sb k_tiles acc0_bound text A B C,
    print_int4_mma_kernel arch entry sa sb k_tiles acc0_bound = Some text ->
    (forall row col, 0 <= row < 16 -> 0 <= col < 8 -> Z.abs (C row col) <= acc0_bound) ->
    (arch = "sm_80"%string \/ arch = "sm_90a"%string) /\
    forall lane reg,
      0 <= lane < 32 -> 0 <= reg < 4 ->
      let '(row, col) := mma_int4_d_lane lane reg in
      0 <= row < 16 /\ 0 <= col < 8 /\
      mma_int4_chain_s32 sa sb A B C k_tiles lane reg =
      C row col + int4_dot_range_Z sa sb 0 (64 * k_tiles)%nat (A row) (fun j => B j col).
Proof.
  intros arch entry sa sb k_tiles acc0_bound text A B C Hem HC.
  unfold print_int4_mma_kernel in Hem.
  destruct (int4_mma_params_okb arch entry sa sb k_tiles acc0_bound) eqn:Hok; [|discriminate].
  unfold int4_mma_params_okb, tc_arch_supportedb in Hok.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !String.eqb_eq, Nat.ltb_lt, !Z.leb_le in Hok.
  destruct Hok as [[[[Harch _] _] _] Hhead].
  split; [exact Harch|].
  intros lane reg Hlane Hreg.
  pose proof (proj1 mma_int4_d_lane_bijective lane reg Hlane Hreg) as Hbij.
  destruct (mma_int4_d_lane lane reg) as [row col] eqn:Ed.
  destruct Hbij as [Hrow [Hcol _]].
  split; [exact Hrow | split; [exact Hcol|]].
  assert (Hbound : Z.abs (C row col) + Z.of_nat (64 * k_tiles) * int4_max_prod sa sb <= s32_max).
  { pose proof (HC row col Hrow Hcol). rewrite Nat2Z.inj_mul. change (Z.of_nat 64) with 64. lia. }
  pose proof (int4_mma_chain_no_overflow sa sb A B C k_tiles lane reg Hlane Hreg) as Hno.
  rewrite Ed in Hno.
  exact (Hno Hbound).
Qed.

(** ** 3. 2:4 Structured Sparse MMA certificate *)

Definition sparse_mma_emit (target : baseline_target) (entry : string)
    (ordered_meta : bool) : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  print_sparse_mma_kernel arch entry ordered_meta.

Theorem sparse_mma_emit_proved_sound :
  forall {V : Type} (v0 : V) (vadd vmul : V -> V -> V)
         arch entry ordered_meta text
         (A B C : Z -> Z -> V) (compA : Z -> Z -> V * V) (metaA : Z -> Z -> Z * Z),
    print_sparse_mma_kernel arch entry ordered_meta = Some text ->
    (forall x, vadd v0 x = x) ->
    (forall x, vadd x v0 = x) ->
    (forall x y z, vadd (vadd x y) z = vadd x (vadd y z)) ->
    (forall y, vmul v0 y = v0) ->
    (arch = "sm_80"%string \/ arch = "sm_90a"%string) /\
    (ordered_meta = true -> arch = "sm_90a"%string) /\
    forall lane reg,
      let '(row, col) := mma_sp_d_lane lane reg in
      (forall g, 0 <= g < 8 ->
        let '(i0, i1) := metaA row g in
        group_is_2_4_sparse v0 (fun j => A row (4 * g + j)) i0 i1 /\
        compA row g = compress_2_4_group (fun j => A row (4 * g + j)) i0 i1) ->
      mma_sp_m16n8k32_step v0 vadd vmul compA metaA B C lane reg =
      vadd (C row col) (dense_dot_k v0 vadd vmul 32%nat (A row) (fun k => B k col)).
Proof.
  intros V v0 vadd vmul arch entry ordered_meta text A B C compA metaA
    Hem H0l H0r Hassoc Hmul0.
  unfold print_sparse_mma_kernel in Hem.
  destruct (sparse_mma_params_okb arch entry ordered_meta) eqn:Hok; [|discriminate].
  unfold sparse_mma_params_okb, tc_arch_supportedb in Hok.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !String.eqb_eq in Hok.
  destruct Hok as [[Harch _] Hord].
  split; [exact Harch|].
  split.
  - intros ->. apply String.eqb_eq; exact Hord.
  - intros lane reg.
    exact (mma_sp_exact_dense_dot v0 vadd vmul H0l H0r Hassoc Hmul0 A B C compA metaA lane reg).
Qed.

Theorem sparse_ordered_meta_refused_on_a100 : forall entry,
  print_sparse_mma_kernel "sm_80"%string entry true = None.
Proof.
  intro entry. unfold print_sparse_mma_kernel, sparse_mma_params_okb.
  rewrite Bool.andb_false_r. reflexivity.
Qed.

(** ** 4. FP64 DMMA ([mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64]) certificate *)

Definition fp64_dmma_emit (target : baseline_target) (entry : string)
    (k_tiles : nat) : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  print_fp64_dmma_kernel arch entry k_tiles.

(** Chained [k_tiles] FP64 DMMA matrix-level reference ([K = 4 * k_tiles]). *)
Fixpoint dmma_f64_matrix_chain (ops : f64_scalar_ops) (A B C : Z -> Z -> Z)
    (k_tiles : nat) (row col : Z) : Z :=
  match k_tiles with
  | O => C row col
  | S t =>
      dmma_f64_matrix_dot4 ops
        (fun r k => A r (4 * Z.of_nat t + k))
        (fun k c => B (4 * Z.of_nat t + k) c)
        (dmma_f64_matrix_chain ops A B C t)
        row col
  end.

(** Chained [k_tiles] hardware device execution matching the emitted [scf.for] loop. *)
Fixpoint dmma_f64_dev_chain (dev : dmma_f64_device) (A B C : Z -> Z -> Z)
    (k_tiles : nat) (lane reg : Z) : option Z :=
  match k_tiles with
  | O => Some (dmma_f64_load_c C lane reg)
  | S t =>
      dev (dmma_f64_load_a (fun r k => A r (4 * Z.of_nat t + k)))
          (dmma_f64_load_b (fun k c => B (4 * Z.of_nat t + k) c))
          (fun l r => match dmma_f64_dev_chain dev A B C t l r with Some v => v | None => 0 end)
          lane reg
  end.

Lemma dmma_f64_matrix_chain_valid : forall ops A B C k_tiles,
  (forall a b c, f64_raw_valid a -> f64_raw_valid b -> f64_raw_valid c ->
     f64_raw_valid (f64_fma ops a b c)) ->
  (forall r k, 0 <= r < 8 -> 0 <= k < 4 * Z.of_nat k_tiles -> f64_raw_valid (A r k)) ->
  (forall k c, 0 <= k < 4 * Z.of_nat k_tiles -> 0 <= c < 8 -> f64_raw_valid (B k c)) ->
  (forall r c, 0 <= r < 8 -> 0 <= c < 8 -> f64_raw_valid (C r c)) ->
  forall row col, 0 <= row < 8 -> 0 <= col < 8 ->
    f64_raw_valid (dmma_f64_matrix_chain ops A B C k_tiles row col).
Proof.
  intros ops A B C k_tiles Hfma.
  induction k_tiles as [|t IH]; intros HA HB HC row col Hr Hc; cbn [dmma_f64_matrix_chain].
  - apply HC; assumption.
  - unfold dmma_f64_matrix_dot4.
    repeat apply Hfma;
      try (apply HA; lia);
      try (apply HB; lia).
    apply IH; [intros; apply HA; lia | intros; apply HB; lia | exact HC | exact Hr | exact Hc].
Qed.

Lemma dmma_f64_dev_chain_sound : forall ops dev A B C k_tiles,
  dmma_f64_conformance ops dev ->
  (forall a b c, f64_raw_valid a -> f64_raw_valid b -> f64_raw_valid c ->
     f64_raw_valid (f64_fma ops a b c)) ->
  (forall r k, 0 <= r < 8 -> 0 <= k < 4 * Z.of_nat k_tiles -> f64_raw_valid (A r k)) ->
  (forall k c, 0 <= k < 4 * Z.of_nat k_tiles -> 0 <= c < 8 -> f64_raw_valid (B k c)) ->
  (forall r c, 0 <= r < 8 -> 0 <= c < 8 -> f64_raw_valid (C r c)) ->
  forall row col, 0 <= row < 8 -> 0 <= col < 8 ->
    let '(lane, reg) := dmma_f64_d_inv row col in
    dmma_f64_dev_chain dev A B C k_tiles lane reg =
    Some (dmma_f64_matrix_chain ops A B C k_tiles row col).
Proof.
  intros ops dev A B C k_tiles Hconf Hfma.
  induction k_tiles as [|t IH]; intros HA HB HC row col Hrow Hcol.
  - cbn [dmma_f64_dev_chain dmma_f64_matrix_chain].
    destruct dmma_f64_d_lane_bijective as [_ Hd_inv].
    specialize (Hd_inv row col Hrow Hcol).
    destruct (dmma_f64_d_inv row col) as [lane reg].
    destruct Hd_inv as (_ & _ & Hback).
    unfold dmma_f64_load_c. rewrite Hback. reflexivity.
  - assert (HAt : forall r k, 0 <= r < 8 -> 0 <= k < 4 * Z.of_nat t -> f64_raw_valid (A r k))
      by (intros; apply HA; lia).
    assert (HBt : forall k c, 0 <= k < 4 * Z.of_nat t -> 0 <= c < 8 -> f64_raw_valid (B k c))
      by (intros; apply HB; lia).
    assert (HIH : forall r c, 0 <= r < 8 -> 0 <= c < 8 ->
              let '(l, rg) := dmma_f64_d_inv r c in
              dmma_f64_dev_chain dev A B C t l rg = Some (dmma_f64_matrix_chain ops A B C t r c))
      by (intros r c Hr Hc; exact (IH HAt HBt HC r c Hr Hc)).
    assert (Hprev_eq : forall l rg, 0 <= l < 32 -> 0 <= rg < 2 ->
              (match dmma_f64_dev_chain dev A B C t l rg with Some v => v | None => 0 end) =
              dmma_f64_load_c (dmma_f64_matrix_chain ops A B C t) l rg).
    { intros l rg Hl Hrg.
      destruct dmma_f64_d_lane_bijective as [Hd_fwd _].
      specialize (Hd_fwd l rg Hl Hrg).
      unfold dmma_f64_load_c.
      destruct (dmma_f64_d_lane l rg) as [r c] eqn:Elane.
      destruct Hd_fwd as (Hr & Hc & Hinv).
      specialize (HIH r c Hr Hc). rewrite Hinv in HIH. rewrite HIH. reflexivity. }
    cbn [dmma_f64_dev_chain dmma_f64_matrix_chain].
    destruct dmma_f64_a_lane_bijective as [Ha_fwd _].
    destruct dmma_f64_b_lane_bijective as [Hb_fwd _].
    destruct dmma_f64_d_lane_bijective as [Hd_fwd Hd_inv].
    specialize (Hd_inv row col Hrow Hcol).
    destruct (dmma_f64_d_inv row col) as [lane reg] eqn:Edinv.
    destruct Hd_inv as (Hl & Hrg & Hback).
    rewrite Hconf; [| | |exact Hl|exact Hrg].
    + f_equal.
      unfold dmma_f64_step. rewrite Hprev_eq by assumption.
      pose proof (dmma_f64_step_matrix_exact ops
                    (fun r k => A r (4 * Z.of_nat t + k))
                    (fun k c => B (4 * Z.of_nat t + k) c)
                    (dmma_f64_matrix_chain ops A B C t) lane reg Hl Hrg) as Hstep.
      unfold dmma_f64_step in Hstep. rewrite Hback in Hstep.
      rewrite Hback. exact Hstep.
    + intros l Hl'. unfold dmma_f64_load_a, dmma_f64_load_b.
      specialize (Ha_fwd l Hl'); specialize (Hb_fwd l Hl').
      destruct (dmma_f64_a_lane l) as [ra ka]; destruct Ha_fwd as (Hra & Hka & _).
      destruct (dmma_f64_b_lane l) as [kb cb]; destruct Hb_fwd as (Hkb & Hcb & _).
      split; [apply HA; lia | apply HB; lia].
    + intros l r Hl' Hr'. rewrite Hprev_eq by assumption.
      unfold dmma_f64_load_c.
      specialize (Hd_fwd l r Hl' Hr').
      destruct (dmma_f64_d_lane l r) as [rd cd]; destruct Hd_fwd as (Hrd & Hcd & _).
      apply dmma_f64_matrix_chain_valid; assumption.
Qed.

Theorem fp64_dmma_emit_proved_sound :
  forall arch entry k_tiles text ops dev A B C,
    print_fp64_dmma_kernel arch entry k_tiles = Some text ->
    dmma_f64_conformance ops dev ->
    (forall a b c, f64_raw_valid a -> f64_raw_valid b -> f64_raw_valid c ->
       f64_raw_valid (f64_fma ops a b c)) ->
    (forall r k, 0 <= r < 8 -> 0 <= k < 4 * Z.of_nat k_tiles -> f64_raw_valid (A r k)) ->
    (forall k c, 0 <= k < 4 * Z.of_nat k_tiles -> 0 <= c < 8 -> f64_raw_valid (B k c)) ->
    (forall r c, 0 <= r < 8 -> 0 <= c < 8 -> f64_raw_valid (C r c)) ->
    (arch = "sm_80"%string \/ arch = "sm_90a"%string) /\
    (0 < k_tiles)%nat /\
    forall row col,
      0 <= row < 8 -> 0 <= col < 8 ->
      let '(lane, reg) := dmma_f64_d_inv row col in
      dmma_f64_dev_chain dev A B C k_tiles lane reg =
      Some (dmma_f64_matrix_chain ops A B C k_tiles row col).
Proof.
  intros arch entry k_tiles text ops dev A B C Hem Hconf Hfma HA HB HC.
  unfold print_fp64_dmma_kernel in Hem.
  destruct (fp64_dmma_params_okb arch entry k_tiles) eqn:Hok; [|discriminate].
  unfold fp64_dmma_params_okb, tc_arch_supportedb in Hok.
  rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !String.eqb_eq, Nat.ltb_lt in Hok.
  destruct Hok as [[Harch _] Hkt].
  split; [exact Harch | split; [exact Hkt|]].
  intros row col Hrow Hcol.
  exact (dmma_f64_dev_chain_sound ops dev A B C k_tiles Hconf Hfma HA HB HC row col Hrow Hcol).
Qed.
