(** * Derived theory for Hopper FP16 [wgmma.mma_async] numerical envelopes

    Pure integer (zero-axiom) derived proofs for
    [Kcert.Spec.target.WgmmaFp16Numerics]:
    - Guard and scale checks ([wgmma_fp16_zero_operand],
      [wgmma_fp16_product_scale_exact], [h100_wgmma_fp16_native_checked]);
    - Sequential tile budget laws (zero, nonnegativity, monotonicity, chunking);
    - Chained native FP16 WGMMA error bounds ([wgmma_fp16_chain_error],
      [h100_wgmma_fp16_chain_error]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaEnvelope WgmmaFp16Numerics.
Import ListNotations.
Open Scope Z_scope.

(** ** Guard, scale, and single-instruction conformance checks *)

Theorem wgmma_fp16_zero_operand : wgmma_fp16_operandb 0 = true.
Proof. reflexivity. Qed.

Lemma wgmma_fp16_product_scale_exact :
  wgmma_fp16_product_scale = 2^(149 - 24 - 24).
Proof. reflexivity. Qed.

Theorem h100_wgmma_fp16_native_checked : forall native input actual,
  h100_wgmma_fp16_conformance native ->
  mma_guardb wgmma_fp16_spec h100_wgmma_fp16_parameters input = true ->
  native input actual ->
  mma_output_check wgmma_fp16_spec h100_wgmma_fp16_parameters input actual = true.
Proof.
  intros native input actual Hc Hg Hn.
  exact (conforming_mma_result_checked wgmma_fp16_spec h100_wgmma_fp16_parameters
    native input actual Hc Hg Hn).
Qed.

(** ** Sequential tile budget laws *)

Theorem wgmma_fp16_tile_budget_zero : forall parameters norm,
  wgmma_fp16_tile_budget 0%nat parameters norm = 0.
Proof. intros parameters norm. reflexivity. Qed.

Theorem wgmma_fp16_tile_budget_nonnegative : forall steps parameters norm,
  0 <= norm ->
  0 <= wgmma_fp16_tile_budget steps parameters norm.
Proof.
  intros steps parameters norm Hnorm.
  unfold wgmma_fp16_tile_budget.
  apply accumulation_error_nonnegative;
    [apply mma_denominator_positive | apply mma_flush_noise_nonnegative | exact Hnorm].
Qed.

Theorem wgmma_fp16_tile_budget_monotone : forall steps parameters first second,
  first <= second ->
  wgmma_fp16_tile_budget steps parameters first <=
  wgmma_fp16_tile_budget steps parameters second.
Proof.
  intros steps parameters first second Hle.
  unfold wgmma_fp16_tile_budget.
  apply accumulation_error_budget_monotone;
    [apply mma_denominator_positive | exact Hle].
Qed.

Theorem wgmma_fp16_tile_budget_chunks : forall first second parameters norm,
  wgmma_fp16_tile_budget (first + second)%nat parameters norm =
  wgmma_fp16_tile_budget first parameters norm +
  wgmma_fp16_tile_budget second parameters
    (norm + wgmma_fp16_tile_budget first parameters norm).
Proof.
  intros first second parameters norm.
  unfold wgmma_fp16_tile_budget.
  rewrite Nat.mul_add_distr_r.
  apply accumulation_error_budget_chunks.
Qed.

(** ** Chained native FP16 WGMMA instructions *)

Inductive wgmma_fp16_native_chain (parameters : mma_envelope_parameters)
    (native : mma_dot -> Z -> Prop) : Z -> list (list Z * list Z) -> Z -> Prop :=
| WgmmaFp16ChainDone : forall seed,
    wgmma_fp16_native_chain parameters native seed [] seed
| WgmmaFp16ChainStep : forall seed lhs rhs middle rest final,
    mma_guardb wgmma_fp16_spec parameters
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := seed |} = true ->
    native {| mma_left := lhs; mma_right := rhs; mma_accumulator := seed |} middle ->
    wgmma_fp16_native_chain parameters native middle rest final ->
    wgmma_fp16_native_chain parameters native seed ((lhs, rhs) :: rest) final.

Lemma wgmma_fp16_native_chain_envelopes : forall parameters native seed steps final,
  wgmma_fp16_numerical_conformance parameters native ->
  wgmma_fp16_native_chain parameters native seed steps final ->
  mma_chain wgmma_fp16_spec parameters seed steps final.
Proof.
  intros parameters native seed steps final Conforming Chain.
  induction Chain; [constructor | econstructor; [eapply Conforming; eassumption | exact IHChain]].
Qed.

Theorem wgmma_fp16_chain_error : forall parameters native seed steps final products seed_units,
  wgmma_fp16_numerical_conformance parameters native ->
  wgmma_fp16_native_chain parameters native seed steps final ->
  mma_chain_products wgmma_fp16_spec steps = Some products ->
  floating_finite_units Binary32 seed = Some seed_units ->
  exists final_units,
    floating_finite_units Binary32 final = Some final_units /\
    Z.abs (final_units - (seed_units + mma_sum products)) <=
      wgmma_fp16_tile_budget (length steps) parameters
        (Z.abs seed_units + mma_abs_sum products).
Proof.
  intros parameters native seed steps final products seed_units Conforming Chain Products Seed.
  pose proof (mma_chain_error wgmma_fp16_spec parameters seed steps final products seed_units
    (wgmma_fp16_native_chain_envelopes parameters native seed steps final Conforming Chain)
    Products Seed) as [final_units [Final Bound]].
  exists final_units. split; [exact Final | exact Bound].
Qed.

Theorem h100_wgmma_fp16_chain_error : forall native seed steps final products seed_units,
  h100_wgmma_fp16_conformance native ->
  wgmma_fp16_native_chain h100_wgmma_fp16_parameters native seed steps final ->
  mma_chain_products wgmma_fp16_spec steps = Some products ->
  floating_finite_units Binary32 seed = Some seed_units ->
  exists final_units,
    floating_finite_units Binary32 final = Some final_units /\
    Z.abs (final_units - (seed_units + mma_sum products)) <=
      wgmma_fp16_tile_budget (length steps) h100_wgmma_fp16_parameters
        (Z.abs seed_units + mma_abs_sum products).
Proof.
  intros native. exact (wgmma_fp16_chain_error h100_wgmma_fp16_parameters native).
Qed.
