(** * Conditional FP16 [wgmma.mma_async] numerical envelope for Hopper (sm_90a).

    One scalar output of [wgmma.mma_async.sync.aligned.m64nNk16.f32.f16.f16]
    combines sixteen products [A[m][k] * B[k][n]] of IEEE Binary16 operands
    with an FP32 accumulator [D[m][n]].

    Unit lattice:
    - Each finite Binary16 input is an integer multiple of [2^-24].
    - Each exact FP16*FP16 product is an integer multiple of [2^-48].
    - Each finite Binary32 accumulator is an integer multiple of [2^-149].
    - Scaling products by [2^(149 - 24 - 24) = 2^101] places inputs, products,
      and accumulators on the common integer lattice of [2^-149].

    Subnormal operands are excluded from A and B (as in [WgmmaTf32Numerics] and
    [MmaBFloatNumerics]), while subnormal accumulators remain admitted because
    their flush error is covered by the absolute noise term [2^23 * 2^-149 = 2^-126].

    [h100_wgmma_fp16_conformance] is a definition, never an axiom: every
    theorem that relies on hardware conformance takes it as an explicit premise. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaEnvelope.
Import ListNotations.
Open Scope Z_scope.

(** ** Operand guard: finite Binary16 zero or normal *)
Definition wgmma_fp16_not_subnormalb (raw : Z) : bool :=
  match floating_classify Binary16 (floating_unpack Binary16 raw) with
  | FloatingSubnormal => false
  | _ => true
  end.

Definition wgmma_fp16_operandb (raw : Z) : bool :=
  floating_raw_validb Binary16 raw &&
  match floating_classify Binary16 (floating_unpack Binary16 raw) with
  | FloatingZero | FloatingNormal => true
  | _ => false
  end.

Theorem wgmma_fp16_zero_operand : wgmma_fp16_operandb 0 = true.
Proof. reflexivity. Qed.

Definition wgmma_fp16_product_scale : Z := 2^101.
Definition wgmma_fp16_maximum : Z := (2^24 - 1) * 2^(104 + 149).

Lemma wgmma_fp16_product_scale_exact :
  wgmma_fp16_product_scale = 2^(149 - 24 - 24).
Proof. reflexivity. Qed.

(** ** Envelope specification *)
Definition wgmma_fp16_spec : mma_envelope_spec.
Proof.
  refine {| mma_left_format := Binary16;
            mma_right_format := Binary16;
            mma_acc_format := Binary32;
            mma_left_operandb := wgmma_fp16_operandb;
            mma_right_operandb := wgmma_fp16_operandb;
            mma_acc_operandb := floating_raw_validb Binary32;
            mma_seed_scale := 1;
            mma_product_scale := wgmma_fp16_product_scale;
            mma_maximum := wgmma_fp16_maximum |}.
  reflexivity.
Defined.

(** ** H100 parameters and conformance premise
    Sixteen FP16*FP16 products per output (K = 16). Each allowance permits one
    FP32 unit (relative [2^-23]) of the running norm plus one FP32 minimum-normal
    flush term ([2^23] units of [2^-149], i.e. [2^-126]). Twenty allowances cover
    all 16 products, seed alignment, and output rounding with margin. *)
Definition h100_wgmma_fp16_parameters : mma_envelope_parameters.
Proof.
  refine {| mma_inner_dimension := 16%nat;
            mma_denominator := 2^23;
            mma_flush_noise := 2^23;
            mma_rounding_allowances := 20%nat |};
    vm_compute; discriminate || reflexivity.
Defined.

Definition h100_wgmma_fp16_envelope_name : string :=
  "h100-wgmma-f32-f16-m64nNk16-envelope/v0"%string.

Definition h100_wgmma_fp16_instruction : string :=
  "wgmma.mma_async.sync.aligned.m64nNk16.f32.f16.f16"%string.

Definition wgmma_fp16_numerical_conformance (parameters : mma_envelope_parameters)
    (native : mma_dot -> Z -> Prop) : Prop :=
  mma_numerical_conformance wgmma_fp16_spec parameters native.

Definition h100_wgmma_fp16_conformance (native : mma_dot -> Z -> Prop) : Prop :=
  wgmma_fp16_numerical_conformance h100_wgmma_fp16_parameters native.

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

(** ** Sequential tile budget
    A chain of [steps] sequential [wgmma.mma_async] instructions (each with
    [mma_rounding_allowances parameters] allowances) accumulates error within
    [wgmma_fp16_tile_budget steps parameters norm]. *)
Definition wgmma_fp16_tile_budget (steps : nat) (parameters : mma_envelope_parameters) (norm : Z) : Z :=
  accumulation_error_budget (steps * mma_rounding_allowances parameters)%nat
    (mma_denominator parameters) (mma_flush_noise parameters) norm.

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
