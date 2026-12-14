(** * The TF32 [wgmma.mma_async] envelope premise (#578, part of #560).
    One scalar output of [wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32]
    combines eight products [A[m][k]*B[k][n]] and the accumulator [D[m][n]]:
    the same K = 8 dot as one output of [mma.sync] m16n8k8, so the relation
    uses the TF32 instance of [MmaEnvelope] for decoding, scalar output
    bounds, and chain composition.

    The PTX ISA (9.7.17.5.2, "Precision and rounding") documents no bound:
    "Accumulation of the intermediate values is performed with at least
    single precision. The accumulation order, rounding, and handling of
    subnormal inputs are unspecified." Hence:
    - the guard [wgmma_tf32_guardb] adds to [mma_tf32_guardb] that every A
      and B operand is zero or normal: a flushed subnormal operand could lose
      a product as large as [2^2], which no absolute noise term covers. A
      subnormal accumulator, or a subnormal intermediate, is within one
      absolute noise term ([2^-126]) of zero and stays admitted;
    - the documented-derived parameters [wgmma_tf32_documented_parameters]
      assume no order and no rounding mode. They are derived from that
      wording and validated on H100 (#588; 107,176,960 outputs of
      [m64n128k8], 0 violations, worst 10.5% of budget, at most 3 of 20
      allowances; docs/TRUST_BOUNDARY.md, docs/H100_WGMMA_TF32_ENVELOPE.md,
      docs/validation/h100_device_premises/README.md).

    [wgmma_tf32_numerical_conformance params native] is a definition, never
    an axiom: every theorem that uses it takes it as an explicit hypothesis. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
Import ListNotations.
Open Scope Z_scope.

(** ** Guard *)
Definition wgmma_tf32_not_subnormalb := Eval unfold mma_tf32_not_subnormalb in mma_tf32_not_subnormalb.
(** A [wgmma] operand is a finite TF32 word that is zero or normal. *)
Definition wgmma_tf32_operandb raw := mma_tf32_operandb raw && wgmma_tf32_not_subnormalb raw.
Definition wgmma_tf32_operandsb input :=
  forallb wgmma_tf32_operandb (mma_tf32_left input) && forallb wgmma_tf32_operandb (mma_tf32_right input).
Definition wgmma_tf32_guardb parameters input :=
  mma_tf32_guardb parameters input && wgmma_tf32_operandsb input.

Theorem wgmma_tf32_guard_mma : forall parameters input,
  wgmma_tf32_guardb parameters input=true -> mma_tf32_guardb parameters input=true.
Proof. intros parameters input H;unfold wgmma_tf32_guardb in H;apply Bool.andb_true_iff in H;apply H. Qed.
Theorem wgmma_tf32_guard_operands : forall parameters input,
  wgmma_tf32_guardb parameters input=true -> wgmma_tf32_operandsb input=true.
Proof. intros parameters input H;unfold wgmma_tf32_guardb in H;apply Bool.andb_true_iff in H;apply H. Qed.
Theorem wgmma_tf32_guard_split : forall parameters input,
  mma_tf32_guardb parameters input=true -> wgmma_tf32_operandsb input=true -> wgmma_tf32_guardb parameters input=true.
Proof. intros parameters input G O;unfold wgmma_tf32_guardb;rewrite G,O;reflexivity. Qed.
Theorem wgmma_tf32_zero_operand : wgmma_tf32_operandb 0=true.
Proof. reflexivity. Qed.

(** ** Device premise
    Each guarded scalar result is finite and within the envelope of the
    exact ideal of its input. It fixes no accumulation order, internal width,
    rounding or subnormal handling inside the instruction. *)
Definition wgmma_tf32_numerical_conformance parameters (native:mma_tf32_dot->Z->Prop) : Prop :=
  forall input actual,wgmma_tf32_guardb parameters input=true -> native input actual ->
    mma_tf32_output_envelope parameters input actual.
(** The native relation restricted to zero-or-normal operands satisfies the
    [mma.sync] form of the premise, so the chain theory of [Tf32Numerics] and
    analyses/tf32mma applies to it unchanged. *)
Definition wgmma_tf32_restricted (native:mma_tf32_dot->Z->Prop) input actual :=
  native input actual /\ wgmma_tf32_operandsb input=true.
Theorem wgmma_tf32_restricted_conformance : forall parameters native,
  wgmma_tf32_numerical_conformance parameters native ->
  mma_tf32_numerical_conformance parameters (wgmma_tf32_restricted native).
Proof.
  intros parameters native Conforming input actual Guard [Native Operands].
  exact (Conforming input actual (wgmma_tf32_guard_split _ _ Guard Operands) Native).
Qed.

Theorem conforming_wgmma_tf32_result_checked : forall parameters native input actual,
  wgmma_tf32_numerical_conformance parameters native -> wgmma_tf32_guardb parameters input=true ->
  native input actual -> mma_tf32_output_check parameters input actual=true.
Proof.
  intros parameters native input actual Conforming Guard Native.
  apply (conforming_mma_tf32_result_checked parameters (wgmma_tf32_restricted native)).
  - apply wgmma_tf32_restricted_conformance;exact Conforming.
  - exact (wgmma_tf32_guard_mma _ _ Guard).
  - split;[exact Native|exact (wgmma_tf32_guard_operands _ _ Guard)].
Qed.

(** ** Chained instructions
    A K-term contraction runs [length steps] instructions; each seeds the
    next. When every instruction input is inside the guard, the error
    against the exact ideal of all terms composes into one accumulation
    budget of [length steps * allowances] steps over the complete norm. *)
Inductive wgmma_tf32_native_chain parameters (native:mma_tf32_dot->Z->Prop) : Z -> list (list Z*list Z) -> Z -> Prop :=
| WgmmaTf32ChainDone : forall seed,wgmma_tf32_native_chain parameters native seed [] seed
| WgmmaTf32ChainStep : forall seed lhs rhs middle rest final,
    wgmma_tf32_guardb parameters {|mma_tf32_left:=lhs;mma_tf32_right:=rhs;mma_tf32_accumulator:=seed|}=true ->
    native {|mma_tf32_left:=lhs;mma_tf32_right:=rhs;mma_tf32_accumulator:=seed|} middle ->
    wgmma_tf32_native_chain parameters native middle rest final ->
    wgmma_tf32_native_chain parameters native seed ((lhs,rhs)::rest) final.
Lemma wgmma_tf32_native_chain_envelopes : forall parameters native seed steps final,
  wgmma_tf32_numerical_conformance parameters native ->
  wgmma_tf32_native_chain parameters native seed steps final -> mma_tf32_chain parameters seed steps final.
Proof.
  intros parameters native seed steps final Conforming Chain.
  induction Chain;[constructor|econstructor;[eapply Conforming;eassumption|exact IHChain]].
Qed.
Theorem wgmma_tf32_chain_error : forall parameters native seed steps final products seed_units,
  wgmma_tf32_numerical_conformance parameters native ->
  wgmma_tf32_native_chain parameters native seed steps final ->
  mma_tf32_chain_products steps=Some products ->
  floating_finite_units Binary32 seed=Some seed_units ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-(mma_tf32_seed_scale*seed_units+mma_tf32_sum products))<=
    accumulation_error_budget (length steps*mma_tf32_rounding_allowances parameters)
      (mma_tf32_denominator parameters) (mma_tf32_flush_noise parameters)
      (Z.abs (mma_tf32_seed_scale*seed_units)+mma_tf32_abs_sum products).
Proof.
  intros parameters native seed steps final products seed_units Conforming Chain.
  exact (mma_tf32_chain_error parameters seed steps final products seed_units
    (wgmma_tf32_native_chain_envelopes parameters native seed steps final Conforming Chain)).
Qed.

(** ** Documented-derived parameters (validated on H100, #588)
    Eight products per output. Each allowance is one FP32 unit (relative
    [2^-23]) of the running norm plus [2^-126] (units of [2^-298]), which
    bounds one rounding of a value of at most that magnitude in any
    direction, truncation included, and one flushed subnormal. Twenty
    allowances: ten cover a fused nine-addend adder that truncates each
    aligned addend once and rounds once (any summation order of the nine
    values needs only eight), and ten more are a margin of 2x. *)
Definition wgmma_tf32_documented_parameters : mma_tf32_parameters.
Proof.
  refine {|mma_tf32_inner_dimension:=8;mma_tf32_denominator:=8388608;
    mma_tf32_flush_noise:=2^172;mma_tf32_rounding_allowances:=20|};lia.
Defined.
Definition wgmma_tf32_documented_envelope_name : string :=
  "h100-wgmma-f32-tf32-m64nNk8-documented-envelope/v0"%string.
Definition wgmma_tf32_instruction : string :=
  "wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32"%string.
(** The documented-derived instance, for the H100 ([sm_90a]), validated on
    H100 (#588; docs/TRUST_BOUNDARY.md). *)
Definition h100_wgmma_tf32_documented_conformance :=
  wgmma_tf32_numerical_conformance wgmma_tf32_documented_parameters.

Definition wgmma_tf32_native_responds
    (native : mma_tf32_dot -> Z -> Prop) : Prop :=
  forall input,
    List.length (mma_tf32_left input) = 8%nat ->
    List.length (mma_tf32_right input) = 8%nat ->
    List.Forall (floating_raw_valid Binary32) (mma_tf32_left input) ->
    List.Forall (floating_raw_valid Binary32) (mma_tf32_right input) ->
    floating_raw_valid Binary32 (mma_tf32_accumulator input) ->
    exists actual, native input actual /\ floating_raw_valid Binary32 actual.

Definition h100_wgmma_tf32_native_responds :=
  wgmma_tf32_native_responds.
