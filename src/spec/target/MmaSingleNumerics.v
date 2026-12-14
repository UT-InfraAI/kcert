(** * Conditional FP16-input FP32-accumulator MMA envelope for a scalar tile output.
    The native contract is an explicit premise. These definitions do not
    assert NVIDIA conformance or register an executable target instruction. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaNumerics.
From Kcert.Spec.target Require Import MmaEnvelope.
Import ListNotations.
Open Scope Z_scope.

Definition mma_single_parameters := mma_envelope_parameters.
Notation Build_mma_single_parameters := Build_mma_envelope_parameters.
Notation mma_single_inner_dimension := mma_inner_dimension.
Notation mma_single_denominator := mma_denominator.
Notation mma_single_flush_noise := mma_flush_noise.
Notation mma_single_rounding_allowances := mma_rounding_allowances.
Notation mma_single_denominator_positive := mma_denominator_positive.
Notation mma_single_flush_noise_nonnegative := mma_flush_noise_nonnegative.
Definition mma_single_product_scale : Z := 2^101.
Definition mma_single_half_output_scale : Z := 2^125.
Definition mma_single_maximum : Z := (2^24-1)*2^253.
Definition mma_single_error := Eval unfold mma_error in mma_error.

Definition mma_single_operandb :=
  Eval unfold mma_zero_or_normal_operandb in (mma_zero_or_normal_operandb Binary32).
Definition mma_single_operand :=
  Eval unfold mma_zero_or_normal_operand in (mma_zero_or_normal_operand Binary32).
Theorem mma_single_operandb_spec : forall raw,
  mma_single_operandb raw=true <-> mma_single_operand raw.
Proof. exact (mma_zero_or_normal_operandb_spec Binary32). Qed.

Definition mma_single_envelope_spec : mma_envelope_spec.
Proof.
  refine {| mma_left_format := Binary16;
            mma_right_format := Binary16;
            mma_acc_format := Binary32;
            mma_left_operandb := mma_half_operandb;
            mma_right_operandb := mma_half_operandb;
            mma_acc_operandb := mma_single_operandb;
            mma_seed_scale := 1;
            mma_product_scale := mma_single_product_scale;
            mma_maximum := mma_single_maximum |}.
  reflexivity.
Defined.

Definition mma_single_dot := mma_dot.
Notation Build_mma_single_dot := Build_mma_dot.
Notation mma_single_left := mma_left.
Notation mma_single_right := mma_right.
Notation mma_single_accumulator := mma_accumulator.
Definition mma_single_decoded := mma_decoded.
Notation Build_mma_single_decoded := Build_mma_decoded.
Notation mma_single_initial_units := mma_initial_units.
Notation mma_single_product_units := mma_product_units.
Definition decode_mma_single_dot := decode_mma_dot mma_single_envelope_spec.

Definition mma_single_ideal := Eval unfold mma_ideal, mma_sum in mma_ideal.
Definition mma_single_norm := Eval unfold mma_norm, mma_abs_sum in mma_norm.
Definition mma_single_guardb := mma_guardb mma_single_envelope_spec.

Lemma mma_single_norm_nonnegative : forall decoded,0<=mma_single_norm decoded.
Proof. exact mma_norm_nonnegative. Qed.
Theorem mma_single_ideal_within_norm : forall decoded,
  Z.abs (mma_single_ideal decoded)<=mma_single_norm decoded.
Proof. exact mma_ideal_within_norm. Qed.
Theorem mma_single_error_monotone : forall parameters first second,
  first<=second ->mma_single_error parameters first<=mma_single_error parameters second.
Proof. exact mma_error_monotone. Qed.
Theorem mma_single_error_nonnegative : forall parameters norm,
  0<=norm ->0<=mma_single_error parameters norm.
Proof. exact mma_error_nonnegative. Qed.
Theorem mma_single_guard_has_headroom : forall parameters input,
  mma_single_guardb parameters input=true -> exists decoded,
    decode_mma_single_dot parameters input=Some decoded /\
    mma_single_norm decoded+mma_single_error parameters (mma_single_norm decoded)<=mma_single_maximum.
Proof. exact (mma_guard_has_headroom mma_single_envelope_spec). Qed.
Theorem decoded_mma_single_inputs_supported : forall parameters input decoded,
  decode_mma_single_dot parameters input=Some decoded ->
  length (mma_single_left input)=mma_single_inner_dimension parameters /\
  length (mma_single_right input)=mma_single_inner_dimension parameters /\
  mma_single_operand (mma_single_accumulator input) /\
  Forall mma_half_operand (mma_single_left input) /\ Forall mma_half_operand (mma_single_right input).
Proof.
  intros parameters input decoded H.
  destruct (decoded_mma_inputs_supported mma_single_envelope_spec parameters input decoded H)
    as [Hleft [Hright [Hacc [Hlhs Hrhs]]]].
  split; [exact Hleft|]. split; [exact Hright|].
  split; [now apply mma_single_operandb_spec|].
  split; eapply Forall_impl; [|exact Hlhs| |exact Hrhs];
    intros raw Hraw; now apply mma_half_operandb_spec.
Qed.

Definition mma_single_output_envelope := mma_output_envelope mma_single_envelope_spec.
Definition mma_single_output_check := mma_output_check mma_single_envelope_spec.

Theorem mma_single_output_check_spec : forall parameters input actual,
  mma_single_output_check parameters input actual=true <-> mma_single_output_envelope parameters input actual.
Proof. exact (mma_output_check_spec mma_single_envelope_spec). Qed.

(** A hardware instance supplies this instruction-level premise. A compiler
    pass must separately prove layout transport, warp legality, and fallback. *)
Definition mma_single_numerical_conformance := mma_numerical_conformance mma_single_envelope_spec.
Theorem conforming_mma_single_result_checked : forall parameters native input actual,
  mma_single_numerical_conformance parameters native -> mma_single_guardb parameters input=true ->
  native input actual -> mma_single_output_check parameters input actual=true.
Proof. exact (conforming_mma_result_checked mma_single_envelope_spec). Qed.
Theorem rounded_trace_establishes_mma_single_envelope : forall parameters input decoded actual units,
  decode_mma_single_dot parameters input=Some decoded -> floating_raw_valid Binary32 actual ->
  floating_finite_units Binary32 actual=Some units ->
  rounded_accumulation (mma_single_denominator parameters) (mma_single_flush_noise parameters) (mma_single_norm decoded)
    (mma_single_rounding_allowances parameters) (mma_single_ideal decoded) (units) ->
  mma_single_output_envelope parameters input actual.
Proof. exact (rounded_trace_establishes_mma_output_envelope mma_single_envelope_spec). Qed.

(** Source and native FP32 units use the same exact ideal. *)
Theorem mma_single_source_endpoint_budget : forall parameters input decoded actual actual_units reference_units source_error,
  decode_mma_single_dot parameters input=Some decoded ->mma_single_output_envelope parameters input actual ->
  floating_finite_units Binary32 actual=Some actual_units ->
  Z.abs (reference_units-mma_single_ideal decoded)<=source_error ->
  Z.abs (reference_units-actual_units)<=source_error+mma_single_error parameters (mma_single_norm decoded).
Proof. exact (mma_dot_source_endpoint_error mma_single_envelope_spec). Qed.
(** Chaining an MMA tile must retain error already present in its FP32 seed. *)
Theorem mma_single_chained_error : forall parameters input decoded actual units source_initial prior_error,
  decode_mma_single_dot parameters input=Some decoded ->
  mma_single_output_envelope parameters input actual ->
  floating_finite_units Binary32 actual=Some units ->
  Z.abs (mma_single_initial_units decoded-source_initial)<=prior_error ->
  Z.abs (units-(source_initial+fold_right Z.add 0 (mma_single_product_units decoded)))<=
    prior_error+mma_single_error parameters (mma_single_norm decoded).
Proof. exact (mma_chained_error mma_single_envelope_spec). Qed.

(** A total numerical dispatcher can retain all caller input bits. Its
    executable implementation and complete program semantics remain pass work. *)
Definition mma_single_guarded_result := mma_guarded_result mma_single_envelope_spec.
Theorem mma_single_fallback_exact : forall parameters input reference actual,
  mma_single_guardb parameters input=false ->
  mma_single_guarded_result parameters input reference actual ->actual=reference.
Proof. exact (mma_fallback_exact mma_single_envelope_spec). Qed.
Theorem mma_single_guarded_native : forall parameters native input reference actual,
  mma_single_numerical_conformance parameters native ->
  (mma_single_guardb parameters input=true ->native input actual) ->
  (mma_single_guardb parameters input=false ->actual=reference) ->
  mma_single_guarded_result parameters input reference actual.
Proof. exact (mma_guarded_native mma_single_envelope_spec). Qed.

(** Final FP16 storage needs an independently established conversion error. *)
Theorem mma_single_fp16_endpoint_budget : forall parameters input decoded actual actual_units source_units output_units source_error rounding_error,
 decode_mma_single_dot parameters input=Some decoded ->mma_single_output_envelope parameters input actual ->
 floating_finite_units Binary32 actual=Some actual_units ->
 Z.abs(mma_single_half_output_scale*source_units-mma_single_ideal decoded)<=source_error ->
 Z.abs(mma_single_half_output_scale*output_units-actual_units)<=rounding_error ->
 Z.abs(source_units-output_units)<=budget_ceil
  (source_error+mma_single_error parameters(mma_single_norm decoded)+rounding_error)mma_single_half_output_scale.
Proof.
  intros parameters input decoded actual actual_units source_units output_units source_error rounding_error
    Hdecode Henvelope Hunits Hsource Hrounding.
  eapply (mma_output_endpoint_budget mma_single_envelope_spec parameters input decoded actual actual_units
    mma_single_half_output_scale source_units output_units source_error rounding_error);
    try eassumption; reflexivity.
Qed.
