(** * Conditional FP16 MMA numerical envelope for a scalar tile output.
    The native contract is an explicit premise. These definitions do not
    assert NVIDIA conformance or register an executable target instruction. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaEnvelope.
Import ListNotations.
Open Scope Z_scope.

Definition mma_half_parameters := mma_envelope_parameters.
Notation Build_mma_half_parameters := Build_mma_envelope_parameters.
Notation mma_half_inner_dimension := mma_inner_dimension.
Notation mma_half_denominator := mma_denominator.
Notation mma_half_flush_noise := mma_flush_noise.
Notation mma_half_rounding_allowances := mma_rounding_allowances.
Notation mma_half_denominator_positive := mma_denominator_positive.
Notation mma_half_flush_noise_nonnegative := mma_flush_noise_nonnegative.
Definition mma_half_maximum : Z := 65504 * 2^48.
Definition mma_half_error := Eval unfold mma_error in mma_error.

Definition mma_zero_or_normal_operandb format raw := floating_raw_validb format raw &&
  match floating_classify format (floating_unpack format raw) with
  | FloatingZero | FloatingNormal=>true | _=>false end.
Definition mma_zero_or_normal_operand format raw := floating_raw_valid format raw /\
  (floating_classify format (floating_unpack format raw)=FloatingZero \/
   floating_classify format (floating_unpack format raw)=FloatingNormal).
Lemma mma_zero_or_normal_operandb_spec : forall format raw,
  mma_zero_or_normal_operandb format raw=true <-> mma_zero_or_normal_operand format raw.
Proof.
  intros format raw. unfold mma_zero_or_normal_operandb, mma_zero_or_normal_operand.
  rewrite Bool.andb_true_iff,floating_raw_validb_spec.
  destruct (floating_classify format (floating_unpack format raw));simpl;intuition congruence.
Qed.

Definition mma_half_operandb :=
  Eval unfold mma_zero_or_normal_operandb in (mma_zero_or_normal_operandb Binary16).
Definition mma_half_operand :=
  Eval unfold mma_zero_or_normal_operand in (mma_zero_or_normal_operand Binary16).
Theorem mma_half_operandb_spec : forall raw,
  mma_half_operandb raw=true <-> mma_half_operand raw.
Proof. exact (mma_zero_or_normal_operandb_spec Binary16). Qed.

Definition mma_half_envelope_spec : mma_envelope_spec.
Proof.
  refine {| mma_left_format := Binary16;
            mma_right_format := Binary16;
            mma_acc_format := Binary16;
            mma_left_operandb := mma_half_operandb;
            mma_right_operandb := mma_half_operandb;
            mma_acc_operandb := mma_half_operandb;
            mma_seed_scale := 16777216;
            mma_product_scale := 1;
            mma_maximum := mma_half_maximum |}.
  reflexivity.
Defined.

Definition mma_half_dot := mma_dot.
Notation Build_mma_half_dot := Build_mma_dot.
Notation mma_half_left := mma_left.
Notation mma_half_right := mma_right.
Notation mma_half_accumulator := mma_accumulator.
Definition mma_half_decoded := mma_decoded.
Notation Build_mma_half_decoded := Build_mma_decoded.
Notation mma_half_initial_units := mma_initial_units.
Notation mma_half_product_units := mma_product_units.
Definition mma_half_products := mma_products mma_half_envelope_spec.
Definition decode_mma_half_dot := decode_mma_dot mma_half_envelope_spec.
Definition mma_half_ideal := Eval unfold mma_ideal, mma_sum in mma_ideal.
Definition mma_half_norm := Eval unfold mma_norm, mma_abs_sum in mma_norm.
Definition mma_half_guardb := mma_guardb mma_half_envelope_spec.

Lemma mma_half_norm_nonnegative : forall decoded,0<=mma_half_norm decoded.
Proof. exact mma_norm_nonnegative. Qed.
Theorem mma_half_ideal_within_norm : forall decoded,
  Z.abs (mma_half_ideal decoded)<=mma_half_norm decoded.
Proof. exact mma_ideal_within_norm. Qed.
Theorem mma_half_error_monotone : forall parameters first second,
  first<=second ->mma_half_error parameters first<=mma_half_error parameters second.
Proof. exact mma_error_monotone. Qed.
Theorem mma_half_error_nonnegative : forall parameters norm,
  0<=norm ->0<=mma_half_error parameters norm.
Proof. exact mma_error_nonnegative. Qed.
Theorem mma_half_guard_has_headroom : forall parameters input,
  mma_half_guardb parameters input=true -> exists decoded,
    decode_mma_half_dot parameters input=Some decoded /\
    mma_half_norm decoded+mma_half_error parameters (mma_half_norm decoded)<=mma_half_maximum.
Proof. exact (mma_guard_has_headroom mma_half_envelope_spec). Qed.
Lemma mma_half_products_operands : forall lhs rhs products,
  mma_half_products lhs rhs=Some products ->
  Forall mma_half_operand lhs /\ Forall mma_half_operand rhs.
Proof.
  intros lhs rhs products H.
  destruct (mma_products_operands mma_half_envelope_spec lhs rhs products H) as [Hleft Hright].
  split; eapply Forall_impl; [|exact Hleft| |exact Hright];
    intros raw Hraw; now apply mma_half_operandb_spec.
Qed.
Theorem decoded_mma_half_inputs_supported : forall parameters input decoded,
  decode_mma_half_dot parameters input=Some decoded ->
  length (mma_half_left input)=mma_half_inner_dimension parameters /\
  length (mma_half_right input)=mma_half_inner_dimension parameters /\
  mma_half_operand (mma_half_accumulator input) /\
  Forall mma_half_operand (mma_half_left input) /\ Forall mma_half_operand (mma_half_right input).
Proof.
  intros parameters input decoded H.
  destruct (decoded_mma_inputs_supported mma_half_envelope_spec parameters input decoded H)
    as [Hleft [Hright [Hacc [Hlhs Hrhs]]]].
  split; [exact Hleft|]. split; [exact Hright|].
  split; [now apply mma_half_operandb_spec|].
  split; eapply Forall_impl; [|exact Hlhs| |exact Hrhs];
    intros raw Hraw; now apply mma_half_operandb_spec.
Qed.

Definition mma_half_output_envelope := mma_output_envelope mma_half_envelope_spec.
Definition mma_half_output_check := mma_output_check mma_half_envelope_spec.
Theorem mma_half_output_check_spec : forall parameters input actual,
  mma_half_output_check parameters input actual=true <-> mma_half_output_envelope parameters input actual.
Proof. exact (mma_output_check_spec mma_half_envelope_spec). Qed.

(** A hardware instance supplies this instruction-level premise. A compiler
    pass must separately prove layout transport, warp legality, and fallback. *)
Definition mma_half_numerical_conformance := mma_numerical_conformance mma_half_envelope_spec.
Theorem conforming_mma_half_result_checked : forall parameters native input actual,
  mma_half_numerical_conformance parameters native -> mma_half_guardb parameters input=true ->
  native input actual -> mma_half_output_check parameters input actual=true.
Proof. exact (conforming_mma_result_checked mma_half_envelope_spec). Qed.
Theorem rounded_trace_establishes_mma_envelope : forall parameters input decoded actual units,
  decode_mma_half_dot parameters input=Some decoded -> floating_raw_valid Binary16 actual ->
  floating_finite_units Binary16 actual=Some units ->
  rounded_accumulation (mma_half_denominator parameters) (mma_half_flush_noise parameters) (mma_half_norm decoded)
    (mma_half_rounding_allowances parameters) (mma_half_ideal decoded) (16777216*units) ->
  mma_half_output_envelope parameters input actual.
Proof. exact (rounded_trace_establishes_mma_output_envelope mma_half_envelope_spec). Qed.

(** The source endpoint needs its own proved error from the same ideal dot.
    This lemma composes that error with the target envelope in FP16 units. *)
Theorem mma_half_source_endpoint_budget : forall parameters input decoded actual actual_units reference_units source_error,
  decode_mma_half_dot parameters input=Some decoded ->
  mma_half_output_envelope parameters input actual ->
  floating_finite_units Binary16 actual=Some actual_units ->
  Z.abs (16777216*reference_units-mma_half_ideal decoded)<=source_error ->
  Z.abs (reference_units-actual_units)<=
    budget_ceil (source_error+mma_half_error parameters (mma_half_norm decoded)) 16777216.
Proof. exact (mma_dot_source_endpoint_budget mma_half_envelope_spec). Qed.

(** Chaining an MMA tile must retain error already present in its FP16 seed. *)
Theorem mma_half_chained_error : forall parameters input decoded actual units source_initial prior_error,
  decode_mma_half_dot parameters input=Some decoded ->
  mma_half_output_envelope parameters input actual ->
  floating_finite_units Binary16 actual=Some units ->
  Z.abs (mma_half_initial_units decoded-source_initial)<=prior_error ->
  Z.abs (16777216*units-(source_initial+fold_right Z.add 0 (mma_half_product_units decoded)))<=
    prior_error+mma_half_error parameters (mma_half_norm decoded).
Proof. exact (mma_chained_error mma_half_envelope_spec). Qed.

(** A total numerical dispatcher can retain all caller input bits. Its
    executable implementation and complete program semantics remain pass work. *)
Definition mma_half_guarded_result := mma_guarded_result mma_half_envelope_spec.
Theorem mma_half_fallback_exact : forall parameters input reference actual,
  mma_half_guardb parameters input=false ->
  mma_half_guarded_result parameters input reference actual ->actual=reference.
Proof. exact (mma_fallback_exact mma_half_envelope_spec). Qed.
Theorem mma_half_guarded_native : forall parameters native input reference actual,
  mma_half_numerical_conformance parameters native ->
  (mma_half_guardb parameters input=true ->native input actual) ->
  (mma_half_guardb parameters input=false ->actual=reference) ->
  mma_half_guarded_result parameters input reference actual.
Proof. exact (mma_guarded_native mma_half_envelope_spec). Qed.
