(** Exact FP8 input products and FP32 accumulators in units of 2^-149 (#1549).

    FP8 products lie on the lattice of the two operand units (E4M3FN 2^-9,
    E5M2 2^-16), which is coarser than the FP32 unit, so products are scaled up
    to 2^-149 and accumulators are taken as they are. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import MmaEnvelope.
Import ListNotations.
Open Scope Z_scope.

Definition fp8_mma_spec (left right : floating_format) (product_scale : Z) : mma_envelope_spec.
Proof.
  refine {|mma_left_format:=left;mma_right_format:=right;
    mma_acc_format:=Binary32;
    mma_left_operandb:=floating_raw_validb left;
    mma_right_operandb:=floating_raw_validb right;
    mma_acc_operandb:=floating_raw_validb Binary32;
    mma_seed_scale:=1;mma_product_scale:=product_scale;
    mma_maximum:=(2^24-1)*2^(104+149)|}.
  reflexivity.
Defined.

Definition e4m3_mma_spec := fp8_mma_spec Float8E4M3FN Float8E4M3FN (2^131).
Definition e5m2_mma_spec := fp8_mma_spec Float8E5M2 Float8E5M2 (2^117).
Definition e4m3_e5m2_mma_spec := fp8_mma_spec Float8E4M3FN Float8E5M2 (2^124).
Definition e5m2_e4m3_mma_spec := fp8_mma_spec Float8E5M2 Float8E4M3FN (2^124).

(** Constants from the GH200 sweep (test/native/check_fp8_mma_envelope.py), not
    from documentation. With a subnormal operand the premise allows more; see
    [fp8_mma_error] below. The accumulator aligns the 32 products and the seed to
    the largest term's binade and truncates below 2^-13 of it: each term other
    than the largest loses less than 2^-13 of the largest, so the measured worst
    error is 3.300e-3 of the dot's absolute norm (truncation pileup tiles),
    against the 34 allowances of 2^-13 here (one per product, the seed and the
    store), i.e. about 4.15e-3. The absolute term allows an FP32 minimum-normal
    amount per step for flushed subnormal accumulators. *)
Definition fp8_mma_k32_parameters : mma_envelope_parameters.
Proof.
  refine {|mma_inner_dimension:=32;mma_denominator:=2^13;
    mma_flush_noise:=2^23;mma_rounding_allowances:=34|};
    vm_compute; discriminate || reflexivity.
Defined.

Lemma fp8_mma_product_scales :
  2^131 = 2^(149-9-9) /\ 2^117 = 2^(149-16-16) /\ 2^124 = 2^(149-9-16).
Proof. repeat split; reflexivity. Qed.

(** ** The FP8 error bound (option C, #1648)
    The constants above are an error bound, not a model of the device. On a
    GH200 a subnormal operand can make the error exceed 34 allowances of 2^-13
    of the norm: it counts as exponent 1 when the accumulator aligns the
    terms, so its product can be far below the binade [2^E] the others are cut
    to (docs/validation/mma_edge_operands/README.md). The premise therefore
    states two bounds and the error is within both:
    - 34 allowances of 2^-13 of [max(norm, 2^E)], where [2^E] is the binade of
      the nonzero term (product or seed) of largest nominal exponent; with zero
      or normal operands [2^E] is at most the norm, so this is the bound above;
    - 34 allowances of 2^-10 (E4M3) or 2^-11 (E5M2) of the norm, over the
      worst case 1/33 and 1/65 of the norm that the GH200 results imply.
    Validated on GH200, not yet on an H100. *)

(** [2^e] for the nominal exponent [e] of a finite word, in the units of
    [floating_finite_units]: [2^f * 2^(max(E,1)-1)] for exponent field [E] and
    [f] fraction bits. A normal word is at least this large, a subnormal one
    smaller. *)
Definition fp8_word_binade format raw :=
  floating_fraction_capacity format * 2 ^ (Z.max (floating_exponent (floating_unpack format raw)) 1 - 1).

(** The largest binade product over the nonzero products, unscaled. *)
Fixpoint fp8_products_binade left right (lhs rhs : list Z) : Z :=
  match lhs, rhs with
  | a :: lhs, b :: rhs =>
      Z.max
        (match floating_finite_units left a, floating_finite_units right b with
         | Some x, Some y => if x * y =? 0 then 0 else fp8_word_binade left a * fp8_word_binade right b
         | _, _ => 0
         end)
        (fp8_products_binade left right lhs rhs)
  | _, _ => 0
  end.

(** [2^E] in the common unit of [decode_mma_dot]; 0 when every term is zero. *)
Definition fp8_mma_binade spec input :=
  Z.max
    (mma_product_scale spec *
      fp8_products_binade (mma_left_format spec) (mma_right_format spec) (mma_left input) (mma_right input))
    (match floating_finite_units (mma_acc_format spec) (mma_accumulator input) with
     | Some x => if x =? 0 then 0 else mma_seed_scale spec * fp8_word_binade (mma_acc_format spec) (mma_accumulator input)
     | None => 0
     end).

(** The cap: today's allowances with a unit of 2^-10 (E4M3) or 2^-11 (E5M2). *)
Definition e4m3_mma_cap_parameters : mma_envelope_parameters.
Proof.
  refine {|mma_inner_dimension:=32;mma_denominator:=2^10;
    mma_flush_noise:=2^23;mma_rounding_allowances:=34|};
    vm_compute; discriminate || reflexivity.
Defined.

Definition e5m2_mma_cap_parameters : mma_envelope_parameters.
Proof.
  refine {|mma_inner_dimension:=32;mma_denominator:=2^11;
    mma_flush_noise:=2^23;mma_rounding_allowances:=34|};
    vm_compute; discriminate || reflexivity.
Defined.

Definition fp8_mma_error spec parameters cap input decoded :=
  Z.min (mma_error parameters (Z.max (mma_norm decoded) (fp8_mma_binade spec input)))
        (mma_error cap (mma_norm decoded)).

Lemma fp8_mma_error_nonnegative : forall spec parameters cap input decoded,
  0 <= fp8_mma_error spec parameters cap input decoded.
Proof.
  intros. unfold fp8_mma_error. pose proof (mma_norm_nonnegative decoded).
  pose proof (mma_error_nonnegative parameters (Z.max (mma_norm decoded) (fp8_mma_binade spec input))
    ltac:(lia)).
  pose proof (mma_error_nonnegative cap (mma_norm decoded) ltac:(lia)). lia.
Qed.

(** The relation one native result must satisfy for an accepted input. *)
Definition fp8_mma_output_envelope spec parameters cap input actual := exists decoded units,
  decode_mma_dot spec parameters input = Some decoded /\ floating_raw_valid (mma_acc_format spec) actual /\
  floating_finite_units (mma_acc_format spec) actual = Some units /\
  Z.abs (mma_scale (mma_seed_scale spec) units - mma_ideal decoded) <=
    fp8_mma_error spec parameters cap input decoded.

Definition fp8_mma_output_check spec parameters cap input actual :=
  match decode_mma_dot spec parameters input with
  | None => false
  | Some decoded =>
      match floating_finite_units (mma_acc_format spec) actual with
      | None => false
      | Some units => floating_raw_validb (mma_acc_format spec) actual &&
          (Z.abs (mma_scale (mma_seed_scale spec) units - mma_ideal decoded) <=?
            fp8_mma_error spec parameters cap input decoded)
      end
  end.

Theorem fp8_mma_output_check_spec : forall spec parameters cap input actual,
  fp8_mma_output_check spec parameters cap input actual = true <->
  fp8_mma_output_envelope spec parameters cap input actual.
Proof.
  intros spec parameters cap input actual; unfold fp8_mma_output_check, fp8_mma_output_envelope.
  destruct (decode_mma_dot spec parameters input) as [decoded|] eqn:Ed;
    [destruct (floating_finite_units (mma_acc_format spec) actual) as [units|] eqn:Eu|].
  - rewrite Bool.andb_true_iff, floating_raw_validb_spec, Z.leb_le.
    split; [intros [Hv He]; exists decoded, units; auto|].
    intros [other [value [E [Hv [Ev He]]]]]; inversion E; subst; inversion Ev; subst; auto.
  - split; [discriminate|intros [other [value [E [Hv [Ev He]]]]]; discriminate].
  - split; [discriminate|intros [other [value [E _]]]; discriminate].
Qed.

(** ** Device premise
    The FP8 counterpart of [mma_numerical_conformance], over the same guard. *)
Definition fp8_mma_numerical_conformance spec parameters cap (native : mma_dot -> Z -> Prop) : Prop :=
  forall input actual, mma_guardb spec parameters input = true -> native input actual ->
    fp8_mma_output_envelope spec parameters cap input actual.

Theorem conforming_fp8_mma_result_checked : forall spec parameters cap native input actual,
  fp8_mma_numerical_conformance spec parameters cap native -> mma_guardb spec parameters input = true ->
  native input actual -> fp8_mma_output_check spec parameters cap input actual = true.
Proof. intros; apply fp8_mma_output_check_spec; eapply H; eassumption. Qed.

(** With zero or normal operands the bound is the first one at the norm. *)
Theorem fp8_mma_error_within_norm_bound : forall spec parameters cap input decoded,
  fp8_mma_binade spec input <= mma_norm decoded ->
  fp8_mma_error spec parameters cap input decoded <= mma_error parameters (mma_norm decoded).
Proof.
  intros spec parameters cap input decoded H. unfold fp8_mma_error.
  rewrite Z.max_l by exact H. apply Z.le_min_l.
Qed.
