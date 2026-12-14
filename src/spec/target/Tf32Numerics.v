(** * TF32 operand rounding and the conditional TF32-input FP32-accumulator MMA envelope.
    [tf32_rna_word] is the declared rounding [tf32-rna/v1]. It is a total
    function on FP32 words built only from integer operations, so it needs no
    device premise: a source spells it with strict primitives and a kernel
    executes the same operations. The MMA envelope is a conditional relation;
    a hardware instance supplies [mma_tf32_numerical_conformance] as an explicit
    premise. These definitions assert no NVIDIA conformance and register no
    executable instruction. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia Btauto.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require MmaEnvelope.
Import ListNotations.
Open Scope Z_scope.

(** ** Declared rounding [tf32-rna/v1]
    A non-NaN word adds half a TF32 unit (bit 12) to its magnitude and clears
    the 13 low fraction bits: round to nearest, ties away from zero. The carry
    propagates into the exponent, so magnitudes at or above [0x7f7ff000] round
    to infinity and infinities are unchanged. Every NaN becomes the canonical
    quiet NaN [0x7fc00000], whose 13 low bits are zero. *)
Definition tf32_low_bits : Z := 8191.
Definition tf32_half_unit : Z := 4096.
Definition tf32_keep_mask : Z := 4294959104.
Definition tf32_magnitude_mask : Z := 2147483647.
Definition tf32_infinity_bits : Z := 2139095040.
Definition tf32_canonical_nan : Z := 2143289344.
Definition tf32_nan_wordb raw := tf32_infinity_bits <? Z.land raw tf32_magnitude_mask.
Definition tf32_rna_word raw :=
  if tf32_nan_wordb raw then tf32_canonical_nan else Z.land (raw+tf32_half_unit) tf32_keep_mask.
(** A TF32 word is an FP32 word whose 13 low fraction bits are zero. *)
Definition tf32_wordb raw := floating_raw_validb Binary32 raw && Z.eqb (Z.land raw tf32_low_bits) 0.

Lemma tf32_keep_mask_ldiff : tf32_keep_mask=Z.ldiff (Z.ones 32) (Z.ones 13).
Proof. vm_compute;reflexivity. Qed.
Lemma tf32_land_keep : forall x,0<=x<2^32 -> Z.land x tf32_keep_mask=x-x mod 8192.
Proof.
  intros x Hx;rewrite tf32_keep_mask_ldiff.
  assert (E:Z.land x (Z.ldiff (Z.ones 32) (Z.ones 13))=Z.ldiff (Z.land x (Z.ones 32)) (Z.ones 13)).
  { apply Z.bits_inj';intros n Hn;rewrite Z.land_spec,!Z.ldiff_spec,Z.land_spec;btauto. }
  rewrite E,Z.land_ones,Z.mod_small by lia.
  rewrite Z.ldiff_ones_r,Z.shiftl_mul_pow2,Z.shiftr_div_pow2 by lia.
  pose proof (Z.div_mod x (2^13) ltac:(lia));change (2^13) with 8192 in *;lia.
Qed.
Lemma tf32_land_magnitude : forall x,Z.land x tf32_magnitude_mask=x mod 2^31.
Proof. intros;change tf32_magnitude_mask with (Z.ones 31);apply Z.land_ones;lia. Qed.
Lemma tf32_land_low : forall x,Z.land x tf32_low_bits=x mod 8192.
Proof. intros;change tf32_low_bits with (Z.ones 13);rewrite Z.land_ones by lia;reflexivity. Qed.

(** Field decomposition of the magnitude bits of a valid FP32 word. *)
Lemma tf32_magnitude_fields : forall raw,floating_raw_valid Binary32 raw ->
  raw mod 2^31=floating_exponent (floating_unpack Binary32 raw)*8388608+
    floating_fraction (floating_unpack Binary32 raw).
Proof.
  intros raw Valid;unfold floating_raw_valid in Valid;cbn in Valid|-*.
  change (floating_fraction_capacity Binary32) with 8388608.
  change (floating_exponent_capacity Binary32) with 256.
  pose proof (Z.div_mod raw 8388608 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound raw 8388608 ltac:(lia)).
  pose proof (Z.div_mod (raw/8388608) 256 ltac:(lia)) as D2.
  pose proof (Z.mod_pos_bound (raw/8388608) 256 ltac:(lia)).
  change (2^31) with 2147483648.
  assert (Q:0<=raw/8388608/256<=1).
  { rewrite Z.div_div by lia;split;[apply Z.div_pos;lia|].
    assert (raw/(8388608*256)<2) by (apply Z.div_lt_upper_bound;lia);lia. }
  set (e:=(raw/8388608) mod 256) in *;set (f:=raw mod 8388608) in *.
  set (q:=raw/8388608/256) in *.
  assert (R:raw=q*2147483648+(e*8388608+f)) by lia.
  rewrite R,Z.add_comm,Z.mod_add,Z.mod_small by lia;lia.
Qed.
Theorem tf32_nan_wordb_spec : forall raw,floating_raw_valid Binary32 raw ->
  (tf32_nan_wordb raw=true <-> floating_classify Binary32 (floating_unpack Binary32 raw)=FloatingNaN).
Proof.
  intros raw Valid;unfold tf32_nan_wordb;rewrite tf32_land_magnitude,tf32_magnitude_fields by exact Valid.
  pose proof (floating_unpack_valid Binary32 raw) as [Ex Fx].
  change (floating_fraction_capacity Binary32) with 8388608 in Fx.
  change (floating_exponent_capacity Binary32) with 256 in Ex.
  unfold floating_classify;cbn [floating_exponent_capacity floating_exponent_bits].
  set (e:=floating_exponent (floating_unpack Binary32 raw)) in *.
  set (f:=floating_fraction (floating_unpack Binary32 raw)) in *.
  unfold tf32_infinity_bits;rewrite Z.ltb_lt.
  destruct (Z.eqb_spec e 0);[destruct (Z.eqb_spec f 0)|];
    [split;[lia|discriminate]|split;[lia|discriminate]|].
  change (floating_exponent_capacity Binary32-1) with 255.
  destruct (Z.eqb_spec e 255);[destruct (Z.eqb_spec f 0)|];
    [split;[lia|discriminate]|split;[intros;reflexivity|intros;lia]|split;[lia|discriminate]].
Qed.
Lemma tf32_non_nan_bound : forall raw,floating_raw_valid Binary32 raw -> tf32_nan_wordb raw=false ->
  raw+tf32_half_unit<2^32.
Proof.
  intros raw Valid Clear;unfold tf32_nan_wordb in Clear;rewrite tf32_land_magnitude in Clear.
  apply Z.ltb_ge in Clear;unfold floating_raw_valid in Valid;cbn in Valid.
  unfold tf32_half_unit,tf32_infinity_bits in *.
  pose proof (Z.div_mod raw (2^31) ltac:(lia));pose proof (Z.mod_pos_bound raw (2^31) ltac:(lia)).
  assert (raw/2^31<2) by (apply Z.div_lt_upper_bound;lia).
  change (2^31) with 2147483648 in *;change (2^32) with 4294967296 in *;lia.
Qed.

Theorem tf32_rna_word_non_nan : forall raw,floating_raw_valid Binary32 raw -> tf32_nan_wordb raw=false ->
  tf32_rna_word raw=(raw+4096)-(raw+4096) mod 8192.
Proof.
  intros raw Valid Clear;unfold tf32_rna_word;rewrite Clear.
  pose proof (tf32_non_nan_bound raw Valid Clear);unfold floating_raw_valid in Valid;cbn in Valid.
  apply tf32_land_keep;unfold tf32_half_unit in *;lia.
Qed.
Theorem tf32_rna_word_nan : forall raw,tf32_nan_wordb raw=true -> tf32_rna_word raw=tf32_canonical_nan.
Proof. intros raw H;unfold tf32_rna_word;rewrite H;reflexivity. Qed.
Theorem tf32_rna_word_valid : forall raw,floating_raw_valid Binary32 raw ->
  floating_raw_valid Binary32 (tf32_rna_word raw).
Proof.
  intros raw Valid;destruct (tf32_nan_wordb raw) eqn:Nan;
    [rewrite tf32_rna_word_nan by exact Nan;unfold floating_raw_valid;cbn;vm_compute;split;congruence|].
  rewrite tf32_rna_word_non_nan by assumption.
  pose proof (tf32_non_nan_bound raw Valid Nan);unfold floating_raw_valid in *;cbn in *.
  pose proof (Z.mod_pos_bound (raw+4096) 8192 ltac:(lia));unfold tf32_half_unit in *.
  assert (raw+4096-(raw+4096) mod 8192<=raw+4096) by lia.
  pose proof (Z.div_mod (raw+4096) 8192 ltac:(lia)).
  assert (0<=(raw+4096)/8192) by (apply Z.div_pos;lia);change (2^32) with 4294967296 in *;lia.
Qed.
Theorem tf32_rna_word_tf32 : forall raw,floating_raw_valid Binary32 raw -> tf32_wordb (tf32_rna_word raw)=true.
Proof.
  intros raw Valid;unfold tf32_wordb;rewrite Bool.andb_true_iff,floating_raw_validb_spec,Z.eqb_eq,tf32_land_low.
  split;[apply tf32_rna_word_valid;exact Valid|].
  destruct (tf32_nan_wordb raw) eqn:Nan;[rewrite tf32_rna_word_nan by exact Nan;reflexivity|].
  rewrite tf32_rna_word_non_nan by assumption.
  rewrite Zminus_mod,Z.mod_mod,Z.sub_diag by lia;reflexivity.
Qed.
(** Rounding a TF32 word leaves it unchanged, except that NaNs become canonical. *)
Theorem tf32_rna_word_fixed : forall raw,tf32_wordb raw=true -> tf32_nan_wordb raw=false -> tf32_rna_word raw=raw.
Proof.
  intros raw Word Clear;unfold tf32_wordb in Word;rewrite Bool.andb_true_iff,floating_raw_validb_spec,Z.eqb_eq,tf32_land_low in Word.
  destruct Word as [Valid Low];rewrite tf32_rna_word_non_nan by assumption.
  rewrite Zplus_mod,Low;cbn;lia.
Qed.
(** Rounding a non-NaN word never produces a NaN. *)
Theorem tf32_rna_word_not_nan : forall raw,floating_raw_valid Binary32 raw -> tf32_nan_wordb raw=false ->
  tf32_nan_wordb (tf32_rna_word raw)=false.
Proof.
  intros raw Valid Clear;rewrite tf32_rna_word_non_nan by assumption.
  pose proof (tf32_non_nan_bound raw Valid Clear) as Bound.
  unfold tf32_nan_wordb in *;rewrite tf32_land_magnitude in *;apply Z.ltb_ge in Clear;apply Z.ltb_ge.
  unfold floating_raw_valid in Valid;cbn in Valid;unfold tf32_half_unit,tf32_infinity_bits in *.
  change (2^31) with 2147483648 in *.
  pose proof (Z.div_mod raw 2147483648 ltac:(lia));pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)).
  assert (raw/2147483648<2) by (apply Z.div_lt_upper_bound;lia).
  assert (0<=raw/2147483648) by (apply Z.div_pos;lia).
  set (s:=raw/2147483648) in *;set (m:=raw mod 2147483648) in *.
  pose proof (Z.mod_pos_bound (m+4096) 8192 ltac:(lia)).
  pose proof (Z.div_mod (m+4096) 8192 ltac:(lia)).
  assert (0<=(m+4096)/8192) by (apply Z.div_pos;lia).
  assert ((m+4096)/8192<261121) by (apply Z.div_lt_upper_bound;lia).
  replace (raw+4096) with ((m+4096)+s*262144*8192) by lia.
  rewrite Z.mod_add by lia.
  replace (m+4096+s*262144*8192-(m+4096) mod 8192) with ((m+4096-(m+4096) mod 8192)+s*2147483648) by lia.
  rewrite Z.mod_add,Z.mod_small by lia;lia.
Qed.
Theorem tf32_rna_word_idempotent : forall raw,floating_raw_valid Binary32 raw ->
  tf32_rna_word (tf32_rna_word raw)=tf32_rna_word raw.
Proof.
  intros raw Valid;destruct (tf32_nan_wordb raw) eqn:Nan.
  - rewrite (tf32_rna_word_nan _ Nan);vm_compute;reflexivity.
  - apply tf32_rna_word_fixed;[apply tf32_rna_word_tf32;exact Valid|apply tf32_rna_word_not_nan;assumption].
Qed.

(** ** TF32-input FP32-accumulator MMA envelope
    Values are integers in units of [2^-298], the square of the smallest FP32
    subnormal, so every product of two FP32 operands is exact. A seed in FP32
    units of [2^-149] is scaled by [2^149]. *)
Definition mma_tf32_parameters := MmaEnvelope.mma_envelope_parameters.
Notation Build_mma_tf32_parameters := MmaEnvelope.Build_mma_envelope_parameters.
Notation mma_tf32_inner_dimension := MmaEnvelope.mma_inner_dimension.
Notation mma_tf32_denominator := MmaEnvelope.mma_denominator.
Notation mma_tf32_flush_noise := MmaEnvelope.mma_flush_noise.
Notation mma_tf32_rounding_allowances := MmaEnvelope.mma_rounding_allowances.
Notation mma_tf32_denominator_positive := MmaEnvelope.mma_denominator_positive.
Notation mma_tf32_flush_noise_nonnegative := MmaEnvelope.mma_flush_noise_nonnegative.
Definition mma_tf32_seed_scale : Z := 2^149.
Definition mma_tf32_maximum : Z := (2^24-1)*2^402.

Definition floating_finiteb raw := floating_raw_validb Binary32 raw &&
  match floating_classify Binary32 (floating_unpack Binary32 raw) with
  | FloatingInfinity | FloatingNaN=>false | _=>true end.
(** An MMA operand is a finite TF32 word that is zero or normal. Subnormal
    operands are excluded: on the A100 and the H100 a subnormal operand times a
    large partner exceeds the envelope by up to 315 allowances
    (docs/validation/h100_device_premises/README.md, #588). *)
Definition mma_tf32_not_subnormalb raw :=
  match floating_classify Binary32 (floating_unpack Binary32 raw) with FloatingSubnormal=>false | _=>true end.
Definition mma_tf32_operandb raw := tf32_wordb raw && floating_finiteb raw && mma_tf32_not_subnormalb raw.

(** The no-subnormal test on the magnitude bits [m = raw mod 2^31]: zero, or at least [2^23]. *)
Lemma mma_tf32_not_subnormalb_magnitude : forall raw,
  mma_tf32_not_subnormalb raw=(raw mod 2^31 =? 0) || (8388608 <=? raw mod 2^31).
Proof.
  intros raw;unfold mma_tf32_not_subnormalb,floating_classify,floating_unpack;cbn [floating_exponent floating_fraction].
  change (floating_fraction_capacity Binary32) with 8388608;change (floating_exponent_capacity Binary32) with 256.
  pose proof (Z.div_mod raw 8388608 ltac:(lia)) as D;pose proof (Z.mod_pos_bound raw 8388608 ltac:(lia)) as F.
  pose proof (Z.div_mod (raw/8388608) 256 ltac:(lia)) as D2;pose proof (Z.mod_pos_bound (raw/8388608) 256 ltac:(lia)) as E.
  assert (M:raw mod 2^31=((raw/8388608) mod 256)*8388608+raw mod 8388608).
  { set (e:=(raw/8388608) mod 256) in *;set (f:=raw mod 8388608) in *;set (q:=raw/8388608/256) in *.
    symmetry;apply Z.mod_unique with (q:=q);[left;change (2^31) with 2147483648;lia|change (2^31) with 2147483648;lia]. }
  rewrite M;set (e:=(raw/8388608) mod 256) in *;set (f:=raw mod 8388608) in *;clearbody e f.
  destruct (Z.eqb_spec e 0) as [E0|E0];[subst e;destruct (Z.eqb_spec f 0);cbn;
    [subst f;reflexivity|destruct (Z.eqb_spec f 0);[lia|];symmetry;apply Z.leb_gt;lia]|].
  assert (N:(e*8388608+f =? 0) || (8388608 <=? e*8388608+f)=true).
  { apply Bool.orb_true_iff;right;apply Z.leb_le;lia. }
  rewrite N;destruct (e =? 256-1);[destruct (f =? 0)|];reflexivity.
Qed.
(** The TF32 rounding of a word is zero or normal exactly when its magnitude bits [m] are below [0x1000]
    (it rounds to zero) or at least [0x7ff000] (it rounds to at least [2^-126]). *)
Theorem tf32_rna_not_subnormal_raw : forall raw,floating_raw_valid Binary32 raw ->
  mma_tf32_not_subnormalb (tf32_rna_word raw)=(raw mod 2^31 <? 4096) || (8384512 <=? raw mod 2^31).
Proof.
  intros raw Valid;rewrite mma_tf32_not_subnormalb_magnitude.
  pose proof (Z.mod_pos_bound raw (2^31) ltac:(lia)) as Mb.
  destruct (tf32_nan_wordb raw) eqn:Nan.
  - rewrite tf32_rna_word_nan by exact Nan.
    unfold tf32_nan_wordb in Nan;rewrite tf32_land_magnitude in Nan;apply Z.ltb_lt in Nan.
    unfold tf32_infinity_bits in Nan;change (tf32_canonical_nan mod 2^31) with 2143289344.
    replace (raw mod 2^31 <? 4096) with false by (symmetry;apply Z.ltb_ge;lia).
    replace (8384512 <=? raw mod 2^31) with true by (symmetry;apply Z.leb_le;lia);reflexivity.
  - rewrite tf32_rna_word_non_nan by assumption.
    unfold tf32_nan_wordb in Nan;rewrite tf32_land_magnitude in Nan;apply Z.ltb_ge in Nan;unfold tf32_infinity_bits in Nan.
    unfold floating_raw_valid in Valid;cbn in Valid;change (2^31) with 2147483648 in *.
    pose proof (Z.div_mod raw 2147483648 ltac:(lia)) as D.
    assert (Q:0<=raw/2147483648<2) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
    set (q:=raw/2147483648) in *;set (m:=raw mod 2147483648) in *.
    pose proof (Z.div_mod (m+4096) 8192 ltac:(lia)) as Dm;pose proof (Z.mod_pos_bound (m+4096) 8192 ltac:(lia)) as Rm.
    assert (Xr:(raw+4096) mod 8192=(m+4096) mod 8192).
    { replace (raw+4096) with ((m+4096)+q*262144*8192) by lia;rewrite Z.mod_add by lia;reflexivity. }
    rewrite Xr.
    assert (Xm:(raw+4096-(m+4096) mod 8192) mod 2147483648=8192*((m+4096)/8192)).
    { symmetry;apply Z.mod_unique with (q:=q);[left|];
        assert (0<=(m+4096)/8192) by (apply Z.div_pos;lia);
        assert ((m+4096)/8192<262144) by (apply Z.div_lt_upper_bound;lia);lia. }
    rewrite Xm;set (k:=(m+4096)/8192) in *.
    destruct (Z.ltb_spec m 4096),(Z.leb_spec 8384512 m),(Z.eqb_spec (8192*k) 0),(Z.leb_spec 8388608 (8192*k));
      cbn;try reflexivity;lia.
Qed.

Local Definition mma_tf32_spec : MmaEnvelope.mma_envelope_spec :=
  {| MmaEnvelope.mma_left_format := Binary32;
     MmaEnvelope.mma_right_format := Binary32;
     MmaEnvelope.mma_acc_format := Binary32;
     MmaEnvelope.mma_left_operandb := mma_tf32_operandb;
     MmaEnvelope.mma_right_operandb := mma_tf32_operandb;
     MmaEnvelope.mma_acc_operandb := floating_finiteb;
     MmaEnvelope.mma_seed_scale := mma_tf32_seed_scale;
     MmaEnvelope.mma_product_scale := 1;
     MmaEnvelope.mma_maximum := mma_tf32_maximum;
     MmaEnvelope.mma_seed_scale_positive := eq_refl |}.

Definition mma_tf32_error := MmaEnvelope.mma_error.

Definition mma_tf32_dot := MmaEnvelope.mma_dot.
Notation Build_mma_tf32_dot := MmaEnvelope.Build_mma_dot.
Notation mma_tf32_left := MmaEnvelope.mma_left.
Notation mma_tf32_right := MmaEnvelope.mma_right.
Notation mma_tf32_accumulator := MmaEnvelope.mma_accumulator.

Definition mma_tf32_decoded := MmaEnvelope.mma_decoded.
Notation Build_mma_tf32_decoded := MmaEnvelope.Build_mma_decoded.
Notation mma_tf32_initial_units := MmaEnvelope.mma_initial_units.
Notation mma_tf32_product_units := MmaEnvelope.mma_product_units.

Definition mma_tf32_products :=
  Eval cbv beta iota delta [MmaEnvelope.mma_unscaled_products MmaEnvelope.mma_unscaled_products_for
    mma_tf32_spec MmaEnvelope.mma_left_format MmaEnvelope.mma_right_format
    MmaEnvelope.mma_left_operandb MmaEnvelope.mma_right_operandb]
  in (MmaEnvelope.mma_unscaled_products mma_tf32_spec).

Lemma mma_tf32_products_cons : forall a lhs b rhs,
  mma_tf32_products (a::lhs) (b::rhs) =
    if mma_tf32_operandb a && mma_tf32_operandb b then
      match floating_finite_units Binary32 a, floating_finite_units Binary32 b,
        mma_tf32_products lhs rhs with
      | Some x, Some y, Some rest => Some (x*y::rest)
      | _, _, _ => None
      end
    else None.
Proof. reflexivity. Qed.

Definition decode_mma_tf32_dot := MmaEnvelope.decode_mma_dot mma_tf32_spec.

Lemma decode_mma_tf32_dot_eq : forall parameters input,
  decode_mma_tf32_dot parameters input =
    if Nat.eqb (length (mma_tf32_left input)) (mma_tf32_inner_dimension parameters) &&
       Nat.eqb (length (mma_tf32_right input)) (mma_tf32_inner_dimension parameters) &&
       floating_finiteb (mma_tf32_accumulator input) then
      match floating_finite_units Binary32 (mma_tf32_accumulator input),
            mma_tf32_products (mma_tf32_left input) (mma_tf32_right input) with
      | Some initial, Some products =>
          Some {| mma_tf32_initial_units := mma_tf32_seed_scale*initial;
                  mma_tf32_product_units := products |}
      | _, _ => None
      end
    else None.
Proof. reflexivity. Qed.

Definition mma_tf32_sum := Eval unfold MmaEnvelope.mma_sum in MmaEnvelope.mma_sum.
Definition mma_tf32_abs_sum := Eval unfold MmaEnvelope.mma_abs_sum in MmaEnvelope.mma_abs_sum.
Definition mma_tf32_ideal := Eval unfold MmaEnvelope.mma_ideal in MmaEnvelope.mma_ideal.
Definition mma_tf32_norm := Eval unfold MmaEnvelope.mma_norm in MmaEnvelope.mma_norm.
Definition mma_tf32_guardb := MmaEnvelope.mma_guardb mma_tf32_spec.

Lemma mma_tf32_guardb_decode : forall parameters input,
  mma_tf32_guardb parameters input =
    match decode_mma_tf32_dot parameters input with
    | Some decoded => mma_tf32_norm decoded + mma_tf32_error parameters (mma_tf32_norm decoded) <=? mma_tf32_maximum
    | None => false
    end.
Proof. reflexivity. Qed.

Lemma mma_tf32_abs_sum_nonnegative : forall terms,0<=mma_tf32_abs_sum terms.
Proof. exact MmaEnvelope.mma_abs_sum_nonnegative. Qed.
Lemma mma_tf32_sum_within : forall terms,Z.abs (mma_tf32_sum terms)<=mma_tf32_abs_sum terms.
Proof. exact MmaEnvelope.mma_sum_within. Qed.
Lemma mma_tf32_sum_app : forall first second,
  mma_tf32_sum (first++second)=mma_tf32_sum first+mma_tf32_sum second.
Proof. exact MmaEnvelope.mma_sum_app. Qed.
Lemma mma_tf32_abs_sum_app : forall first second,
  mma_tf32_abs_sum (first++second)=mma_tf32_abs_sum first+mma_tf32_abs_sum second.
Proof. exact MmaEnvelope.mma_abs_sum_app. Qed.
Lemma mma_tf32_norm_nonnegative : forall decoded,0<=mma_tf32_norm decoded.
Proof. exact MmaEnvelope.mma_norm_nonnegative. Qed.
Theorem mma_tf32_ideal_within_norm : forall decoded,Z.abs (mma_tf32_ideal decoded)<=mma_tf32_norm decoded.
Proof. exact MmaEnvelope.mma_ideal_within_norm. Qed.
Lemma accumulation_error_budget_monotone : forall steps denominator noise first second,
  0<denominator -> first<=second ->
  accumulation_error_budget steps denominator noise first<=accumulation_error_budget steps denominator noise second.
Proof. exact MmaEnvelope.accumulation_error_budget_monotone. Qed.
Theorem mma_tf32_error_monotone : forall parameters first second,
  first<=second -> mma_tf32_error parameters first<=mma_tf32_error parameters second.
Proof. exact MmaEnvelope.mma_error_monotone. Qed.
Theorem mma_tf32_error_nonnegative : forall parameters norm,0<=norm -> 0<=mma_tf32_error parameters norm.
Proof. exact MmaEnvelope.mma_error_nonnegative. Qed.
Theorem mma_tf32_guard_has_headroom : forall parameters input,
  mma_tf32_guardb parameters input=true -> exists decoded,
    decode_mma_tf32_dot parameters input=Some decoded /\
    mma_tf32_norm decoded+mma_tf32_error parameters (mma_tf32_norm decoded)<=mma_tf32_maximum.
Proof. exact (MmaEnvelope.mma_guard_has_headroom mma_tf32_spec). Qed.
Lemma mma_tf32_products_length : forall lhs rhs products,
  mma_tf32_products lhs rhs=Some products -> length products=length lhs /\ length rhs=length lhs.
Proof. exact (MmaEnvelope.mma_products_length mma_tf32_spec). Qed.
Lemma mma_tf32_products_operands : forall lhs rhs products,
  mma_tf32_products lhs rhs=Some products ->
  Forall (fun raw=>mma_tf32_operandb raw=true) lhs /\ Forall (fun raw=>mma_tf32_operandb raw=true) rhs.
Proof. exact (MmaEnvelope.mma_products_operands mma_tf32_spec). Qed.
Theorem decoded_mma_tf32_inputs_supported : forall parameters input decoded,
  decode_mma_tf32_dot parameters input=Some decoded ->
  length (mma_tf32_left input)=mma_tf32_inner_dimension parameters /\
  length (mma_tf32_right input)=mma_tf32_inner_dimension parameters /\
  floating_finiteb (mma_tf32_accumulator input)=true /\
  Forall (fun raw=>mma_tf32_operandb raw=true) (mma_tf32_left input) /\
  Forall (fun raw=>mma_tf32_operandb raw=true) (mma_tf32_right input).
Proof. exact (MmaEnvelope.decoded_mma_inputs_supported mma_tf32_spec). Qed.

(** The relation one native result must satisfy for an accepted input. *)
Definition mma_tf32_output_envelope := MmaEnvelope.mma_output_envelope mma_tf32_spec.
Definition mma_tf32_output_check := MmaEnvelope.mma_output_check mma_tf32_spec.

Theorem mma_tf32_output_check_spec : forall parameters input actual,
  mma_tf32_output_check parameters input actual=true <-> mma_tf32_output_envelope parameters input actual.
Proof. exact (MmaEnvelope.mma_output_check_spec mma_tf32_spec). Qed.

(** ** Device premise
    A hardware instance supplies this instruction-level relation for every
    accepted input. It is a definition, never an axiom: every theorem that uses
    it takes it as an explicit hypothesis. The relation constrains each scalar
    output only by its exact ideal and norm; it fixes no accumulation order,
    internal width or rounding inside the instruction. *)
Definition mma_tf32_numerical_conformance := MmaEnvelope.mma_numerical_conformance mma_tf32_spec.
Theorem conforming_mma_tf32_result_checked : forall parameters native input actual,
  mma_tf32_numerical_conformance parameters native -> mma_tf32_guardb parameters input=true ->
  native input actual -> mma_tf32_output_check parameters input actual=true.
Proof. exact (MmaEnvelope.conforming_mma_result_checked mma_tf32_spec). Qed.

(** ** Chained instructions
    A K-term contraction runs [length steps] instructions; each seeds the next.
    The error against the exact ideal of all terms composes into one
    accumulation budget of [length steps * allowances] steps over the complete
    norm, whatever order or rounding the hardware uses inside each instruction. *)
Inductive mma_tf32_chain parameters : Z -> list (list Z*list Z) -> Z -> Prop :=
| MmaTf32ChainDone : forall seed,mma_tf32_chain parameters seed [] seed
| MmaTf32ChainStep : forall seed lhs rhs middle rest final,
    mma_tf32_output_envelope parameters {|mma_tf32_left:=lhs;mma_tf32_right:=rhs;mma_tf32_accumulator:=seed|} middle ->
    mma_tf32_chain parameters middle rest final ->
    mma_tf32_chain parameters seed ((lhs,rhs)::rest) final.
(** Exact product units of every step, in step order. *)
Definition mma_tf32_chain_products :=
  Eval unfold MmaEnvelope.mma_chain_products in (MmaEnvelope.mma_chain_products mma_tf32_spec).

Lemma mma_tf32_chain_products_cons : forall lhs rhs rest,
  mma_tf32_chain_products ((lhs,rhs)::rest) =
    match mma_tf32_products lhs rhs, mma_tf32_chain_products rest with
    | Some here, Some later => Some (here++later)
    | _, _ => None
    end.
Proof. reflexivity. Qed.

Local Lemma mma_tf32_chain_spec : forall parameters seed steps final,
  mma_tf32_chain parameters seed steps final ->
  MmaEnvelope.mma_chain mma_tf32_spec parameters seed steps final.
Proof.
  intros parameters seed steps final Chain.
  induction Chain;[constructor|econstructor;eassumption].
Qed.

Lemma mma_tf32_chain_general : forall parameters seed steps final,
  mma_tf32_chain parameters seed steps final ->
  forall products count ideal norm seed_units,
  mma_tf32_chain_products steps=Some products ->
  floating_finite_units Binary32 seed=Some seed_units ->
  0<=norm -> Z.abs ideal+mma_tf32_abs_sum products<=norm ->
  Z.abs (mma_tf32_seed_scale*seed_units-ideal)<=
    accumulation_error_budget (count*mma_tf32_rounding_allowances parameters)
      (mma_tf32_denominator parameters) (mma_tf32_flush_noise parameters) norm ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-(ideal+mma_tf32_sum products))<=
    accumulation_error_budget ((count+length steps)*mma_tf32_rounding_allowances parameters)
      (mma_tf32_denominator parameters) (mma_tf32_flush_noise parameters) norm.
Proof.
  intros parameters seed steps final Chain.
  exact (MmaEnvelope.mma_chain_general mma_tf32_spec parameters
    seed steps final (mma_tf32_chain_spec _ _ _ _ Chain)).
Qed.
Theorem mma_tf32_chain_error : forall parameters seed steps final products seed_units,
  mma_tf32_chain parameters seed steps final ->
  mma_tf32_chain_products steps=Some products ->
  floating_finite_units Binary32 seed=Some seed_units ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-(mma_tf32_seed_scale*seed_units+mma_tf32_sum products))<=
    accumulation_error_budget (length steps*mma_tf32_rounding_allowances parameters)
      (mma_tf32_denominator parameters) (mma_tf32_flush_noise parameters)
      (Z.abs (mma_tf32_seed_scale*seed_units)+mma_tf32_abs_sum products).
Proof.
  intros parameters seed steps final products seed_units Chain.
  exact (MmaEnvelope.mma_chain_error mma_tf32_spec parameters
    seed steps final products seed_units (mma_tf32_chain_spec _ _ _ _ Chain)).
Qed.

(** A conforming native instruction applied to a guarded chain yields a chain. *)
Theorem conforming_mma_tf32_chain_step : forall parameters native seed lhs rhs middle rest final,
  mma_tf32_numerical_conformance parameters native ->
  mma_tf32_guardb parameters {|mma_tf32_left:=lhs;mma_tf32_right:=rhs;mma_tf32_accumulator:=seed|}=true ->
  native {|mma_tf32_left:=lhs;mma_tf32_right:=rhs;mma_tf32_accumulator:=seed|} middle ->
  mma_tf32_chain parameters middle rest final ->
  mma_tf32_chain parameters seed ((lhs,rhs)::rest) final.
Proof. intros;econstructor;[eapply H;eassumption|assumption]. Qed.

(** Source and native results meet at the same exact ideal. *)
Theorem mma_tf32_source_endpoint_budget : forall ideal reference actual source_error native_error,
  Z.abs (mma_tf32_seed_scale*reference-ideal)<=source_error ->
  Z.abs (mma_tf32_seed_scale*actual-ideal)<=native_error ->
  Z.abs (reference-actual)<=budget_ceil (source_error+native_error) mma_tf32_seed_scale.
Proof. exact (MmaEnvelope.mma_source_endpoint_budget mma_tf32_spec). Qed.

(** A failed guard keeps the exact source result. *)
Definition mma_tf32_guarded_result := MmaEnvelope.mma_guarded_result mma_tf32_spec.
Theorem mma_tf32_fallback_exact : forall parameters input reference actual,
  mma_tf32_guardb parameters input=false ->
  mma_tf32_guarded_result parameters input reference actual -> actual=reference.
Proof. exact (MmaEnvelope.mma_fallback_exact mma_tf32_spec). Qed.
