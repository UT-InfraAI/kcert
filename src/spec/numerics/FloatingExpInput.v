(** * Raw FP32 guards and real values for the software-exp source domain. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Floats.SpecFloat Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingPositiveBits FloatingExpSoftware FloatingExpGuarded
 FloatingNumericalBudget FloatingCompute FloatingResult.
From Kcert.Spec.numerics Require Import FloatingUnits FloatingArithmetic FloatingComputeBridge FlocqBridge.
Open Scope R_scope.
Definition fp32_word_real raw := reference_real Binary32 (reference_from_bits Binary32 raw).
Lemma fp32_positive_reference : forall raw,(0<=raw<2139095040)%Z ->
 reference_finite Binary32 (reference_from_bits Binary32 raw)=true /\
 fp32_word_real raw=IZR (fp32_positive_units raw)*bpow radix2 (-149)%Z.
Proof.
 intros raw Range;exact (finite_units_reference Binary32 raw (fp32_positive_units raw)
   (fp32_positive_units_decode raw Range)).
Qed.
Theorem fp32_positive_real_increasing : forall first last,
 (0<=first<last /\ last<2139095040)%Z -> fp32_word_real first<fp32_word_real last.
Proof.
 intros first last Range.
 destruct (fp32_positive_reference first ltac:(lia)) as [FirstFinite First].
 destruct (fp32_positive_reference last ltac:(lia)) as [LastFinite Last].
 rewrite First,Last;apply Rmult_lt_compat_r;[apply bpow_gt_0|].
 apply IZR_lt;apply fp32_positive_units_increasing;lia.
Qed.
Theorem fp32_positive_real_nondecreasing : forall first last,
 (0<=first<=last /\ last<2139095040)%Z -> fp32_word_real first<=fp32_word_real last.
Proof.
 intros first last Range;destruct (Z.eq_dec first last);[subst;lra|].
 left;apply fp32_positive_real_increasing;lia.
Qed.
Lemma fp32_positive_real_nonnegative : forall raw,(0<=raw<2139095040)%Z -> 0<=fp32_word_real raw.
Proof.
 intros raw Range;pose proof (fp32_positive_real_nondecreasing 0 raw ltac:(lia)) as Order.
 change (0<=fp32_word_real raw) in Order;assumption.
Qed.
Theorem fp32_signed_magnitude_reference : forall raw,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 (0<=raw mod 2147483648<2139095040)%Z /\
 reference_finite Binary32 (reference_from_bits Binary32 (raw mod 2147483648))=true /\
 fp32_word_real raw=(if Z.leb 2147483648 raw then -fp32_word_real (raw mod 2147483648)
                    else fp32_word_real (raw mod 2147483648)) /\
 fp32_word_real (raw mod 2147483648)=Rabs (fp32_word_real raw).
Proof.
 intros raw Valid Finite.
 destruct (finite_units_complete Binary32 raw Valid Finite) as [raw_units RawUnits].
 pose proof (fp32_signed_units_decode raw Valid) as Signed.
 destruct (floating_finite_units Binary32 (raw mod 2147483648)) as [magnitude_units|] eqn:MagnitudeUnits;
   rewrite RawUnits in Signed;[|discriminate].
 inversion Signed as [Units].
 pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)) as MagnitudeRange.
 pose proof (fp32_positive_units_decode_all (raw mod 2147483648) MagnitudeRange) as Classification.
 rewrite MagnitudeUnits in Classification.
 destruct (Z.ltb (raw mod 2147483648) 2139095040) eqn:FiniteMagnitude;[|discriminate].
 apply Z.ltb_lt in FiniteMagnitude.
 destruct (finite_units_reference Binary32 raw raw_units RawUnits) as [RawFinite RawReal].
 destruct (finite_units_reference Binary32 (raw mod 2147483648) magnitude_units MagnitudeUnits)
   as [MagnitudeFinite MagnitudeReal].
 assert (Real:fp32_word_real raw=(if Z.leb 2147483648 raw then -fp32_word_real (raw mod 2147483648)
                                else fp32_word_real (raw mod 2147483648))).
 { unfold fp32_word_real;rewrite RawReal,MagnitudeReal,Units.
   destruct (Z.leb 2147483648 raw);cbn;[rewrite opp_IZR;ring|reflexivity]. }
 assert (Positive:0<=fp32_word_real (raw mod 2147483648)) by (apply fp32_positive_real_nonnegative;lia).
 repeat split;try assumption;try lia.
 rewrite Real;destruct (Z.leb 2147483648 raw);rewrite ?Rabs_Ropp,Rabs_pos_eq by assumption;reflexivity.
Qed.
Lemma fp32_exp_finite_not_nan : forall raw,
 floating_raw_valid Binary32 raw -> reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 floating_nanb Binary32 raw=false.
Proof.
 intros raw Valid Finite;destruct (finite_units_complete Binary32 raw Valid Finite) as [units Units].
 pose proof (floating_finite_units_not_nan _ _ _ Units) as NotNaN.
 destruct (floating_nanb Binary32 raw) eqn:NaN;[apply floating_nanb_spec in NaN;contradiction|reflexivity].
Qed.
Lemma fp32_finite_magnitude_reference : forall raw,
 floating_raw_valid Binary32 raw -> (raw mod 2147483648<2139095040)%Z ->
 reference_finite Binary32 (reference_from_bits Binary32 raw)=true.
Proof.
 intros raw Valid Range.
 pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia)) as Magnitude.
 pose proof (fp32_signed_units_decode raw Valid) as Decode.
 rewrite (fp32_positive_units_decode (raw mod 2147483648) ltac:(lia)) in Decode.
 exact (proj1 (finite_units_reference Binary32 raw _ Decode)).
Qed.
Lemma fp32_positive_scale_real : forall raw shift,
 (0<=raw<2139095040)%Z -> (0<=shift<raw/8388608)%Z ->
 fp32_word_real (fp32_positive_scale_word raw shift)*IZR (2^shift)=fp32_word_real raw.
Proof.
 intros raw shift Raw Shift.
 destruct (fp32_positive_reference raw Raw) as [RawFinite RawReal].
 destruct (fp32_positive_reference (fp32_positive_scale_word raw shift)
   (fp32_positive_scale_range raw shift Raw Shift)) as [ScaledFinite ScaledReal].
 pose proof (fp32_positive_scale_units raw shift Shift) as Units.
 rewrite ScaledReal,RawReal,<-Units,mult_IZR;ring.
Qed.
Lemma fp32_reference_real_round : forall value,
 reference_round Binary32 NearestEven (fp32_word_real value)=fp32_word_real value.
Proof.
 intros value;unfold reference_round,fp32_word_real,reference_real.
 apply round_generic;[apply BinarySingleNaN.valid_rnd_round_mode|apply Binary.generic_format_B2R].
Qed.
Lemma fp32_exp_tiny_value : fp32_word_real 897581056%Z=1/1048576.
Proof.
 unfold fp32_word_real;rewrite <-compute_decode_real.
 change (8388608*bpow radix2 (-43)%Z=1/1048576).
 change (bpow radix2 (-43)%Z) with (/8796093022208);field.
Qed.
Lemma fp32_exp_positive_cutoff_value : fp32_word_real 1118961664%Z=89.
Proof.
 unfold fp32_word_real;rewrite <-compute_decode_real.
 change (11665408*bpow radix2 (-17)%Z=89).
 change (bpow radix2 (-17)%Z) with (/131072);field.
Qed.
Lemma fp32_exp_negative_cutoff_value : fp32_word_real 1120927744%Z=104.
Proof.
 unfold fp32_word_real;rewrite <-compute_decode_real.
 change (13631488*bpow radix2 (-17)%Z=104).
 change (bpow radix2 (-17)%Z) with (/131072);field.
Qed.
Lemma fp32_exp_scale_value : fp32_word_real 1006632960%Z=1/128.
Proof.
 unfold fp32_word_real;rewrite <-compute_decode_real.
 change (8388608*bpow radix2 (-30)%Z=1/128).
 change (bpow radix2 (-30)%Z) with (/1073741824);field.
Qed.
Theorem fp32_exp_seventh_scale : forall magnitude reduced,
 (897581056<=magnitude<1120927744)%Z ->
 floating_compute_binary Binary32 NearestEven ComputeMultiply magnitude 1006632960=Some reduced ->
 reference_finite Binary32 (reference_from_bits Binary32 reduced)=true /\
 fp32_word_real reduced=fp32_word_real magnitude/128 /\
 0<=fp32_word_real reduced<=13/16.
Proof.
 intros magnitude reduced Range Computed.
 assert (Raw:(0<=magnitude<2139095040)%Z) by lia.
 assert (Exponent:(0<=7<magnitude/8388608)%Z).
 { assert (Lower:(107<=magnitude/8388608)%Z) by (apply Z.div_le_lower_bound;lia);lia. }
 pose proof (fp32_positive_scale_real magnitude 7 Raw Exponent) as Scaled.
 change (fp32_word_real (fp32_positive_scale_word magnitude 7)*128=fp32_word_real magnitude) in Scaled.
 assert (Value:fp32_word_real magnitude/128=fp32_word_real (fp32_positive_scale_word magnitude 7)) by lra.
 assert (Bounds:0<=fp32_word_real magnitude<=104).
 { split;[apply fp32_positive_real_nonnegative;assumption|].
   rewrite <-fp32_exp_negative_cutoff_value;apply fp32_positive_real_nondecreasing;lia. }
 assert (ScaleExact:reference_round Binary32 NearestEven (fp32_word_real magnitude/128)=fp32_word_real magnitude/128).
 { rewrite Value;apply fp32_reference_real_round. }
 assert (Head:reference_below_overflow Binary32 NearestEven (fp32_word_real magnitude/128)=true).
 { unfold reference_below_overflow;rewrite ScaleExact;apply Rlt_bool_true.
   rewrite Rabs_pos_eq by lra.
   change (fp32_word_real magnitude/128<340282366920938463463374607431768211456);lra. }
 destruct (fp32_positive_reference magnitude Raw) as [MagnitudeFinite MagnitudeReal].
 assert (ScaleFinite:reference_finite Binary32 (reference_from_bits Binary32 1006632960)=true)
   by (vm_compute;reflexivity).
 rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Computed.
 apply floating_binary_decoded in Computed.
 pose proof (reference_multiply_finite Binary32 NearestEven (reference_from_bits Binary32 magnitude)
   (reference_from_bits Binary32 1006632960) MagnitudeFinite ScaleFinite) as Exact.
 pose proof fp32_exp_scale_value as ScaleValue;unfold fp32_word_real in ScaleValue.
 unfold fp32_word_real in Value,Bounds,ScaleExact,Head |- *.
 rewrite ScaleValue in Exact.
 replace (reference_real Binary32 (reference_from_bits Binary32 magnitude)*(1/128)) with
   (reference_real Binary32 (reference_from_bits Binary32 magnitude)/128) in Exact by field.
 destruct (Exact Head) as [Result ResultFinite].
 rewrite <-Computed in Result,ResultFinite.
 rewrite ScaleExact in Result;split;[assumption|split;[assumption|lra]].
Qed.
