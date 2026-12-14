From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget FloatingCompute FloatingConversions
  FloatingOps FloatingResult Scalar RuntimeBinding ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding TypedStorage.
Import ListNotations.
Open Scope Z_scope.

Definition raw_class f raw := floating_classify f (floating_unpack f raw).
Definition fp_value f raw := {| typed_storage_kind := FloatingStorage f; typed_storage_bits := raw |}.

Example binary16_positive_zero : raw_class Binary16 0 = FloatingZero.
Proof. vm_compute. reflexivity. Qed.
Example binary16_negative_zero : raw_class Binary16 32768 = FloatingZero.
Proof. vm_compute. reflexivity. Qed.
Example binary16_zero_signs : floating_sign (floating_unpack Binary16 0) = false /\
  floating_sign (floating_unpack Binary16 32768) = true.
Proof. vm_compute. auto. Qed.
Example binary16_smallest_subnormal : raw_class Binary16 1 = FloatingSubnormal.
Proof. vm_compute. reflexivity. Qed.
Example binary16_largest_subnormal : raw_class Binary16 1023 = FloatingSubnormal.
Proof. vm_compute. reflexivity. Qed.
Example binary16_smallest_normal : raw_class Binary16 1024 = FloatingNormal.
Proof. vm_compute. reflexivity. Qed.
Example binary16_one : floating_unpack Binary16 15360 =
  {| floating_sign := false; floating_exponent := 15; floating_fraction := 0 |}.
Proof. vm_compute. reflexivity. Qed.
Example binary16_largest_finite : raw_class Binary16 31743 = FloatingNormal.
Proof. vm_compute. reflexivity. Qed.
Example binary16_positive_infinity : raw_class Binary16 31744 = FloatingInfinity.
Proof. vm_compute. reflexivity. Qed.
Example binary16_negative_infinity : raw_class Binary16 64512 = FloatingInfinity.
Proof. vm_compute. reflexivity. Qed.
Example binary16_signaling_nan_bits : raw_class Binary16 31745 = FloatingNaN.
Proof. vm_compute. reflexivity. Qed.
Example binary16_quiet_nan_bits : raw_class Binary16 32257 = FloatingNaN.
Proof. vm_compute. reflexivity. Qed.
Example binary16_nan_sign_payload : floating_unpack Binary16 65025 =
  {| floating_sign := true; floating_exponent := 31; floating_fraction := 513 |}.
Proof. vm_compute. reflexivity. Qed.
Example binary16_reject_negative : floating_raw_validb Binary16 (-1) = false.
Proof. vm_compute. reflexivity. Qed.
Example binary16_reject_overflow : floating_raw_validb Binary16 65536 = false.
Proof. vm_compute. reflexivity. Qed.
Example binary16_accept_last_bits : floating_raw_validb Binary16 65535 = true.
Proof. vm_compute. reflexivity. Qed.

Example binary32_positive_zero : raw_class Binary32 0 = FloatingZero.
Proof. vm_compute. reflexivity. Qed.
Example binary32_negative_zero : raw_class Binary32 2147483648 = FloatingZero.
Proof. vm_compute. reflexivity. Qed.
Example binary32_smallest_subnormal : raw_class Binary32 1 = FloatingSubnormal.
Proof. vm_compute. reflexivity. Qed.
Example binary32_largest_subnormal : raw_class Binary32 8388607 = FloatingSubnormal.
Proof. vm_compute. reflexivity. Qed.
Example binary32_smallest_normal : raw_class Binary32 8388608 = FloatingNormal.
Proof. vm_compute. reflexivity. Qed.
Example binary32_one : floating_unpack Binary32 1065353216 =
  {| floating_sign := false; floating_exponent := 127; floating_fraction := 0 |}.
Proof. vm_compute. reflexivity. Qed.
Example binary32_largest_finite : raw_class Binary32 2139095039 = FloatingNormal.
Proof. vm_compute. reflexivity. Qed.
Example binary32_positive_infinity : raw_class Binary32 2139095040 = FloatingInfinity.
Proof. vm_compute. reflexivity. Qed.
Example binary32_negative_infinity : raw_class Binary32 4286578688 = FloatingInfinity.
Proof. vm_compute. reflexivity. Qed.
Example binary32_signaling_nan_bits : raw_class Binary32 2139095041 = FloatingNaN.
Proof. vm_compute. reflexivity. Qed.
Example binary32_quiet_nan_bits : raw_class Binary32 2143289345 = FloatingNaN.
Proof. vm_compute. reflexivity. Qed.
Example binary32_nan_sign_payload : floating_unpack Binary32 4290772993 =
  {| floating_sign := true; floating_exponent := 255; floating_fraction := 4194305 |}.
Proof. vm_compute. reflexivity. Qed.
Example binary32_reject_negative : floating_raw_validb Binary32 (-1) = false.
Proof. vm_compute. reflexivity. Qed.
Example binary32_reject_overflow : floating_raw_validb Binary32 4294967296 = false.
Proof. vm_compute. reflexivity. Qed.
Example binary32_accept_last_bits : floating_raw_validb Binary32 4294967295 = true.
Proof. vm_compute. reflexivity. Qed.

Example binary16_little_nan_bytes : typed_storage_encode LittleEndian (fp_value Binary16 65025) = [1;254].
Proof. vm_compute. reflexivity. Qed.
Example binary16_big_nan_bytes : typed_storage_encode BigEndian (fp_value Binary16 65025) = [254;1].
Proof. vm_compute. reflexivity. Qed.
Example binary32_negative_zero_bytes : typed_storage_encode LittleEndian (fp_value Binary32 2147483648) = [0;0;0;128].
Proof. vm_compute. reflexivity. Qed.
Example binary32_nan_payload_decode : typed_storage_decode LittleEndian (FloatingStorage Binary32) [1;0;192;255] =
  Some (fp_value Binary32 4290772993).
Proof. vm_compute. reflexivity. Qed.
Example binary32_big_nan_payload_decode : typed_storage_decode BigEndian (FloatingStorage Binary32) [255;192;0;1] =
  Some (fp_value Binary32 4290772993).
Proof. vm_compute. reflexivity. Qed.
Example reject_short_float : typed_storage_decode LittleEndian (FloatingStorage Binary16) [0] = None.
Proof. vm_compute. reflexivity. Qed.
Example reject_long_float : typed_storage_decode LittleEndian (FloatingStorage Binary16) [0;0;0] = None.
Proof. vm_compute. reflexivity. Qed.
Example reject_negative_byte : typed_storage_decode LittleEndian (FloatingStorage Binary16) [0;-1] = None.
Proof. vm_compute. reflexivity. Qed.
Example reject_large_byte : typed_storage_decode LittleEndian (FloatingStorage Binary32) [0;0;0;256] = None.
Proof. vm_compute. reflexivity. Qed.
Example equal_sizes_preserve_types : typed_storage_bytes (IntegerStorage Store32) = typed_storage_bytes (FloatingStorage Binary32) /\
  IntegerStorage Store32 <> FloatingStorage Binary32.
Proof. split; [reflexivity|discriminate]. Qed.
Example integer_codec_compatibility : typed_storage_decode LittleEndian (IntegerStorage Store32) [255;255;255;255] =
  Some {| typed_storage_kind := IntegerStorage Store32; typed_storage_bits := 4294967295 |}.
Proof. vm_compute. reflexivity. Qed.

Example universal_binary16_byte_roundtrip : forall raw,
  floating_raw_valid Binary16 raw ->
  typed_storage_decode LittleEndian (FloatingStorage Binary16) (typed_storage_encode LittleEndian (fp_value Binary16 raw)) =
  Some (fp_value Binary16 raw).
Proof. intros raw H. apply typed_storage_decode_encode. exact H. Qed.
Example universal_binary32_byte_roundtrip : forall raw,
  floating_raw_valid Binary32 raw ->
  typed_storage_decode BigEndian (FloatingStorage Binary32) (typed_storage_encode BigEndian (fp_value Binary32 raw)) =
  Some (fp_value Binary32 raw).
Proof. intros raw H. apply typed_storage_decode_encode. exact H. Qed.

(** Exercise the two special encodings before they have IR format tags. *)
Section DescriptorRegression.
  Local Definition e4m3fn :=
    Build_floating_format_descriptor 4 3 7 SpecialFiniteOneNaN (Some 127).
  Local Definition e2m1 :=
    Build_floating_format_descriptor 2 1 1 SpecialFiniteOnly None.

  Example finite_descriptors_valid :
    floating_descriptor_valid e4m3fn /\ floating_descriptor_valid e2m1.
  Proof. vm_compute; repeat split; try discriminate; lia. Qed.

  Example e4m3fn_top_exponent :
    map (floating_finite_units_desc e4m3fn) [120;126;127;248;254;255] =
      [Some 131072;Some 229376;None;Some (-131072);Some (-229376);None].
  Proof. reflexivity. Qed.

  Example e2m1_all_words :
    map (floating_finite_units_desc e2m1) [-1;0;1;2;3;4;5;6;7;8;9;10;11;12;13;14;15;16] =
      [None;Some 0;Some 1;Some 2;Some 3;Some 4;Some 6;Some 8;Some 12;
       Some 0;Some (-1);Some (-2);Some (-3);Some (-4);Some (-6);Some (-8);Some (-12);None].
  Proof. reflexivity. Qed.

  Local Definition from_f32 dst raw :=
    (floating_compute_format_sat_desc (floating_format_desc Binary32) dst NearestEven false raw,
     floating_compute_format_sat_desc (floating_format_desc Binary32) dst NearestEven true raw).

  (** Each pair gives the ordinary and satfinite results. 464 is the midpoint
      between 448 and the reserved E4M3FN word. RNE chooses the even 448. *)
  Example f32_to_e4m3fn_limit :
    map (from_f32 e4m3fn)
      [0x43e00000; 0x43e08000; 0x43e80000; 0x43f00000; 0xc3f00000] = (* 448, 449, 464, ±480 *)
      [(Some 126, Some 126); (Some 126, Some 126); (Some 126, Some 126);
       (Some 127, Some 126); (Some 127, Some 254)].
  Proof. vm_compute. reflexivity. Qed.

  Example f32_to_e4m3fn_special :
    map (from_f32 e4m3fn) [0x7f800000; 0xff800000; 0xffc00001] =
      [(Some 127, Some 126); (Some 127, Some 254); (Some 127, Some 127)].
  Proof. vm_compute. reflexivity. Qed.

  Example f32_to_e2m1_limit :
    map (from_f32 e2m1) [0x40c00000; 0x40e00000; 0xc0e00000] = (* 6, 7, -7 *)
      [(Some 7, Some 7); (Some 7, Some 7); (Some 15, Some 15)].
  Proof. vm_compute. reflexivity. Qed.

  (** Finite-only destinations encode a NaN input as positive zero under both policies. *)
  Example f32_to_e2m1_special :
    map (from_f32 e2m1) [0x7f800000; 0xff800000; 0xffc00001] =
      [(Some 7, Some 7); (Some 15, Some 15); (Some 0, Some 0)].
  Proof. vm_compute. reflexivity. Qed.

  (** The least subnormals are 2^-9 and 2^-1. Half a unit rounds to even zero. *)
  Example finite_format_underflow :
    map (from_f32 e4m3fn) [0x3b000000; 0x3a800000; 0xba800000] =
      [(Some 1, Some 1); (Some 0, Some 0); (Some 128, Some 128)] /\
    map (from_f32 e2m1) [0x3f000000; 0x3e800000; 0xbe800000] =
      [(Some 1, Some 1); (Some 0, Some 0); (Some 8, Some 8)].
  Proof. vm_compute. split; reflexivity. Qed.

  (** Exercise the small encodings as conversion sources, including both
      signs of the top E4M3FN NaN and every E2M1 word. *)
  Local Definition via_f32 d raw :=
    match floating_compute_format_desc d (floating_format_desc Binary32) NearestEven raw with
    | Some wide => floating_compute_format_desc (floating_format_desc Binary32) d NearestEven wide
    | None => None
    end.

  Example finite_format_round_trips :
    map (via_f32 e4m3fn) [120; 126; 127; 248; 254; 255] =
      map (@Some Z) [120; 126; 127; 248; 254; 127] /\
    let words := map Z.of_nat (seq 0 16) in
    map (via_f32 e2m1) words = map (@Some Z) words.
  Proof. vm_compute. split; reflexivity. Qed.

  (** With a single IEEE exponent bit the only finite nonzero magnitude is
      subnormal. At 1.5 the even neighbor is outside the format. *)
  Local Definition subnormal_ieee :=
    Build_floating_format_descriptor 1 1 0 SpecialIEEE (Some 3).

  Example subnormal_only_ieee_limit :
    floating_descriptor_valid subnormal_ieee /\
    map (from_f32 subnormal_ieee) [0x3f800000; 0x3fc00000; 0xbfc00000] =
      [(Some 1, Some 1); (Some 2, Some 1); (Some 6, Some 5)] /\
    floating_compute_format_desc (floating_format_desc Binary32) subnormal_ieee
      TowardZero 0x3fc00000 = Some 1.
  Proof. vm_compute. repeat split; try discriminate; lia. Qed.
End DescriptorRegression.

Local Definition convert_bits src dst sat raw :=
  eval_floating Index64 (FloatConvert src dst NearestEven sat) [FloatingBinding (FloatBits src raw)].

Example float_convert_round_trip :
  match convert_bits Binary16 Binary32 false 1 with
  | Returned (FloatingBinding (FloatBits f raw)) => convert_bits f Binary16 true raw
  | outcome => outcome
  end = Returned (FloatingBinding (FloatBits Binary16 1)).
Proof. vm_compute. reflexivity. Qed.

Example float_convert_ieee_overflow :
  convert_bits Binary32 Binary16 false 0x477ff000 = Returned (FloatingBinding (FloatBits Binary16 0x7c00)) /\
  convert_bits Binary32 Binary16 true 0x477ff000 = Returned (FloatingBinding (FloatBits Binary16 0x7bff)) /\
  convert_bits Binary32 Binary16 true 0xff800000 = Returned (FloatingBinding (FloatBits Binary16 0xfbff)).
Proof. vm_compute. repeat split. Qed.

Example float_convert_nan_congruence : forall sat,
  convert_bits Binary32 Binary16 sat 0x7f800001 = convert_bits Binary32 Binary16 sat 0xffc00001.
Proof.
  intros sat. apply eval_floating_convert_congruent, floating_result_equivb_spec.
  vm_compute. reflexivity.
Qed.
