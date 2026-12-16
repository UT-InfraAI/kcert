(** Boundary checks for comparison, rounding, and conversion poison. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingMode FloatingConversions FloatingResult FloatingValue.
Import ListNotations.
Open Scope Z_scope.


Example all_predicates_equal : map (fun predicate => floating_compute_compare Binary16 predicate 15360 15360) [FloatAlwaysFalse; FloatOrderedEqual; FloatOrderedGreater; FloatOrderedGreaterEqual; FloatOrderedLess; FloatOrderedLessEqual; FloatOrderedNotEqual; FloatOrdered; FloatUnorderedEqual; FloatUnorderedGreater; FloatUnorderedGreaterEqual; FloatUnorderedLess; FloatUnorderedLessEqual; FloatUnorderedNotEqual; FloatUnordered; FloatAlwaysTrue] = [Some false; Some true; Some false; Some true; Some false; Some true; Some false; Some true; Some true; Some false; Some true; Some false; Some true; Some false; Some false; Some true].
Proof. vm_compute. reflexivity. Qed.

Example all_predicates_less : map (fun predicate => floating_compute_compare Binary16 predicate 15360 16384) [FloatAlwaysFalse; FloatOrderedEqual; FloatOrderedGreater; FloatOrderedGreaterEqual; FloatOrderedLess; FloatOrderedLessEqual; FloatOrderedNotEqual; FloatOrdered; FloatUnorderedEqual; FloatUnorderedGreater; FloatUnorderedGreaterEqual; FloatUnorderedLess; FloatUnorderedLessEqual; FloatUnorderedNotEqual; FloatUnordered; FloatAlwaysTrue] = [Some false; Some false; Some false; Some false; Some true; Some true; Some true; Some true; Some false; Some false; Some false; Some true; Some true; Some true; Some false; Some true].
Proof. vm_compute. reflexivity. Qed.

Example all_predicates_greater : map (fun predicate => floating_compute_compare Binary16 predicate 16384 15360) [FloatAlwaysFalse; FloatOrderedEqual; FloatOrderedGreater; FloatOrderedGreaterEqual; FloatOrderedLess; FloatOrderedLessEqual; FloatOrderedNotEqual; FloatOrdered; FloatUnorderedEqual; FloatUnorderedGreater; FloatUnorderedGreaterEqual; FloatUnorderedLess; FloatUnorderedLessEqual; FloatUnorderedNotEqual; FloatUnordered; FloatAlwaysTrue] = [Some false; Some false; Some true; Some true; Some false; Some false; Some true; Some true; Some false; Some true; Some true; Some false; Some false; Some true; Some false; Some true].
Proof. vm_compute. reflexivity. Qed.

Example all_predicates_nan : map (fun predicate => floating_compute_compare Binary16 predicate 31745 15360) [FloatAlwaysFalse; FloatOrderedEqual; FloatOrderedGreater; FloatOrderedGreaterEqual; FloatOrderedLess; FloatOrderedLessEqual; FloatOrderedNotEqual; FloatOrdered; FloatUnorderedEqual; FloatUnorderedGreater; FloatUnorderedGreaterEqual; FloatUnorderedLess; FloatUnorderedLessEqual; FloatUnorderedNotEqual; FloatUnordered; FloatAlwaysTrue] = [Some false; Some false; Some false; Some false; Some false; Some false; Some false; Some false; Some true; Some true; Some true; Some true; Some true; Some true; Some true; Some true].
Proof. vm_compute. reflexivity. Qed.

Example opposite_zero_equal : floating_compute_compare Binary32 FloatOrderedEqual 0 2147483648 = Some true.
Proof. vm_compute. reflexivity. Qed.

Example infinities_ordered : floating_compute_compare Binary16 FloatOrderedLess 64512 31744 = Some true.
Proof. vm_compute. reflexivity. Qed.

Example invalid_compare : floating_compute_compare Binary16 FloatAlwaysTrue 65536 0 = None.
Proof. vm_compute. reflexivity. Qed.

Example extend_one : floating_compute_format Binary16 Binary32 NearestEven 15360 = Some 1065353216.
Proof. vm_compute. reflexivity. Qed.

Example extend_negative_zero : floating_compute_format Binary16 Binary32 NearestEven 32768 = Some 2147483648.
Proof. vm_compute. reflexivity. Qed.

Example extend_subnormal : floating_compute_format Binary16 Binary32 NearestEven 1 = Some 864026624.
Proof. vm_compute. reflexivity. Qed.

Example extend_infinity : floating_compute_format Binary16 Binary32 NearestEven 31744 = Some 2139095040.
Proof. vm_compute. reflexivity. Qed.

Example extend_nan : floating_compute_format Binary16 Binary32 NearestEven 65025 = Some 2143289344.
Proof. vm_compute. reflexivity. Qed.

Example narrow_tie_even : floating_compute_format Binary32 Binary16 NearestEven 1065357312 = Some 15360.
Proof. vm_compute. reflexivity. Qed.

Example narrow_tie_up : floating_compute_format Binary32 Binary16 TowardPositive 1065357312 = Some 15361.
Proof. vm_compute. reflexivity. Qed.

Example narrow_underflow_even : floating_compute_format Binary32 Binary16 NearestEven 855638016 = Some 0.
Proof. vm_compute. reflexivity. Qed.

Example narrow_underflow_up : floating_compute_format Binary32 Binary16 TowardPositive 855638016 = Some 1.
Proof. vm_compute. reflexivity. Qed.

Example narrow_overflow : floating_compute_format Binary32 Binary16 NearestEven 1199566848 = Some 31744.
Proof. vm_compute. reflexivity. Qed.

Example narrow_nan : floating_compute_format Binary32 Binary16 NearestEven 4286578690 = Some 32256.
Proof. vm_compute. reflexivity. Qed.

Example narrow_negative_zero : floating_compute_format Binary32 Binary16 NearestEven 2147483648 = Some 32768.
Proof. vm_compute. reflexivity. Qed.

Example invalid_format : floating_compute_format Binary16 Binary32 NearestEven (-1) = None.
Proof. vm_compute. reflexivity. Qed.

Example integer_one : floating_compute_from_integer Binary16 NearestEven (1) = 15360.
Proof. vm_compute. reflexivity. Qed.

Example integer_negative : floating_compute_from_integer Binary32 NearestEven (-3) = 3225419776.
Proof. vm_compute. reflexivity. Qed.

Example integer_zero : floating_compute_from_integer Binary16 TowardNegative (0) = 0.
Proof. vm_compute. reflexivity. Qed.

Example integer_tie_even : floating_compute_from_integer Binary16 NearestEven (2049) = 26624.
Proof. vm_compute. reflexivity. Qed.

Example integer_tie_up : floating_compute_from_integer Binary16 TowardPositive (2049) = 26625.
Proof. vm_compute. reflexivity. Qed.

Example integer_overflow : floating_compute_from_integer Binary16 NearestEven (65536) = 31744.
Proof. vm_compute. reflexivity. Qed.

Example signed_truncate : floating_compute_to_integer Binary32 true W32 3228565504 = Some (make_bits Index64 (Integer W32) (-3)).
Proof. vm_compute. reflexivity. Qed.

Example unsigned_truncate : floating_compute_to_integer Binary32 false W32 1081081856 = Some (make_bits Index64 (Integer W32) (3)).
Proof. vm_compute. reflexivity. Qed.

Example unsigned_negative_fraction : floating_compute_to_integer Binary32 false W8 3204448256 = Some (make_bits Index64 (Integer W8) (0)).
Proof. vm_compute. reflexivity. Qed.

Example signed_minimum : floating_compute_to_integer Binary32 true W8 3271557120 = Some (make_bits Index64 (Integer W8) (-128)).
Proof. vm_compute. reflexivity. Qed.

Example signed_maximum : floating_compute_to_integer Binary32 true W8 1124040704 = Some (make_bits Index64 (Integer W8) (127)).
Proof. vm_compute. reflexivity. Qed.

Example unsigned_maximum : floating_compute_to_integer Binary32 false W8 1132429312 = Some (make_bits Index64 (Integer W8) (255)).
Proof. vm_compute. reflexivity. Qed.

Example one_bit_signed_negative : floating_compute_to_integer Binary32 true W1 3212836864 = Some (make_bits Index64 (Integer W1) (-1)).
Proof. vm_compute. reflexivity. Qed.

Example one_bit_unsigned_one : floating_compute_to_integer Binary32 false W1 1065353216 = Some (make_bits Index64 (Integer W1) (1)).
Proof. vm_compute. reflexivity. Qed.

Example tiny_to_zero : floating_compute_to_integer Binary32 true W64 864026624 = Some (make_bits Index64 (Integer W64) (0)).
Proof. vm_compute. reflexivity. Qed.

Example unsigned_negative : floating_compute_to_integer Binary32 false W8 3212836864 = Some (Poison (Integer W8)).
Proof. vm_compute. reflexivity. Qed.

Example signed_high : floating_compute_to_integer Binary32 true W8 1124073472 = Some (Poison (Integer W8)).
Proof. vm_compute. reflexivity. Qed.

Example signed_low : floating_compute_to_integer Binary32 true W8 3271622656 = Some (Poison (Integer W8)).
Proof. vm_compute. reflexivity. Qed.

Example unsigned_high : floating_compute_to_integer Binary32 false W8 1132462080 = Some (Poison (Integer W8)).
Proof. vm_compute. reflexivity. Qed.

Example one_bit_signed_one : floating_compute_to_integer Binary32 true W1 1065353216 = Some (Poison (Integer W1)).
Proof. vm_compute. reflexivity. Qed.

Example nan_integer : floating_compute_to_integer Binary32 true W32 2143289344 = Some (Poison (Integer W32)).
Proof. vm_compute. reflexivity. Qed.

Example infinity_integer : floating_compute_to_integer Binary32 false W64 2139095040 = Some (Poison (Integer W64)).
Proof. vm_compute. reflexivity. Qed.

Example negative_infinity_integer : floating_compute_to_integer Binary32 true W64 4286578688 = Some (Poison (Integer W64)).
Proof. vm_compute. reflexivity. Qed.

Example signed_64_high : floating_compute_to_integer Binary32 true W64 1593835520 = Some (Poison (Integer W64)).
Proof. vm_compute. reflexivity. Qed.

Example unsigned_64_high : floating_compute_to_integer Binary32 false W64 1602224128 = Some (Poison (Integer W64)).
Proof. vm_compute. reflexivity. Qed.

Example signed_64_minimum : floating_compute_to_integer Binary32 true W64 3741319168 = Some (make_bits Index64 (Integer W64) (-9223372036854775808)).
Proof. vm_compute. reflexivity. Qed.

Example invalid_to_integer : floating_compute_to_integer Binary16 true W32 65536 = None.
Proof. vm_compute. reflexivity. Qed.

Example bfloat_extend_exact_extremes :
  map (floating_compute_format BFloat16 Binary32 NearestEven) [0x0001;0x7f7f;0x8000;0xff80] =
    [Some 0x00010000;Some 0x7f7f0000;Some 0x80000000;Some 0xff800000].
Proof. vm_compute; reflexivity. Qed.

Example bfloat_truncate_rne_and_specials :
  map (floating_compute_format Binary32 BFloat16 NearestEven)
    [0x3f808000;0x3f818000;0x00008000;0x00008001;0x80000000;0x7f800001;0x7f7fffff] =
    [Some 0x3f80;Some 0x3f82;Some 0;Some 1;Some 0x8000;Some 0x7fc0;Some 0x7f80].
Proof. vm_compute; reflexivity. Qed.

(** FP8 (#1549). Widening is exact; narrowing is RNE with satfinite. *)
Example fp8_e4m3_widen_boundaries :
  map (floating_compute_format_sat Float8E4M3FN Binary32 NearestEven false)
    [0x38;0x7e;0x01;0xfe;0x7f;0xff;0x80] =
  [Some 0x3f800000;Some 0x43e00000;Some 0x3b000000;Some 0xc3e00000;
   Some 2143289344;Some 2143289344;Some 0x80000000].
Proof. vm_compute. reflexivity. Qed.

Example fp8_e5m2_widen_boundaries :
  map (floating_compute_format_sat Float8E5M2 Binary32 NearestEven false)
    [0x3c;0x7b;0x7c;0xfc;0x01;0x7d] =
  [Some 0x3f800000;Some 0x47600000;Some 0x7f800000;Some 0xff800000;Some 0x37800000;Some 2143289344].
Proof. vm_compute. reflexivity. Qed.

Example fp8_e4m3_satfinite_narrow :
  map (floating_compute_format_sat Binary32 Float8E4M3FN NearestEven true)
    [0x3f800000;0x43e00000;0x43fa0000;0x7f800000;0xff800000;0x7fc00000;
     0x43e80000;0x3a800000;0x3ac00000] =
  [Some 0x38;Some 0x7e;Some 0x7e;Some 0x7e;Some 0xfe;Some 0x7f;Some 0x7e;Some 0x00;Some 0x01].
Proof. vm_compute. reflexivity. Qed.

Example fp8_e5m2_satfinite_narrow :
  map (floating_compute_format_sat Binary32 Float8E5M2 NearestEven true)
    [0x47800000;0x7f800000;0x7fc00000;0x47700000;0x3f800000] =
  [Some 0x7b;Some 0x7b;Some 0x7d;Some 0x7b;Some 0x3c].
Proof. vm_compute. reflexivity. Qed.

Definition fp8_roundtrip_ok format raw :=
  match floating_compute_format_sat format Binary32 NearestEven false raw with
  | Some wide => match floating_compute_format_sat Binary32 format NearestEven true wide with
      | Some back => Z.eqb back raw || floating_nanb format raw ||
          (* satfinite maps E5M2 infinities to the largest finite magnitude *)
          (floating_format_eqb format Float8E5M2 && Z.eqb (raw mod 128) 0x7c && Z.eqb back (raw - 1))
      | None => false end
  | None => false end.

Example fp8_e4m3_exhaustive_roundtrip :
  forallb (fp8_roundtrip_ok Float8E4M3FN) (map Z.of_nat (seq 0 256)) = true.
Proof. vm_compute. reflexivity. Qed.

Example fp8_e5m2_exhaustive_roundtrip :
  forallb (fp8_roundtrip_ok Float8E5M2) (map Z.of_nat (seq 0 256)) = true.
Proof. vm_compute. reflexivity. Qed.

(** Checked fptosi / fptoui regressions: in-range returns Some bits; NaN/Inf/OOB returns None. *)
Example checked_fptosi_in_range :
  floating_fptosi_in_rangeb Binary32 W32 3228565504 = true /\
  floating_compute_fptosi_checked Binary32 W32 3228565504 = Some (make_bits Index64 (Integer W32) (-3)) /\
  floating_compute_fptosi_checked Binary32 W8 3271557120 = Some (make_bits Index64 (Integer W8) (-128)) /\
  floating_compute_fptosi_checked Binary32 W8 1124040704 = Some (make_bits Index64 (Integer W8) 127) /\
  floating_compute_fptosi_checked Binary16 W32 16896 = Some (make_bits Index64 (Integer W32) 3).
Proof. vm_compute; repeat split; reflexivity. Qed.

Example checked_fptoui_in_range :
  floating_fptoui_in_rangeb Binary32 W8 1132429312 = true /\
  floating_compute_fptoui_checked Binary32 W8 1132429312 = Some (make_bits Index64 (Integer W8) 255) /\
  floating_compute_fptoui_checked Binary32 W8 3204448256 = Some (make_bits Index64 (Integer W8) 0).
Proof. vm_compute; repeat split; reflexivity. Qed.

Example checked_fptoi_specials_and_oob_none :
  floating_compute_fptosi_checked Binary32 W32 2143289344 = None /\
  floating_compute_fptosi_checked Binary32 W64 4286578688 = None /\
  floating_compute_fptoui_checked Binary32 W64 2139095040 = None /\
  floating_compute_fptoui_checked Binary32 W8 3212836864 = None /\
  floating_compute_fptosi_checked Binary32 W8 1124073472 = None /\
  floating_compute_fptoui_checked Binary32 W8 1132462080 = None /\
  floating_compute_fptosi_checked Binary16 W32 65536 = None.
Proof. vm_compute; repeat split; reflexivity. Qed.
