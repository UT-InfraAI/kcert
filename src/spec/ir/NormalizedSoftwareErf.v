(** * Fixed strict instruction expansion of the declared error function profile.
    [fp32-erf-approx/v1]: canonical input 0, output 1, auxiliaries 2..67.
    The prefix (2..6) classifies [|x|]; local 6 is the branch flag. The small
    body (7..21) yields 21 and the large body (22..67) yields 67. The printed
    expansion is the prefix followed by [scf.if] on the flag, so only one
    body runs. Each straight path [prefix ++ body] is decoded and proved
    separately. The native renderer gives auxiliaries a separate namespace,
    as for the other declared software profiles. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingCompute
 NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedSoftware NormalizedSoftwareApprox.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.
Definition software_erf_flag := 6.
Definition software_erf_small_output := 21.
Definition software_erf_large_output := 67.
Definition software_erf_prefix : list normalized_primitive :=
 [software_to_word 2 0;
  software_exp_word_constant 3 2147483647;
  software_word_binary_primitive "arith.andi" 4 2 3;
  software_exp_word_constant 5 1065353216;
  software_exp_word_compare ULt 6 4 5].
Definition software_erf_small_body : list normalized_primitive :=
 [software_exp_fp_binary "arith.mulf" 7 0 0;
  software_exp_fp_constant 8 950318361;
  software_exp_fp_constant 9 3125934976;
  software_exp_fma 10 8 7 9;
  software_exp_fp_constant 11 1000997593;
  software_exp_fma 12 10 7 11;
  software_exp_fp_constant 13 3168533639;
  software_exp_fma 14 12 7 13;
  software_exp_fp_constant 15 1038554748;
  software_exp_fma 16 14 7 15;
  software_exp_fp_constant 17 3200291743;
  software_exp_fma 18 16 7 17;
  software_exp_fp_constant 19 1040414164;
  software_exp_fma 20 18 7 19;
  software_exp_fma 21 20 0 0].
Definition software_erf_large_body : list normalized_primitive :=
 [software_from_word 22 4;
  software_exp_fp_constant 23 3223322624;
  software_exp_fp_binary "arith.addf" 24 22 23;
  software_exp_fp_constant 25 896568829;
  software_exp_fp_constant 26 889764116;
  software_exp_fma 27 25 24 26;
  software_exp_fp_constant 28 3078899076;
  software_exp_fma 29 27 24 28;
  software_exp_fp_constant 30 932467515;
  software_exp_fma 31 29 24 30;
  software_exp_fp_constant 32 950691920;
  software_exp_fma 33 31 24 32;
  software_exp_fp_constant 34 3113075769;
  software_exp_fma 35 33 24 34;
  software_exp_fp_constant 36 965182643;
  software_exp_fma 37 35 24 36;
  software_exp_fp_constant 38 974311751;
  software_exp_fma 39 37 24 38;
  software_exp_fp_constant 40 3140965306;
  software_exp_fma 41 39 24 40;
  software_exp_fp_constant 42 1002975372;
  software_exp_fma 43 41 24 42;
  software_exp_fp_constant 44 3154986539;
  software_exp_fma 45 43 24 44;
  software_exp_fp_constant 46 1007211938;
  software_exp_fma 47 45 24 46;
  software_exp_fp_constant 48 3149033891;
  software_exp_fma 49 47 24 48;
  software_exp_fp_constant 50 990822388;
  software_exp_fma 51 49 24 50;
  software_exp_fp_constant 52 3117767756;
  software_exp_fma 53 51 24 52;
  software_exp_fp_constant 54 1065353216;
  software_exp_fp_binary "arith.addf" 55 53 54;
  software_exp_word_constant 56 1082130431;
  software_exp_word_compare UGt 57 4 56;
  software_exp_select 58 57 54 55;
  software_to_word 59 58;
  software_exp_word_constant 60 2147483648;
  software_word_binary_primitive "arith.andi" 61 2 60;
  software_word_binary_primitive "arith.addi" 62 59 61;
  software_from_word 63 62;
  software_exp_word_constant 64 2139095040;
  software_exp_word_compare UGt 65 4 64;
  software_exp_fp_constant 66 2143289344;
  software_exp_select 67 65 66 63].
Definition software_erf_small_path : list normalized_primitive := software_erf_prefix++software_erf_small_body.
Definition software_erf_large_path : list normalized_primitive := software_erf_prefix++software_erf_large_body.
