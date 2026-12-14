(** * Fixed strict instruction expansions of the declared logarithm profiles.
    [fp32-log-approx/v1]: canonical input 0, output 1, auxiliaries 2..55.
    [fp32-log1p-approx/v1]: canonical input 0, output 1, auxiliaries 2..58.
    The native renderer gives auxiliaries a separate namespace, as for the
    other declared software profiles. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingCompute
 NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedSoftware NormalizedSoftwareApprox.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.
(** Seven Horner FMAs in the argument [f], from site [first], then
    [fma(q0, s, f)] at site [first+13]. Coefficient constants take the even
    identifiers below each FMA. *)
Definition software_log_kernel_expansion (first f s:nat) : list normalized_primitive :=
 [software_exp_fp_constant (first-2) 1035339913;
  software_exp_fp_constant (first-1) 3188934014;
  software_exp_fma first (first-2) f (first-1);
  software_exp_fp_constant (first+1) 1041795115;
  software_exp_fma (first+2) first f (first+1);
  software_exp_fp_constant (first+3) 3190394731;
  software_exp_fma (first+4) (first+2) f (first+3);
  software_exp_fp_constant (first+5) 1045195770;
  software_exp_fma (first+6) (first+4) f (first+5);
  software_exp_fp_constant (first+7) 3196060419;
  software_exp_fma (first+8) (first+6) f (first+7);
  software_exp_fp_constant (first+9) 1051372405;
  software_exp_fma (first+10) (first+8) f (first+9);
  software_exp_fp_constant (first+11) 3204448251;
  software_exp_fma (first+12) (first+10) f (first+11);
  software_exp_fma (first+13) (first+12) s f].
Definition software_log_approx_expansion : list normalized_primitive :=
 [software_to_word 2 0;
  software_exp_word_constant 3 8388608;
  software_exp_word_compare ULt 4 2 3;
  software_exp_fp_constant 5 1258291200;
  software_exp_fp_binary "arith.mulf" 6 0 5;
  software_exp_select 7 4 6 0;
  software_to_word 8 7;
  software_exp_word_constant 9 1060439283;
  software_word_binary_primitive "arith.subi" 10 8 9;
  software_exp_word_constant 11 23;
  software_word_binary_primitive "arith.shrsi" 12 10 11;
  software_word_binary_primitive "arith.shli" 13 12 11;
  software_word_binary_primitive "arith.subi" 14 8 13;
  software_from_word 15 14;
  software_exp_word_constant 16 1262485504;
  software_word_binary_primitive "arith.addi" 17 12 16;
  software_from_word 18 17;
  software_exp_fp_constant 19 3409969152;
  software_exp_fp_constant 20 3409969175;
  software_exp_select 21 4 20 19;
  software_exp_fp_binary "arith.addf" 22 18 21;
  software_exp_fp_constant 23 3212836864;
  software_exp_fp_binary "arith.addf" 24 15 23;
  software_exp_fp_binary "arith.mulf" 25 24 24]++
 software_log_kernel_expansion 28 24 25++
 [software_exp_fp_constant 42 1060205080;
  software_exp_fma 43 22 42 41;
  software_exp_word_constant 44 2139095040;
  software_exp_word_compare Eq 45 2 44;
  software_exp_fp_constant 46 2139095040;
  software_exp_select 47 45 46 43;
  software_exp_word_compare UGt 48 2 44;
  software_exp_fp_constant 49 2143289344;
  software_exp_select 50 48 49 47;
  software_exp_word_constant 51 2147483647;
  software_word_binary_primitive "arith.andi" 52 2 51;
  software_exp_word_constant 53 0;
  software_exp_word_compare Eq 54 52 53;
  software_exp_fp_constant 55 4286578688;
  software_exp_select 1 54 55 50].
Definition software_log1p_approx_expansion : list normalized_primitive :=
 [software_to_word 2 0;
  software_exp_fp_constant 3 1065353216;
  software_exp_fp_binary "arith.addf" 4 0 3;
  software_to_word 5 4;
  software_exp_word_constant 6 1060439283;
  software_word_binary_primitive "arith.subi" 7 5 6;
  software_exp_word_constant 8 23;
  software_word_binary_primitive "arith.shrsi" 9 7 8;
  software_word_binary_primitive "arith.shli" 10 9 8;
  software_word_binary_primitive "arith.subi" 11 5 10;
  software_from_word 12 11;
  software_exp_word_constant 13 1262485504;
  software_word_binary_primitive "arith.addi" 14 9 13;
  software_from_word 15 14;
  software_exp_fp_constant 16 3409969152;
  software_exp_fp_binary "arith.addf" 17 15 16;
  software_exp_fp_constant 18 3212836864;
  software_exp_fp_binary "arith.addf" 19 12 18;
  software_exp_word_constant 20 0;
  software_exp_word_compare Eq 21 9 20;
  software_exp_select 22 21 0 19;
  software_exp_fp_binary "arith.mulf" 23 22 22]++
 software_log_kernel_expansion 26 22 23++
 [software_exp_fp_constant 40 1060205080;
  software_exp_fma 41 17 40 39;
  software_exp_word_constant 42 2139095040;
  software_exp_word_compare Eq 43 2 42;
  software_exp_fp_constant 44 2139095040;
  software_exp_select 45 43 44 41;
  software_exp_word_constant 46 3212836864;
  software_exp_word_compare Eq 47 2 46;
  software_exp_fp_constant 48 4286578688;
  software_exp_select 49 47 48 45;
  software_exp_word_compare UGt 50 2 46;
  software_exp_fp_constant 51 2143289344;
  software_exp_select 52 50 51 49;
  software_exp_word_constant 53 2147483647;
  software_word_binary_primitive "arith.andi" 54 2 53;
  software_exp_word_compare UGt 55 54 42;
  software_exp_select 56 55 51 52;
  software_exp_word_constant 57 2147483648;
  software_exp_word_compare Eq 58 2 57;
  software_exp_select 1 58 0 56].
