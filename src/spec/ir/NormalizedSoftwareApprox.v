(** * Fixed strict instruction expansions of the declared approximate profiles.
    [fp32-exp-approx/v1]: canonical input 0, output 1, auxiliaries 2..40.
    [fp32-div-approx/v1]: canonical inputs 0 (numerator) and 1 (divisor),
    output 2, auxiliaries 3..31. The native renderer gives auxiliaries a
    separate namespace, as for the version-two exponential. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingCompute
 NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedSoftware.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.
Definition software_word_binary_primitive name result first second :=
 software_exp_primitive name [(first,NormalizedInteger 32 Signless);(second,NormalizedInteger 32 Signless)]
  result (NormalizedInteger 32 Signless) [].
Definition software_to_word result input :=
 software_exp_primitive "arith.bitcast" [(input,NormalizedFloating Binary32)] result (NormalizedInteger 32 Signless) [].
Definition software_from_word result input :=
 software_exp_primitive "arith.bitcast" [(input,NormalizedInteger 32 Signless)] result (NormalizedFloating Binary32) [].
Definition software_exp_approx_expansion : list normalized_primitive :=
 [software_to_word 2 0;
  software_exp_fp_constant 3 1069066811;
  software_exp_fp_constant 4 1262485504;
  software_exp_fma 5 0 3 4;
  software_exp_fp_constant 6 3409969152;
  software_exp_fp_binary "arith.addf" 7 5 6;
  software_exp_fp_constant 8 3207688728;
  software_exp_fma 9 7 8 0;
  software_exp_fp_constant 10 985008993;
  software_exp_fp_constant 11 1007192201;
  software_exp_fma 12 10 9 11;
  software_exp_fp_constant 13 1026206379;
  software_exp_fma 14 12 9 13;
  software_exp_fp_constant 15 1042983595;
  software_exp_fma 16 14 9 15;
  software_exp_fp_constant 17 1056964608;
  software_exp_fma 18 16 9 17;
  software_exp_fp_constant 19 1065353216;
  software_exp_fma 20 18 9 19;
  software_exp_fma 21 20 9 19;
  software_to_word 22 21;
  software_to_word 23 5;
  software_exp_word_constant 24 23;
  software_word_binary_primitive "arith.shli" 25 23 24;
  software_word_binary_primitive "arith.addi" 26 22 25;
  software_from_word 27 26;
  software_exp_word_constant 28 1118925336;
  software_exp_word_compare SGe 29 2 28;
  software_exp_fp_constant 30 2139095040;
  software_exp_select 31 29 30 27;
  software_exp_word_constant 32 3266183168;
  software_exp_word_compare UGt 33 2 32;
  software_exp_fp_constant 34 0;
  software_exp_select 35 33 34 31;
  software_exp_word_constant 36 2147483647;
  software_word_binary_primitive "arith.andi" 37 2 36;
  software_exp_word_constant 38 2139095040;
  software_exp_word_compare UGt 39 37 38;
  software_exp_fp_constant 40 2143289344;
  software_exp_select 1 39 40 35].
Definition software_div_approx_expansion : list normalized_primitive :=
 [software_to_word 3 1;
  software_exp_word_constant 4 2129859011;
  software_word_binary_primitive "arith.subi" 5 4 3;
  software_from_word 6 5;
  software_exp_fp_constant 7 3212836864;
  software_exp_fp_binary "arith.mulf" 8 1 7;
  software_exp_fp_constant 9 1065353216;
  software_exp_fma 10 8 6 9;
  software_exp_fma 11 6 10 6;
  software_exp_fma 12 8 11 9;
  software_exp_fma 13 12 12 12;
  software_exp_fma 14 11 13 11;
  software_exp_word_constant 15 2147483647;
  software_word_binary_primitive "arith.andi" 16 3 15;
  software_exp_word_constant 17 2147483648;
  software_word_binary_primitive "arith.andi" 18 3 17;
  software_from_word 19 18;
  software_exp_word_constant 20 2113929216;
  software_exp_word_compare UGe 21 16 20;
  software_exp_select 22 21 19 14;
  software_exp_word_constant 23 2139095040;
  software_word_binary_primitive "arith.ori" 24 18 23;
  software_from_word 25 24;
  software_exp_word_constant 26 8388608;
  software_exp_word_compare ULt 27 16 26;
  software_exp_select 28 27 25 22;
  software_exp_fp_binary "arith.mulf" 29 0 28;
  software_exp_word_compare UGt 30 16 23;
  software_exp_fp_constant 31 2143289344;
  software_exp_select 2 30 31 29].
