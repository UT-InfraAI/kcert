(** * Fixed strict instruction expansion of the explicit FP32 exp-v2 profile.
    Canonical input0/output1; all auxiliary identifiers are local2..55.
    The native renderer gives those auxiliaries a separate namespace. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingCompute FloatingExpSoftware
 NormalizedTypes NormalizedFloating NormalizedPrimitive.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.
Definition software_exp_primitive name operands result ty attributes : normalized_primitive := {|
 primitive_name:=name;primitive_operands:=operands;primitive_results:=[(result,ty)];
 primitive_attributes:=attributes;primitive_region_count:=0;primitive_static_site:=0%N|}.
Definition software_exp_fp_constant result raw :=
 software_exp_primitive "arith.constant" [] result (NormalizedFloating Binary32)
 [("value",FloatingAttribute (FloatingLiteral raw (NormalizedFloating Binary32)))].
Definition software_exp_word_constant result raw :=
 software_exp_primitive "arith.constant" [] result (NormalizedInteger 32 Signless)
 [("value",IntegerLiteral raw (NormalizedInteger 32 Signless))].
Definition software_exp_fp_binary name result first second :=
 software_exp_primitive name [(first,NormalizedFloating Binary32);(second,NormalizedFloating Binary32)]
  result (NormalizedFloating Binary32) [].
Definition software_exp_fma result argument previous coefficient :=
 software_exp_primitive "math.fma" [(argument,NormalizedFloating Binary32);(previous,NormalizedFloating Binary32);
  (coefficient,NormalizedFloating Binary32)] result (NormalizedFloating Binary32) [].
Definition software_exp_word_compare predicate result first second :=
 software_exp_primitive "arith.cmpi" [(first,NormalizedInteger 32 Signless);(second,NormalizedInteger 32 Signless)]
 result (NormalizedInteger 1 Signless) [("predicate",ComparisonPredicate predicate)].
Definition software_exp_select result condition yes no :=
 software_exp_primitive "arith.select" [(condition,NormalizedInteger 1 Signless);(yes,NormalizedFloating Binary32);
  (no,NormalizedFloating Binary32)] result (NormalizedFloating Binary32) [].
Fixpoint software_exp_horner_nodes next previous coefficients := match coefficients with
 | []=>[] | coefficient::following=>
 software_exp_fp_constant next coefficient::software_exp_fma (S next) 7 previous next::
 software_exp_horner_nodes (S(S next)) (S next) following end.
Definition software_exp_canonical_expansion : list normalized_primitive :=
 [software_exp_primitive "arith.bitcast" [(0,NormalizedFloating Binary32)] 2 (NormalizedInteger 32 Signless) [];
  software_exp_word_constant 3 2147483647;
  software_exp_primitive "arith.andi" [(2,NormalizedInteger 32 Signless);(3,NormalizedInteger 32 Signless)]
    4 (NormalizedInteger 32 Signless) [];
  software_exp_primitive "arith.bitcast" [(4,NormalizedInteger 32 Signless)] 5 (NormalizedFloating Binary32) [];
  software_exp_fp_constant 6 1006632960;
  software_exp_fp_binary "arith.mulf" 7 5 6;
  software_exp_fp_constant 8 882111102] ++
 software_exp_horner_nodes 9 8 (rev (removelast fp32_exp_coefficients)) ++
 [software_exp_fp_binary "arith.mulf" 29 28 28;
  software_exp_fp_binary "arith.mulf" 30 29 29;
  software_exp_fp_binary "arith.mulf" 31 30 30;
  software_exp_fp_binary "arith.mulf" 32 31 31;
  software_exp_fp_binary "arith.mulf" 33 32 32;
  software_exp_fp_binary "arith.mulf" 34 33 33;
  software_exp_fp_constant 35 1065353216;
  software_exp_fp_binary "arith.divf" 36 35 34;
  software_exp_fp_binary "arith.mulf" 37 36 36;
  software_exp_fp_binary "arith.mulf" 38 34 34;
  software_exp_word_constant 39 2139095040;
  software_exp_word_compare UGt 40 4 39;
  software_exp_word_constant 41 2147483648;
  software_exp_word_compare UGe 42 2 41;
  software_exp_word_constant 43 897581056;
  software_exp_word_compare ULe 44 4 43;
  software_exp_word_constant 45 1120927744;
  software_exp_word_compare UGe 46 4 45;
  software_exp_fp_constant 47 0;
  software_exp_select 48 46 47 37;
  software_exp_word_constant 49 1118961664;
  software_exp_word_compare UGe 50 4 49;
  software_exp_fp_constant 51 2139095040;
  software_exp_select 52 50 51 38;
  software_exp_select 53 42 48 52;
  software_exp_select 54 44 35 53;
  software_exp_fp_constant 55 2143289344;
  software_exp_select 1 40 55 54].
