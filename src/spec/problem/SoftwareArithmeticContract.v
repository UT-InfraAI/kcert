(** * First-order quantitative descriptions of declared software arithmetic.
    Soundness of this data is proved separately in spec/numerics. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingSoftware.
Import ListNotations.
Open Scope Z_scope.
Record software_error_factor := {
 software_factor_numerator:Z;
 software_factor_denominator:Z;
 software_factor_power:nat
}.
(** The exact function each scalar contract approximates. Exponential
    contracts have an additive term and an overflow class. Logarithm
    contracts are purely relative on their open domain ([x > 0] for [ln x],
    [x > -1] for [ln(1+x)]); their additive and overflow fields are unused
    and set to zero. Outside the domain the exact special values apply.
    Error function contracts hold for every finite input: a finite result
    within the relative error of [|erf x|] plus [2^absolute_power]; their
    overflow fields are unused and set to zero. *)
Inductive software_reference_function := SoftwareReferenceExp | SoftwareReferenceLog | SoftwareReferenceLog1p
 | SoftwareReferenceErf.
Record software_scalar_contract := {
 software_contract_version:nat;
 software_contract_relative_numerator:Z;
 software_contract_relative_denominator:Z;
 software_contract_absolute_power:Z;
 software_contract_overflow_power:Z;
 software_contract_overflow_factors:list software_error_factor;
 software_contract_reference:software_reference_function
}.
Definition declared_software_scalar_contract (algorithm:floating_software_algorithm) :=
 match algorithm with SoftwareFP32ExpV2=>{|
 software_contract_version:=2;
 software_contract_relative_numerator:=1;
 software_contract_relative_denominator:=10000;
 software_contract_absolute_power:= -150;
 software_contract_overflow_power:=128;
 software_contract_overflow_factors:=[
  {|software_factor_numerator:=16777215;software_factor_denominator:=16777216;software_factor_power:=1537|};
  {|software_factor_numerator:=49999999;software_factor_denominator:=50000000;software_factor_power:=128|}];
 software_contract_reference:=SoftwareReferenceExp|}
 | SoftwareFP32ExpApproxV1=>{|
 software_contract_version:=1;
 software_contract_relative_numerator:=1;
 software_contract_relative_denominator:=1048576;
 software_contract_absolute_power:= -125;
 software_contract_overflow_power:=128;
 software_contract_overflow_factors:=[];
 software_contract_reference:=SoftwareReferenceExp|}
 | SoftwareFP32LogApproxV1=>{|
 software_contract_version:=1;
 software_contract_relative_numerator:=1;
 software_contract_relative_denominator:=2097152;
 software_contract_absolute_power:=0;
 software_contract_overflow_power:=0;
 software_contract_overflow_factors:=[];
 software_contract_reference:=SoftwareReferenceLog|}
 | SoftwareFP32Log1pApproxV1=>{|
 software_contract_version:=1;
 software_contract_relative_numerator:=1;
 software_contract_relative_denominator:=1048576;
 software_contract_absolute_power:=0;
 software_contract_overflow_power:=0;
 software_contract_overflow_factors:=[];
 software_contract_reference:=SoftwareReferenceLog1p|}
 | SoftwareFP32ErfApproxV1=>{|
 software_contract_version:=1;
 software_contract_relative_numerator:=1;
 software_contract_relative_denominator:=4194304;
 software_contract_absolute_power:= -150;
 software_contract_overflow_power:=0;
 software_contract_overflow_factors:=[];
 software_contract_reference:=SoftwareReferenceErf|} end.

(** Binary declared arithmetic. For a finite numerator and a finite divisor
    whose magnitude lies in [2^divisor_lower_power, 2^divisor_upper_power),
    either the result is finite with
    [|q-a/b| <= numerator/denominator*|a/b| + 2^absolute_power], or it is the
    infinity of the sign of [a/b] and [|a/b| >= 2^overflow_power*product(factors)].
    Other operand classes have separately stated exact outcomes. *)
Record software_binary_contract := {
 software_binary_version:nat;
 software_binary_relative_numerator:Z;
 software_binary_relative_denominator:Z;
 software_binary_absolute_power:Z;
 software_binary_overflow_power:Z;
 software_binary_overflow_factors:list software_error_factor;
 software_binary_divisor_lower_power:Z;
 software_binary_divisor_upper_power:Z
}.
Definition declared_software_binary_contract (algorithm:floating_software_binary_algorithm) :=
 match algorithm with SoftwareFP32DivApproxV1=>{|
 software_binary_version:=1;
 software_binary_relative_numerator:=1;
 software_binary_relative_denominator:=2097152;
 software_binary_absolute_power:= -149;
 software_binary_overflow_power:=128;
 software_binary_overflow_factors:=[
  {|software_factor_numerator:=2097151;software_factor_denominator:=2097152;software_factor_power:=1|}];
 software_binary_divisor_lower_power:= -126;
 software_binary_divisor_upper_power:=125|} end.
