(** * First-order descriptions of declared hardware arithmetic (#370).
    Soundness of this data is proved in spec/numerics/FloatingHardwareBound.v
    from the permitted sets of spec/ir/FloatingHardware.v. The device premise
    that native instructions stay inside those sets is a separate explicit
    hypothesis (spec/target/HardwareArithmetic.v). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingHardware.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

(** Exponential ([fp32-exp-hw/v1]; the algorithm argument of
    [declared_hardware_scalar_contract] is ignored, and logarithm sites use
    [declared_hardware_log_contract] instead): for a finite nonzero input [x],
    either the result is finite with
    [|y - exp x| <= (relative + magnitude*|x|) * exp x + 2^absolute_power], or it is
    [+inf] and [exp x * (1 + relative + magnitude*|x|) >= 2^overflow_power]. *)
Record hardware_scalar_contract := {
 hardware_scalar_version:nat;
 hardware_scalar_relative_numerator:Z;
 hardware_scalar_relative_denominator:Z;
 hardware_scalar_magnitude_numerator:Z;
 hardware_scalar_magnitude_denominator:Z;
 hardware_scalar_absolute_power:Z;
 hardware_scalar_overflow_power:Z;
 hardware_scalar_instructions:list string;
 hardware_scalar_premise:string
}.
Definition declared_hardware_scalar_contract (_:floating_hardware_algorithm) := {|
 hardware_scalar_version:=1;
 hardware_scalar_relative_numerator:=1;
 hardware_scalar_relative_denominator:=1048576;
 hardware_scalar_magnitude_numerator:=1;
 hardware_scalar_magnitude_denominator:=8388608;
 hardware_scalar_absolute_power:= -125;
 hardware_scalar_overflow_power:=128;
 hardware_scalar_instructions:=["mul.rn.f32 x, 0f3FB8AA3B";"ex2.approx.f32"];
 hardware_scalar_premise:="a100-fp32-approx-instructions/v1"|}.

(** Logarithm (#373): for a positive finite [x] in binade [2^E <= x < 2^(E+1)],
    the result is finite with
    [|y - ln x| <= absolute + binade*|E| + magnitude*|ln x| + 2^additive_power],
    except that a positive subnormal [x] may give [-inf]. *)
Record hardware_log_contract := {
 hardware_log_version:nat;
 hardware_log_absolute_numerator:Z;
 hardware_log_absolute_denominator:Z;
 hardware_log_binade_numerator:Z;
 hardware_log_binade_denominator:Z;
 hardware_log_magnitude_numerator:Z;
 hardware_log_magnitude_denominator:Z;
 hardware_log_additive_power:Z;
 hardware_log_instructions:list string;
 hardware_log_premise:string
}.
Definition declared_hardware_log_contract := {|
 hardware_log_version:=1;
 hardware_log_absolute_numerator:=1;
 hardware_log_absolute_denominator:=8388608;
 hardware_log_binade_numerator:=3;
 hardware_log_binade_denominator:=16777216;
 hardware_log_magnitude_numerator:=1;
 hardware_log_magnitude_denominator:=8388608;
 hardware_log_additive_power:= -150;
 hardware_log_instructions:=["lg2.approx.f32";"mul.rn.f32 t, 0f3F317218"];
 hardware_log_premise:="a100-fp32-approx-instructions/v1"|}.

(** Division: the binary record of the declared software division, read on the
    same domain; [2^-126 <= |b| < 2^126] here. *)
Definition declared_hardware_binary_contract (_:floating_hardware_binary_algorithm) := {|
 software_binary_version:=1;
 software_binary_relative_numerator:=1;
 software_binary_relative_denominator:=2097152;
 software_binary_absolute_power:= -149;
 software_binary_overflow_power:=128;
 software_binary_overflow_factors:=[
  {|software_factor_numerator:=2097151;software_factor_denominator:=2097152;software_factor_power:=1|}];
 software_binary_divisor_lower_power:= -126;
 software_binary_divisor_upper_power:=126|}.
Definition declared_hardware_binary_instructions (_:floating_hardware_binary_algorithm) :=
 ["rcp.approx.f32 divisor";"mul.rn.f32 numerator, reciprocal"].
Definition declared_hardware_binary_premise (_:floating_hardware_binary_algorithm) := "a100-fp32-approx-instructions/v1".

(** The all-finite-input bound of fp32-erf-hw/v1, relative to real erf. *)
Definition hardware_erf_relative_denominator : Z := 131072.
Definition hardware_erf_additive_power : Z := -150.
