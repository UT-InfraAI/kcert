From Stdlib Require Import ZArith.ZArith Lists.List.
From Kcert.Spec.target Require Import MmaNumerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaNumerics.
Import ListNotations.
Open Scope Z_scope.
Definition mma_zero_dot := {|mma_half_left:=repeat 0 16;
  mma_half_right:=repeat 0 16;mma_half_accumulator:=0|}.
Definition mma_ones_dot := {|mma_half_left:=repeat 15360 16;
  mma_half_right:=repeat 15360 16;mma_half_accumulator:=0|}.
Example mma_zero_guard : mma_half_guardb a100_mma_half_envelope_parameters mma_zero_dot=true.
Proof. vm_compute;reflexivity. Qed.
Example mma_ones_guard : mma_half_guardb a100_mma_half_envelope_parameters mma_ones_dot=true.
Proof. vm_compute;reflexivity. Qed.
Example mma_zero_budget : mma_half_error a100_mma_half_envelope_parameters 0=311817977807.
Proof. vm_compute;reflexivity. Qed.
Example mma_one_norm_budget : mma_half_error a100_mma_half_envelope_parameters (2^48)=5300905622575.
Proof. vm_compute;reflexivity. Qed.
Example mma_ones_budget : mma_half_error a100_mma_half_envelope_parameters (16*2^48)=80137220294135.
Proof. vm_compute;reflexivity. Qed.
Example mma_ones_result : mma_half_output_check a100_mma_half_envelope_parameters mma_ones_dot 19456=true.
Proof. vm_compute;reflexivity. Qed.
Example mma_wrong_result : mma_half_output_check a100_mma_half_envelope_parameters mma_ones_dot 19712=false.
Proof. vm_compute;reflexivity. Qed.
Example mma_nan_result : mma_half_output_check a100_mma_half_envelope_parameters mma_ones_dot 32256=false.
Proof. vm_compute;reflexivity. Qed.
Example mma_subnormal_input_fallback : mma_half_guardb a100_mma_half_envelope_parameters
  {|mma_half_left:=repeat 1 16;mma_half_right:=repeat 15360 16;mma_half_accumulator:=0|}=false.
Proof. vm_compute;reflexivity. Qed.
Example mma_normal_inputs_subnormal_products : mma_half_guardb a100_mma_half_envelope_parameters
  {|mma_half_left:=repeat 1024 16;mma_half_right:=repeat 1024 16;mma_half_accumulator:=0|}=true.
Proof. vm_compute;reflexivity. Qed.
Example mma_overflow_fallback : mma_half_guardb a100_mma_half_envelope_parameters
  {|mma_half_left:=repeat 21504 16;mma_half_right:=repeat 21504 16;mma_half_accumulator:=0|}=false.
Proof. vm_compute;reflexivity. Qed.
Example mma_cancellation_fallback : mma_half_guardb a100_mma_half_envelope_parameters
  {|mma_half_left:=repeat 21504 8++repeat 54272 8;
    mma_half_right:=repeat 21504 16;mma_half_accumulator:=0|}=false.
Proof. vm_compute;reflexivity. Qed.
Example mma_largest_finite_seed_fallback : mma_half_guardb a100_mma_half_envelope_parameters
  {|mma_half_left:=repeat 0 16;mma_half_right:=repeat 0 16;mma_half_accumulator:=31743|}=false.
Proof. vm_compute;reflexivity. Qed.
Example mma_short_dot_fallback : mma_half_guardb a100_mma_half_envelope_parameters
  {|mma_half_left:=repeat 0 15;mma_half_right:=repeat 0 16;mma_half_accumulator:=0|}=false.
Proof. vm_compute;reflexivity. Qed.
