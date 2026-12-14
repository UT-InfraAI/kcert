From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import MmaNumerics MmaSingleNumerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaSingleNumerics.
From Kcert.Test.MmaReview Require Import Envelope.
Import ListNotations.
Open Scope Z_scope.
Open Scope bool_scope.
Module Review := Envelope.
Local Opaque AccumulationBudget.accumulation_error_budget.
Definition promoted_review_dot input := {|mma_single_left:=Review.proposal_left input;
 mma_single_right:=Review.proposal_right input;mma_single_accumulator:=Review.proposal_accumulator input|}.
Definition promoted_review_decoded decoded := {|mma_single_initial_units:=mma_half_initial_units decoded;
 mma_single_product_units:=mma_half_product_units decoded|}.
Lemma promoted_review_decode : forall input,
 decode_mma_single_dot a100_mma_single_envelope_parameters(promoted_review_dot input)=
 option_map promoted_review_decoded(Review.proposal_decode input).
Proof.
 intros input.
 change (Review.proposal_decode input = option_map promoted_review_decoded (Review.proposal_decode input)).
 destruct (Review.proposal_decode input) as [[initial products]|]; reflexivity.
Qed.
Theorem a100_single_matches_approved_checker : forall input actual,
 mma_single_output_check a100_mma_single_envelope_parameters(promoted_review_dot input)actual=
 Review.proposal_check input actual.
Proof. reflexivity. Qed.
Theorem a100_single_matches_approved_guard : forall input,
 mma_single_guardb a100_mma_single_envelope_parameters(promoted_review_dot input)=Review.proposal_guard input.
Proof. reflexivity. Qed.
Local Transparent AccumulationBudget.accumulation_error_budget.
Definition single_ones := {|mma_single_left:=repeat 15360 16;mma_single_right:=repeat 15360 16;mma_single_accumulator:=0|}.
Example single_guard_ones : mma_single_guardb a100_mma_single_envelope_parameters single_ones=true.
Proof. vm_compute;reflexivity. Qed.
Example single_exact_ones : mma_single_output_check a100_mma_single_envelope_parameters single_ones 1098907648=true.
Proof. vm_compute;reflexivity. Qed.
Example single_near_ones : mma_single_output_check a100_mma_single_envelope_parameters single_ones 1098907666=true.
Proof. vm_compute;reflexivity. Qed.
Example single_far_ones : mma_single_output_check a100_mma_single_envelope_parameters single_ones 1098907667=false.
Proof. vm_compute;reflexivity. Qed.
Example single_nan_output : mma_single_output_check a100_mma_single_envelope_parameters single_ones 2143289344=false.
Proof. vm_compute;reflexivity. Qed.
Example single_inf_output : mma_single_output_check a100_mma_single_envelope_parameters single_ones 2139095040=false.
Proof. vm_compute;reflexivity. Qed.
Example single_subnormal_seed : mma_single_guardb a100_mma_single_envelope_parameters
 {|mma_single_left:=repeat 0 16;mma_single_right:=repeat 0 16;mma_single_accumulator:=1|}=false.
Proof. vm_compute;reflexivity. Qed.
Example single_negative_zero_seed : mma_single_guardb a100_mma_single_envelope_parameters
 {|mma_single_left:=repeat 0 16;mma_single_right:=repeat 0 16;mma_single_accumulator:=2147483648|}=true.
Proof. vm_compute;reflexivity. Qed.
Example single_half_subnormal : mma_single_guardb a100_mma_single_envelope_parameters
 {|mma_single_left:=repeat 1 16;mma_single_right:=repeat 15360 16;mma_single_accumulator:=0|}=false.
Proof. vm_compute;reflexivity. Qed.
Example single_half_nan : mma_single_guardb a100_mma_single_envelope_parameters
 {|mma_single_left:=repeat 32256 16;mma_single_right:=repeat 15360 16;mma_single_accumulator:=0|}=false.
Proof. vm_compute;reflexivity. Qed.
Example single_short_shape : mma_single_guardb a100_mma_single_envelope_parameters
 {|mma_single_left:=repeat 0 15;mma_single_right:=repeat 0 16;mma_single_accumulator:=0|}=false.
Proof. vm_compute;reflexivity. Qed.
Example single_maximum_seed : mma_single_guardb a100_mma_single_envelope_parameters
 {|mma_single_left:=repeat 0 16;mma_single_right:=repeat 0 16;mma_single_accumulator:=2139095039|}=false.
Proof. vm_compute;reflexivity. Qed.
Example single_cancel_large_half_products : mma_single_guardb a100_mma_single_envelope_parameters
 {|mma_single_left:=repeat 31743 8++repeat 64511 8;mma_single_right:=repeat 31743 16;mma_single_accumulator:=0|}=true.
Proof. vm_compute;reflexivity. Qed.
Example single_rejected_guard_exact_fallback : forall actual,
 mma_single_guarded_result a100_mma_single_envelope_parameters
 {|mma_single_left:=repeat 1 16;mma_single_right:=repeat 15360 16;mma_single_accumulator:=0|} 42 actual->actual=42.
Proof. intros actual H;change(actual=42)in H;exact H. Qed.
