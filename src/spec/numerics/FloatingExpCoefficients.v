(** * Quantitative FP32 coefficient binding for the candidate exp engine.
    These exact dyadic laws and one-unit relative bounds do not establish the
    complete exponential approximation or authorize public math.exp. *)
From Stdlib Require Import Reals.Reals Floats.SpecFloat Lists.List Arith.Factorial Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingCompute FloatingExpSoftware.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingUnits FloatingExpApproximation.
Import ListNotations.
Open Scope R_scope.
Lemma exp_coefficient_value_0 :
 reference_real Binary32 (reference_from_bits Binary32 1065353216%Z)=8388608/8388608.
Proof.
 rewrite <-compute_decode_real.
 change (8388608*bpow radix2 (-23)%Z=8388608/8388608).
 change (bpow radix2 (-23)%Z) with (/8388608);reflexivity.
Qed.
Lemma exp_coefficient_error_0 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 0)) (reference_real Binary32 (reference_from_bits Binary32 1065353216%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_0.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma exp_coefficient_value_1 :
 reference_real Binary32 (reference_from_bits Binary32 1065353216%Z)=8388608/8388608.
Proof.
 rewrite <-compute_decode_real.
 change (8388608*bpow radix2 (-23)%Z=8388608/8388608).
 change (bpow radix2 (-23)%Z) with (/8388608);reflexivity.
Qed.
Lemma exp_coefficient_error_1 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 1)) (reference_real Binary32 (reference_from_bits Binary32 1065353216%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_1.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma exp_coefficient_value_2 :
 reference_real Binary32 (reference_from_bits Binary32 1056964608%Z)=8388608/16777216.
Proof.
 rewrite <-compute_decode_real.
 change (8388608*bpow radix2 (-24)%Z=8388608/16777216).
 change (bpow radix2 (-24)%Z) with (/16777216);reflexivity.
Qed.
Lemma exp_coefficient_error_2 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 2)) (reference_real Binary32 (reference_from_bits Binary32 1056964608%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_2.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma exp_coefficient_value_3 :
 reference_real Binary32 (reference_from_bits Binary32 1042983595%Z)=11184811/67108864.
Proof.
 rewrite <-compute_decode_real.
 change (11184811*bpow radix2 (-26)%Z=11184811/67108864).
 change (bpow radix2 (-26)%Z) with (/67108864);reflexivity.
Qed.
Lemma exp_coefficient_error_3 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 3)) (reference_real Binary32 (reference_from_bits Binary32 1042983595%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_3.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma exp_coefficient_value_4 :
 reference_real Binary32 (reference_from_bits Binary32 1026206379%Z)=11184811/268435456.
Proof.
 rewrite <-compute_decode_real.
 change (11184811*bpow radix2 (-28)%Z=11184811/268435456).
 change (bpow radix2 (-28)%Z) with (/268435456);reflexivity.
Qed.
Lemma exp_coefficient_error_4 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 4)) (reference_real Binary32 (reference_from_bits Binary32 1026206379%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_4.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma exp_coefficient_value_5 :
 reference_real Binary32 (reference_from_bits Binary32 1007192201%Z)=8947849/1073741824.
Proof.
 rewrite <-compute_decode_real.
 change (8947849*bpow radix2 (-30)%Z=8947849/1073741824).
 change (bpow radix2 (-30)%Z) with (/1073741824);reflexivity.
Qed.
Lemma exp_coefficient_error_5 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 5)) (reference_real Binary32 (reference_from_bits Binary32 1007192201%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_5.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma exp_coefficient_value_6 :
 reference_real Binary32 (reference_from_bits Binary32 985008993%Z)=11930465/8589934592.
Proof.
 rewrite <-compute_decode_real.
 change (11930465*bpow radix2 (-33)%Z=11930465/8589934592).
 change (bpow radix2 (-33)%Z) with (/8589934592);reflexivity.
Qed.
Lemma exp_coefficient_error_6 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 6)) (reference_real Binary32 (reference_from_bits Binary32 985008993%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_6.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma exp_coefficient_value_7 :
 reference_real Binary32 (reference_from_bits Binary32 961547521%Z)=13634817/68719476736.
Proof.
 rewrite <-compute_decode_real.
 change (13634817*bpow radix2 (-36)%Z=13634817/68719476736).
 change (bpow radix2 (-36)%Z) with (/68719476736);reflexivity.
Qed.
Lemma exp_coefficient_error_7 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 7)) (reference_real Binary32 (reference_from_bits Binary32 961547521%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_7.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma exp_coefficient_value_8 :
 reference_real Binary32 (reference_from_bits Binary32 936381697%Z)=13634817/549755813888.
Proof.
 rewrite <-compute_decode_real.
 change (13634817*bpow radix2 (-39)%Z=13634817/549755813888).
 change (bpow radix2 (-39)%Z) with (/549755813888);reflexivity.
Qed.
Lemma exp_coefficient_error_8 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 8)) (reference_real Binary32 (reference_from_bits Binary32 936381697%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_8.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma exp_coefficient_value_9 :
 reference_real Binary32 (reference_from_bits Binary32 909700893%Z)=12119837/4398046511104.
Proof.
 rewrite <-compute_decode_real.
 change (12119837*bpow radix2 (-42)%Z=12119837/4398046511104).
 change (bpow radix2 (-42)%Z) with (/4398046511104);reflexivity.
Qed.
Lemma exp_coefficient_error_9 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 9)) (reference_real Binary32 (reference_from_bits Binary32 909700893%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_9.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.
Lemma exp_coefficient_value_10 :
 reference_real Binary32 (reference_from_bits Binary32 882111102%Z)=9695870/35184372088832.
Proof.
 rewrite <-compute_decode_real.
 change (9695870*bpow radix2 (-45)%Z=9695870/35184372088832).
 change (bpow radix2 (-45)%Z) with (/35184372088832);reflexivity.
Qed.
Lemma exp_coefficient_error_10 : positive_coefficient_coupling (1/16777216)
 (/INR (fact 10)) (reference_real Binary32 (reference_from_bits Binary32 882111102%Z)).
Proof.
 unfold positive_coefficient_coupling;rewrite exp_coefficient_value_10.
 repeat rewrite fact_simpl;repeat rewrite mult_INR;cbn [fact INR];lra.
Qed.

Definition fp32_exp_exact_coefficients := map (fun k=> /INR (fact k)) (seq 0 11).
Definition fp32_exp_reference_coefficients := map
 (fun raw=>reference_real Binary32 (reference_from_bits Binary32 raw)) fp32_exp_coefficients.
Theorem fp32_exp_coefficients_coupled : Forall2
 (positive_coefficient_coupling (1/16777216)) fp32_exp_exact_coefficients fp32_exp_reference_coefficients.
Proof.
 unfold fp32_exp_exact_coefficients,fp32_exp_reference_coefficients,fp32_exp_coefficients.
 cbn [map seq].
 apply Forall2_cons;[exact exp_coefficient_error_0|].
 apply Forall2_cons;[exact exp_coefficient_error_1|].
 apply Forall2_cons;[exact exp_coefficient_error_2|].
 apply Forall2_cons;[exact exp_coefficient_error_3|].
 apply Forall2_cons;[exact exp_coefficient_error_4|].
 apply Forall2_cons;[exact exp_coefficient_error_5|].
 apply Forall2_cons;[exact exp_coefficient_error_6|].
 apply Forall2_cons;[exact exp_coefficient_error_7|].
 apply Forall2_cons;[exact exp_coefficient_error_8|].
 apply Forall2_cons;[exact exp_coefficient_error_9|].
 apply Forall2_cons;[exact exp_coefficient_error_10|].
 constructor.
Qed.
