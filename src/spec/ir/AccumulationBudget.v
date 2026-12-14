(** * Integer error envelopes for finite accumulation traces.
    The local rounding condition is a pass premise. This theorem does not
    assert that an unspecified hardware rounding mode satisfies that premise. *)
From Stdlib Require Import ZArith.ZArith Lia.
Open Scope Z_scope.

Definition budget_ceil numerator denominator := (numerator+denominator-1)/denominator.
Lemma budget_ceil_upper : forall numerator denominator,
  0<denominator -> numerator<=denominator*budget_ceil numerator denominator.
Proof.
  intros numerator denominator Hd;unfold budget_ceil.
  pose proof (Z.div_mod (numerator+denominator-1) denominator ltac:(lia)).
  pose proof (Z.mod_pos_bound (numerator+denominator-1) denominator Hd);lia.
Qed.
Lemma budget_ceil_nonnegative : forall numerator denominator,
  0<=numerator -> 0<denominator -> 0<=budget_ceil numerator denominator.
Proof. intros;unfold budget_ceil;apply Z.div_pos;lia. Qed.
Lemma budget_ceil_mono : forall x y denominator,
  x<=y -> 0<denominator -> budget_ceil x denominator<=budget_ceil y denominator.
Proof. intros;unfold budget_ceil;apply Z.div_le_mono;lia. Qed.

Fixpoint accumulation_error_budget steps denominator noise norm : Z :=
  match steps with
  | O=>0
  | S rest=>let previous:=accumulation_error_budget rest denominator noise norm in
    previous+budget_ceil (norm+previous) denominator+noise
  end.
Lemma accumulation_error_nonnegative : forall steps denominator noise norm,
  0<denominator -> 0<=noise -> 0<=norm ->
  0<=accumulation_error_budget steps denominator noise norm.
Proof.
  induction steps;intros;cbn;[lia|].
  specialize (IHsteps denominator noise norm H H0 H1).
  pose proof (budget_ceil_nonnegative (norm+accumulation_error_budget steps denominator noise norm)
    denominator ltac:(lia) H);lia.
Qed.

Inductive rounded_accumulation denominator noise norm : nat -> Z -> Z -> Prop :=
| RoundedAccumulationZero : rounded_accumulation denominator noise norm O 0 0
| RoundedAccumulationStep : forall count ideal actual term next,
    rounded_accumulation denominator noise norm count ideal actual ->
    Z.abs (ideal+term)<=norm ->
    denominator*Z.abs (next-(actual+term))<=Z.abs (actual+term)+denominator*noise ->
    rounded_accumulation denominator noise norm (S count) (ideal+term) next.

Theorem rounded_accumulation_error : forall denominator noise norm count ideal actual,
  0<denominator -> 0<=noise -> 0<=norm ->
  rounded_accumulation denominator noise norm count ideal actual ->
  Z.abs (actual-ideal)<=accumulation_error_budget count denominator noise norm.
Proof.
  intros denominator noise norm count ideal actual Hd Hnoise Hnorm Htrace.
  induction Htrace as [|count ideal actual term next Htrace IH Hsum Hlocal].
  - cbn;lia.
  - cbn [accumulation_error_budget].
    set (previous:=accumulation_error_budget count denominator noise norm) in *.
    assert (Ha:Z.abs(actual+term)<=norm+previous).
    { replace (actual+term) with ((actual-ideal)+(ideal+term)) by ring.
      pose proof (Z.abs_triangle (actual-ideal) (ideal+term));lia. }
    assert (He:Z.abs(next-(actual+term))<=budget_ceil (norm+previous) denominator+noise).
    { pose proof (budget_ceil_upper (norm+previous) denominator Hd);nia. }
    replace (next-(ideal+term)) with ((next-(actual+term))+(actual-ideal)) by ring.
    pose proof (Z.abs_triangle (next-(actual+term)) (actual-ideal));lia.
Qed.

Definition final_rounding_budget denominator noise norm accumulated :=
  accumulated+budget_ceil (norm+accumulated) denominator+noise.
Theorem final_rounding_error : forall denominator noise norm accumulated ideal value rounded,
  0<denominator -> Z.abs ideal<=norm -> Z.abs(value-ideal)<=accumulated ->
  denominator*Z.abs(rounded-value)<=Z.abs value+denominator*noise ->
  Z.abs(rounded-ideal)<=final_rounding_budget denominator noise norm accumulated.
Proof.
  intros denominator noise norm accumulated ideal value rounded Hd Hnorm Hacc Hround.
  assert (Hv:Z.abs value<=norm+accumulated).
  { replace value with ((value-ideal)+ideal) by ring.
    pose proof (Z.abs_triangle (value-ideal) ideal);lia. }
  pose proof (budget_ceil_upper (norm+accumulated) denominator Hd).
  assert (He:Z.abs(rounded-value)<=budget_ceil (norm+accumulated) denominator+noise) by nia.
  unfold final_rounding_budget;replace (rounded-ideal) with ((rounded-value)+(value-ideal)) by ring.
  pose proof (Z.abs_triangle (rounded-value) (value-ideal));lia.
Qed.
Theorem finite_outputs_budget : forall unit first_budget second_budget ideal first second,
  0<unit -> Z.abs(unit*first-ideal)<=first_budget ->
  Z.abs(unit*second-ideal)<=second_budget ->
  Z.abs(first-second)<=budget_ceil (first_budget+second_budget) unit.
Proof.
  intros unit first_budget second_budget ideal first second Hu Hfirst Hsecond.
  pose proof (Z.abs_triangle (unit*first-ideal) (-(unit*second-ideal))) as Htriangle.
  rewrite Z.abs_opp in Htriangle.
  replace (unit*first-ideal+-(unit*second-ideal)) with (unit*(first-second)) in Htriangle by ring.
  rewrite Z.abs_mul,(Z.abs_eq unit ltac:(lia)) in Htriangle.
  pose proof (budget_ceil_upper (first_budget+second_budget) unit Hu);nia.
Qed.

Theorem accumulation_error_budget_chunks : forall count extra denominator noise norm,
 accumulation_error_budget (count+extra)%nat denominator noise norm=
 accumulation_error_budget count denominator noise norm+
 accumulation_error_budget extra denominator noise
   (norm+accumulation_error_budget count denominator noise norm).
Proof.
 intros count extra;induction extra as [|extra IH];intros denominator noise norm.
 - rewrite Nat.add_0_r;cbn;lia.
 - rewrite Nat.add_succ_r;cbn [accumulation_error_budget];rewrite IH.
   replace (norm+(accumulation_error_budget count denominator noise norm+
     accumulation_error_budget extra denominator noise (norm+accumulation_error_budget count denominator noise norm)))
     with (norm+accumulation_error_budget count denominator noise norm+
       accumulation_error_budget extra denominator noise (norm+accumulation_error_budget count denominator noise norm)) by ring.
   ring.
Qed.

Theorem finite_outputs_three_errors_budget : forall unit ideal source output actual source_error candidate_error rounding_error,
 0<unit ->Z.abs(unit*source-ideal)<=source_error ->Z.abs(actual-ideal)<=candidate_error ->
 Z.abs(unit*output-actual)<=rounding_error ->
 Z.abs(source-output)<=budget_ceil(source_error+candidate_error+rounding_error)unit.
Proof.
 intros unit ideal source output actual source_error candidate_error rounding_error Hu Hs He Hr.
 assert(Hout:Z.abs(unit*output-ideal)<=candidate_error+rounding_error).
 { replace(unit*output-ideal)with((unit*output-actual)+(actual-ideal))by ring.
   pose proof(Z.abs_triangle(unit*output-actual)(actual-ideal));lia. }
 replace(source_error+candidate_error+rounding_error)with(source_error+(candidate_error+rounding_error))by ring.
 eapply finite_outputs_budget;[exact Hu|exact Hs|exact Hout].
Qed.
