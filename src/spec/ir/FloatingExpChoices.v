(** * The fixed exp graph with permitted per-site arithmetic NaN choices.
    Integer guards and value transport remain exact. *)
From Stdlib Require Import ZArith.ZArith Lists.List.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices
 FloatingExpSoftware FloatingExpGuarded.
Import ListNotations.
Fixpoint fp32_exp_choice_horner choices argument coefficients : Z := match coefficients with
 | []=>0%Z | [coefficient]=>coefficient
 | coefficient::tail=>fp32_choice_fma choices (6+2*length coefficients)%nat argument
    (fp32_exp_choice_horner choices argument tail) coefficient end.
Fixpoint fp32_exp_choice_squares choices count value : Z := match count with
 | O=>value | S previous=>let before:=fp32_exp_choice_squares choices previous value in
    fp32_choice_binary choices (28+count)%nat ComputeMultiply before before end.
Definition fp32_exp_choice_core choices magnitude :=
 let reduced:=fp32_choice_binary choices 7 ComputeMultiply magnitude 1006632960 in
 let polynomial:=fp32_exp_choice_horner choices reduced fp32_exp_coefficients in
 let power:=fp32_exp_choice_squares choices 6 polynomial in
 let inverse:=fp32_choice_binary choices 36 ComputeDivide 1065353216 power in
 (fp32_choice_binary choices 37 ComputeMultiply inverse inverse,
  fp32_choice_binary choices 38 ComputeMultiply power power).
Definition fp32_exp_choice_eager choices raw : option Z :=
 if floating_raw_validb Binary32 raw then
 let magnitude:=fp32_exp_magnitude raw in
 let '(negative,positive):=fp32_exp_choice_core choices magnitude in
 Some (if Z.ltb 2139095040 magnitude then floating_compute_nan Binary32 else
   if Z.leb magnitude fp32_exp_tiny_cutoff then 1065353216 else
   if Z.leb 2147483648 raw then
     if Z.leb 1120927744 magnitude then 0 else negative
   else if Z.leb 1118961664 magnitude then 2139095040 else positive)
 else None.
Theorem fp32_exp_choice_horner_valid : forall choices argument coefficients,
 floating_raw_valid Binary32 argument -> Forall (floating_raw_valid Binary32) coefficients ->
 floating_raw_valid Binary32 (fp32_exp_choice_horner choices argument coefficients).
Proof.
 intros choices argument coefficients;induction coefficients as [|coefficient tail IH];intros Valid Coefficients.
 - vm_compute;intuition discriminate.
 - inversion Coefficients;subst;destruct tail as [|next rest].
   + exact H1.
   + cbn [fp32_exp_choice_horner];apply fp32_choice_fma_valid;try assumption;apply IH;assumption.
Qed.
Theorem fp32_exp_choice_squares_valid : forall choices count value,
 floating_raw_valid Binary32 value -> floating_raw_valid Binary32 (fp32_exp_choice_squares choices count value).
Proof.
 intros choices count;induction count;intros value Valid;cbn [fp32_exp_choice_squares];[exact Valid|].
 apply fp32_choice_binary_valid;apply IHcount;assumption.
Qed.
Theorem fp32_exp_choice_core_valid : forall choices magnitude,
 floating_raw_valid Binary32 magnitude ->
 floating_raw_valid Binary32 (fst (fp32_exp_choice_core choices magnitude)) /\
 floating_raw_valid Binary32 (snd (fp32_exp_choice_core choices magnitude)).
Proof.
 intros choices magnitude Valid;unfold fp32_exp_choice_core.
 assert (Scale:floating_raw_valid Binary32 1006632960) by (vm_compute;intuition discriminate).
 assert (One:floating_raw_valid Binary32 1065353216) by (vm_compute;intuition discriminate).
 pose proof (fp32_choice_binary_valid choices 7 ComputeMultiply magnitude 1006632960 Valid Scale) as Reduced.
 pose proof (fp32_exp_choice_horner_valid choices _ fp32_exp_coefficients Reduced fp32_exp_coefficients_valid) as Polynomial.
 pose proof (fp32_exp_choice_squares_valid choices 6 _ Polynomial) as Power.
 pose proof (fp32_choice_binary_valid choices 36 ComputeDivide 1065353216 _ One Power) as Inverse.
 split;cbn [fst snd];apply fp32_choice_binary_valid;assumption.
Qed.
Theorem fp32_exp_choice_eager_valid : forall choices raw result,
 fp32_exp_choice_eager choices raw=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros choices raw result Computed;unfold fp32_exp_choice_eager in Computed.
 destruct (floating_raw_validb Binary32 raw);[|discriminate].
 pose proof (fp32_exp_choice_core_valid choices (fp32_exp_magnitude raw) (fp32_exp_magnitude_valid raw)) as [Negative Positive].
 destruct (fp32_exp_choice_core choices (fp32_exp_magnitude raw)) as [negative positive].
 cbn [fst snd] in Negative,Positive.
 repeat match type of Computed with context[if ?test then _ else _]=>destruct test end;
 injection Computed as <-;try assumption;vm_compute;intuition discriminate.
Qed.
