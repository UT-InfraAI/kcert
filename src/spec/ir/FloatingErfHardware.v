(** Fixed graph of fp32-erf-hw/v1. Only 1 <= |x| < 4 consults the
    hardware exponential. Outside this interval the result is the existing
    small polynomial, signed saturation, or canonical NaN. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia Strings.String.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingScalarChoices FloatingChoicePatch
 FloatingApproxSoftware FloatingErfSoftware FloatingResult.
Local Open Scope Z_scope.

Definition fp32_erf_hw_profile := "fp32-erf-hw/v1"%string.
Definition erh_magnitude x := x mod 2147483648.
Definition erh_middle x := (1065353216 <=? erh_magnitude x) && (erh_magnitude x <? 1082130432).
Definition erh_shift x := fp32_reference_binary 0 ComputeAdd (erh_magnitude x) 3212836864.
Definition erh_argument x :=
 let v := erh_shift x in
 let p2 := fp32_reference_fma 0 1004111798 v 3173142397 in
 let p1 := fp32_reference_fma 0 p2 v 3210210301 in
 let p0 := fp32_reference_fma 0 p1 v 3223905467 in
 fp32_reference_fma 0 p0 v 0.
Definition erh_unsigned e := fp32_reference_fma 0 3189838603 e 1065353216.
Definition erh_signed x e := fp32_word_wrap (erh_unsigned e + (x - erh_magnitude x)).

Definition fp32_erf_hw_compute_with (exp_word:Z->option Z) x :=
 if erh_middle x then
   if floating_raw_validb Binary32 x then option_map (erh_signed x) (exp_word (erh_argument x)) else None
 else fp32_erf_approx x.

Lemma erh_argument_valid : forall x, floating_raw_valid Binary32 (erh_argument x).
Proof.
 intros x. unfold erh_argument,erh_shift,erh_magnitude.
 pose proof (fp32_erf_magnitude_valid x) as M.
 assert (B:forall op a b, floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
   floating_raw_valid Binary32 (fp32_reference_binary 0 op a b)) by
   (intros;apply (fp32_choice_binary_valid fp32_reference_choices 0);assumption).
 assert (F:forall a b c, floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b -> floating_raw_valid Binary32 c ->
   floating_raw_valid Binary32 (fp32_reference_fma 0 a b c)) by
   (intros;apply (fp32_choice_fma_valid fp32_reference_choices 0);assumption).
 apply F; repeat first [assumption | apply fp32_constant_valid;lia | apply F | apply B].
Qed.

Lemma erh_nan_outside : forall x, floating_raw_valid Binary32 x -> floating_is_nan Binary32 x -> erh_middle x=false.
Proof.
 intros x Valid Nan. apply floating_nanb_spec in Nan. rewrite fp32_nan_guard_magnitude in Nan by assumption.
 apply Z.ltb_lt in Nan. unfold erh_middle,erh_magnitude.
 rewrite (proj2 (Z.ltb_ge (x mod 2147483648) 1082130432) ltac:(lia));apply Bool.andb_false_r.
Qed.
