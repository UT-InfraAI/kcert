(** * Constructive finite realization of permitted native arithmetic choices.
    Patches are limited to one instruction site and one exact operand tuple. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices.
Definition fp32_reference_binary (_:nat) operation first second :=
 match floating_compute_binary Binary32 NearestEven operation first second with Some result=>result|None=>0%Z end.
Definition fp32_reference_fma (_:nat) first second third :=
 match floating_compute_fma Binary32 NearestEven first second third with Some result=>result|None=>0%Z end.
Definition fp32_reference_choices : fp32_arithmetic_choices.
Proof.
 refine {|fp32_choice_binary:=fp32_reference_binary;fp32_choice_fma:=fp32_reference_fma|}.
 - intros site operation first second reference First Second Computed.
   unfold fp32_reference_binary;rewrite Computed;apply floating_result_equiv_refl.
   eapply floating_compute_binary_valid;exact Computed.
 - intros site first second third reference First Second Third Computed.
   unfold fp32_reference_fma;rewrite Computed;apply floating_result_equiv_refl.
   eapply floating_compute_fma_valid;exact Computed.
Defined.
Definition fp32_binary_code_eq_dec (left right:floating_compute_binary_operation) : {left=right}+{left<>right}.
Proof. decide equality. Defined.
Definition fp32_patch_binary_function choices site operation first second actual other code x y :=
 if Nat.eq_dec other site then if fp32_binary_code_eq_dec code operation then
  if Z.eq_dec x first then if Z.eq_dec y second then actual else fp32_choice_binary choices other code x y
  else fp32_choice_binary choices other code x y
 else fp32_choice_binary choices other code x y
 else fp32_choice_binary choices other code x y.
Definition fp32_patch_binary (choices:fp32_arithmetic_choices) (site:nat)
 (operation:floating_compute_binary_operation) (first second actual:Z)
 (Permitted:forall reference,floating_compute_binary Binary32 NearestEven operation first second=Some reference ->
  floating_result_equiv Binary32 reference actual) : fp32_arithmetic_choices.
Proof.
 refine {|fp32_choice_binary:=fp32_patch_binary_function choices site operation first second actual;
          fp32_choice_fma:=fp32_choice_fma choices|}.
 - intros other code x y reference X Y Computed;unfold fp32_patch_binary_function.
   destruct (Nat.eq_dec other site);[subst other|apply fp32_choice_binary_coupled;assumption].
   destruct (fp32_binary_code_eq_dec code operation);[subst code|apply fp32_choice_binary_coupled;assumption].
   destruct (Z.eq_dec x first);[subst x|apply fp32_choice_binary_coupled;assumption].
   destruct (Z.eq_dec y second);[subst y;apply Permitted;assumption|apply fp32_choice_binary_coupled;assumption].
 - intros;apply fp32_choice_fma_coupled;assumption.
Defined.
Definition fp32_patch_fma_function choices site first second third actual other x y z :=
 if Nat.eq_dec other site then if Z.eq_dec x first then if Z.eq_dec y second then
  if Z.eq_dec z third then actual else fp32_choice_fma choices other x y z
 else fp32_choice_fma choices other x y z
 else fp32_choice_fma choices other x y z
 else fp32_choice_fma choices other x y z.
Definition fp32_patch_fma (choices:fp32_arithmetic_choices) (site:nat) (first second third actual:Z)
 (Permitted:forall reference,floating_compute_fma Binary32 NearestEven first second third=Some reference ->
  floating_result_equiv Binary32 reference actual) : fp32_arithmetic_choices.
Proof.
 refine {|fp32_choice_binary:=fp32_choice_binary choices;
          fp32_choice_fma:=fp32_patch_fma_function choices site first second third actual|}.
 - intros;apply fp32_choice_binary_coupled;assumption.
 - intros other x y z reference X Y Z Computed;unfold fp32_patch_fma_function.
   destruct (Nat.eq_dec other site);[subst other|apply fp32_choice_fma_coupled;assumption].
   destruct (Z.eq_dec x first);[subst x|apply fp32_choice_fma_coupled;assumption].
   destruct (Z.eq_dec y second);[subst y|apply fp32_choice_fma_coupled;assumption].
   destruct (Z.eq_dec z third);[subst z;apply Permitted;assumption|apply fp32_choice_fma_coupled;assumption].
Defined.
Definition fp32_choices_agree_at left right site :=
 (forall code x y,fp32_choice_binary left site code x y=fp32_choice_binary right site code x y) /\
 (forall x y z,fp32_choice_fma left site x y z=fp32_choice_fma right site x y z).
Theorem fp32_choices_agree_refl : forall choices site,fp32_choices_agree_at choices choices site.
Proof. intros;split;reflexivity. Qed.
Theorem fp32_choices_agree_trans : forall first middle last site,
 fp32_choices_agree_at first middle site -> fp32_choices_agree_at middle last site -> fp32_choices_agree_at first last site.
Proof. intros first middle last site [Binary FMA] [Binary' FMA'];split;intros;etransitivity;[apply Binary|apply Binary'|apply FMA|apply FMA']. Qed.
Theorem fp32_patch_binary_other : forall choices site operation first second actual Permitted other,
 other<>site -> fp32_choices_agree_at (fp32_patch_binary choices site operation first second actual Permitted) choices other.
Proof.
 intros choices site operation first second actual Permitted other Different;split;intros;[|reflexivity].
 cbn [fp32_patch_binary fp32_choice_binary];unfold fp32_patch_binary_function.
 destruct (Nat.eq_dec other site);[contradiction|reflexivity].
Qed.
Theorem fp32_patch_fma_other : forall choices site first second third actual Permitted other,
 other<>site -> fp32_choices_agree_at (fp32_patch_fma choices site first second third actual Permitted) choices other.
Proof.
 intros choices site first second third actual Permitted other Different;split;intros;[reflexivity|].
 cbn [fp32_patch_fma fp32_choice_fma];unfold fp32_patch_fma_function.
 destruct (Nat.eq_dec other site);[contradiction|reflexivity].
Qed.
Theorem fp32_patch_binary_here : forall choices site operation first second actual Permitted,
 fp32_choice_binary (fp32_patch_binary choices site operation first second actual Permitted) site operation first second=actual.
Proof.
 intros;cbn [fp32_patch_binary fp32_choice_binary];unfold fp32_patch_binary_function.
 destruct (Nat.eq_dec site site), (fp32_binary_code_eq_dec operation operation),
  (Z.eq_dec first first),(Z.eq_dec second second);congruence.
Qed.
Theorem fp32_patch_fma_here : forall choices site first second third actual Permitted,
 fp32_choice_fma (fp32_patch_fma choices site first second third actual Permitted) site first second third=actual.
Proof.
 intros;cbn [fp32_patch_fma fp32_choice_fma];unfold fp32_patch_fma_function.
 destruct (Nat.eq_dec site site),(Z.eq_dec first first),(Z.eq_dec second second),(Z.eq_dec third third);congruence.
Qed.
