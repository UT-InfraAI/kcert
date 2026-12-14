(** * Numerical-policy library (#418): exact selection-based maxima.
    The ordered maximum of the sources is a pair of selections,
    [gt = x > acc; ordered = gt ? x : acc; next = isnan(x) ? x : ordered]:
    the first strictly greater value, else the latest NaN. On finite words it
    is the exact real maximum and always one of its input words, so every
    maximum fold is exact and its result is attained by an input. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Floats.SpecFloat.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingComputeBridge
 FloatingExpInput PolicyOperations.
Open Scope R_scope.

Definition policy_compare predicate x y :=
 match floating_compute_compare Binary32 predicate x y with Some b=>b | None=>false end.
Definition policy_max_step acc value :=
 if policy_compare FloatUnordered value value then value
 else if policy_compare FloatOrderedGreater value acc then value else acc.
Fixpoint policy_max_fold acc n (value:nat->Z) :=
 match n with O=>acc | S k=>policy_max_step (policy_max_fold acc k value) (value k) end.

Lemma policy_compare_finite : forall predicate x y,policy_finite x -> policy_finite y ->
 policy_compare predicate x y=floating_compare_result predicate (Some (Rcompare (fp32_word_real x) (fp32_word_real y))).
Proof.
 intros predicate x y [VX FX] [VY FY].
 unfold policy_compare,floating_compute_compare.
 rewrite (proj2 (floating_raw_validb_spec _ _) VX),(proj2 (floating_raw_validb_spec _ _) VY);cbn [andb].
 rewrite !compute_decode_reference.
 replace (SFcompare (Binary.B2SF _ _ (reference_from_bits Binary32 x)) (Binary.B2SF _ _ (reference_from_bits Binary32 y)))
  with (Binary.Bcompare _ _ (reference_from_bits Binary32 x) (reference_from_bits Binary32 y))
  by (unfold Binary.Bcompare,BinarySingleNaN.Bcompare;rewrite !Binary.B2SF_B2BSN;reflexivity).
 rewrite Binary.Bcompare_correct by assumption;reflexivity.
Qed.
Lemma policy_decode_finite : forall x,policy_finite x ->
 (exists s,floating_compute_decode Binary32 x=S754_zero s) \/
 (exists s m e,floating_compute_decode Binary32 x=S754_finite s m e).
Proof.
 intros x [_ Finite];pose proof (compute_decode_finite Binary32 x) as Decoded;rewrite Finite in Decoded.
 destruct (floating_compute_decode Binary32 x) as [s|s| |s m e];cbn in Decoded;try discriminate;
  [left;exists s|right;exists s,m,e];reflexivity.
Qed.
Lemma policy_negative_infinity_decode : floating_compute_decode Binary32 policy_negative_infinity=S754_infinity true.
Proof. vm_compute;reflexivity. Qed.
Lemma policy_negative_infinity_valid : floating_raw_valid Binary32 policy_negative_infinity.
Proof. unfold floating_raw_valid,policy_negative_infinity;cbn;lia. Qed.
Lemma policy_compare_above_negative_infinity : forall predicate x,policy_finite x ->
 policy_compare predicate x policy_negative_infinity=floating_compare_result predicate (Some Gt).
Proof.
 intros predicate x X;unfold policy_compare,floating_compute_compare.
 rewrite (proj2 (floating_raw_validb_spec _ _) (proj1 X)),
  (proj2 (floating_raw_validb_spec _ _) policy_negative_infinity_valid),policy_negative_infinity_decode;cbn [andb].
 destruct (policy_decode_finite x X) as [[s ->]|[s [m [e ->]]]];reflexivity.
Qed.
Lemma policy_compare_below_negative_infinity : forall predicate x,policy_finite x ->
 policy_compare predicate policy_negative_infinity x=floating_compare_result predicate (Some Lt).
Proof.
 intros predicate x X;unfold policy_compare,floating_compute_compare.
 rewrite (proj2 (floating_raw_validb_spec _ _) (proj1 X)),
  (proj2 (floating_raw_validb_spec _ _) policy_negative_infinity_valid),policy_negative_infinity_decode;cbn [andb].
 destruct (policy_decode_finite x X) as [[s ->]|[s [m [e ->]]]];reflexivity.
Qed.
Lemma policy_unordered_finite : forall x,policy_finite x -> policy_compare FloatUnordered x x=false.
Proof. intros x X;rewrite policy_compare_finite by assumption;reflexivity. Qed.
Lemma policy_less_equal_real : forall x y,policy_finite x -> policy_finite y ->
 policy_compare FloatOrderedLessEqual x y=true <-> fp32_word_real x<=fp32_word_real y.
Proof.
 intros x y X Y;rewrite policy_compare_finite by assumption;cbn.
 destruct (Rcompare_spec (fp32_word_real x) (fp32_word_real y));cbn;split;intros;
  try reflexivity;try discriminate;lra.
Qed.

Lemma policy_max_step_negative_infinity : forall x,policy_finite x ->
 policy_max_step policy_negative_infinity x=x.
Proof.
 intros x X;unfold policy_max_step;rewrite policy_unordered_finite,policy_compare_above_negative_infinity by assumption.
 reflexivity.
Qed.
Theorem policy_max_step_finite : forall acc x,policy_finite acc -> policy_finite x ->
 policy_finite (policy_max_step acc x) /\
 fp32_word_real (policy_max_step acc x)=Rmax (fp32_word_real acc) (fp32_word_real x).
Proof.
 intros acc x A X;unfold policy_max_step;rewrite policy_unordered_finite by assumption.
 rewrite policy_compare_finite by assumption;cbn.
 destruct (Rcompare_spec (fp32_word_real x) (fp32_word_real acc)) as [Less|Equal|Greater];cbn.
 - split;[exact A|rewrite Rmax_left;lra].
 - split;[exact A|rewrite Rmax_left;lra].
 - split;[exact X|rewrite Rmax_right;lra].
Qed.

(** A maximum fold from a finite word. *)
Theorem policy_max_fold_finite : forall n acc value,policy_finite acc ->
 (forall j,(j<n)%nat->policy_finite (value j)) ->
 policy_finite (policy_max_fold acc n value) /\
 fp32_word_real acc<=fp32_word_real (policy_max_fold acc n value) /\
 (forall j,(j<n)%nat->fp32_word_real (value j)<=fp32_word_real (policy_max_fold acc n value)) /\
 (fp32_word_real (policy_max_fold acc n value)=fp32_word_real acc \/
  exists j,(j<n)%nat /\ fp32_word_real (policy_max_fold acc n value)=fp32_word_real (value j)).
Proof.
 induction n as [|n IH];intros acc value A Values;cbn [policy_max_fold].
 - split;[exact A|split;[lra|split;[intros;lia|left;reflexivity]]].
 - destruct (IH acc value A ltac:(intros;apply Values;lia)) as [F [Lower [Upper Attained]]].
   destruct (policy_max_step_finite _ (value n) F (Values n ltac:(lia))) as [F' Value].
   rewrite Value;split;[exact F'|].
   pose proof (Rmax_l (fp32_word_real (policy_max_fold acc n value)) (fp32_word_real (value n))).
   pose proof (Rmax_r (fp32_word_real (policy_max_fold acc n value)) (fp32_word_real (value n))).
   split;[lra|split].
   + intros j Range;destruct (Nat.eq_dec j n) as [->|Other];[lra|pose proof (Upper j ltac:(lia));lra].
   + destruct (Rle_dec (fp32_word_real (policy_max_fold acc n value)) (fp32_word_real (value n))) as [Le|Gt].
     * rewrite Rmax_right by exact Le;right;exists n;split;[lia|reflexivity].
     * rewrite Rmax_left by lra.
       destruct Attained as [Same|[j [Range Same]]];[left;exact Same|right;exists j;split;[lia|exact Same]].
Qed.
(** A maximum fold from [-inf] over at least one finite word is the exact,
    attained maximum of its inputs. *)
Theorem policy_max_fold_negative_infinity : forall n value,(0<n)%nat ->
 (forall j,(j<n)%nat->policy_finite (value j)) ->
 policy_finite (policy_max_fold policy_negative_infinity n value) /\
 (forall j,(j<n)%nat->fp32_word_real (value j)<=fp32_word_real (policy_max_fold policy_negative_infinity n value)) /\
 exists j,(j<n)%nat /\ fp32_word_real (policy_max_fold policy_negative_infinity n value)=fp32_word_real (value j).
Proof.
 induction n as [|n IH];intros value Positive Values;[lia|cbn [policy_max_fold]].
 destruct n as [|n].
 - cbn [policy_max_fold];rewrite policy_max_step_negative_infinity by (apply Values;lia).
   split;[apply Values;lia|split;[intros j Range;replace j with 0%nat by lia;lra|exists 0%nat;split;[lia|reflexivity]]].
 - destruct (IH value ltac:(lia) ltac:(intros;apply Values;lia)) as [F [Upper [k [Range Attained]]]].
   destruct (policy_max_step_finite _ (value (S n)) F (Values (S n) ltac:(lia))) as [F' Value].
   rewrite Value;split;[exact F'|].
   set (previous:=policy_max_fold policy_negative_infinity (S n) value) in *.
   pose proof (Rmax_l (fp32_word_real previous) (fp32_word_real (value (S n)))).
   pose proof (Rmax_r (fp32_word_real previous) (fp32_word_real (value (S n)))).
   split.
   + intros j JRange;destruct (Nat.eq_dec j (S n)) as [->|Other];[lra|pose proof (Upper j ltac:(lia));lra].
   + destruct (Rle_dec (fp32_word_real previous) (fp32_word_real (value (S n)))) as [Le|Gt].
     * rewrite Rmax_right by exact Le;exists (S n);split;[lia|reflexivity].
     * rewrite Rmax_left by lra;exists k;split;[lia|exact Attained].
Qed.
