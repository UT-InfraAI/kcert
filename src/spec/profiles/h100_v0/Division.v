(** The non-FTZ [div.approx.f32] operation approved for the #37 Swish.
    The PTX ISA 9.7.3.8 gives a maximum error of 2 ulps on denominators
    with magnitude in [2^-126, 2^126]. The CUDA Programming Guide's
    intrinsic accuracy table uses the correctly rounded FP32 quotient and
    lists [__fdividef] at two ulps on the same interval. This premise uses
    the positive [1, 2^126] subrange and a numerator below 2^127 in
    magnitude to leave headroom at the overflow boundary.

    Counting adjacent representable words gives the specified rounded
    reference, includes subnormals, and counts the two signed zeros at the
    same point. It does not assert two ulps from the exact real quotient:
    the Vista GH200 found counterexamples to that stronger statement. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lia Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute FloatingHardware.
Local Open Scope Z_scope.

Definition h100_div_fp32_profile := "h100-div-fp32-swish/v1"%string.
Definition h100_div_fp32_instruction := "div.approx.f32"%string.
Definition h100_div_fp32_finite x :=
  floating_raw_valid Binary32 x /\ x mod 2^31 < 0x7f800000.
Definition h100_div_fp32_numerator x :=
  floating_raw_valid Binary32 x /\ x mod 2^31 < 0x7f000000.
Definition h100_div_fp32_denominator b := 0x3f800000<=b<=0x7e800000.
Definition h100_div_fp32_word_order x :=
  let magnitude:=x mod 2^31 in if 2^31<=?x then -magnitude else magnitude.
Definition h100_div_fp32_rounded a b := floating_compute_binary Binary32 NearestEven ComputeDivide a b.
Definition h100_div_fp32_permitted a b y :=
  h100_div_fp32_numerator a /\ h100_div_fp32_denominator b /\ h100_div_fp32_finite y /\
  exists r,h100_div_fp32_rounded a b=Some r /\ h100_div_fp32_finite r /\
  Z.abs (h100_div_fp32_word_order y-h100_div_fp32_word_order r)<=2.
Definition h100_div_fp32_swish_conformance (native:Z->Z->Z->Prop) : Prop :=
  forall a b y,h100_div_fp32_numerator a -> h100_div_fp32_denominator b ->
  native a b y -> h100_div_fp32_permitted a b y.

Lemma h100_div_fp32_numerator_finite : forall a,h100_div_fp32_numerator a -> h100_div_fp32_finite a.
Proof. intros a [A Range];split;[exact A|lia]. Qed.
Lemma h100_div_fp32_permitted_valid : forall a b y,h100_div_fp32_permitted a b y ->
  floating_raw_valid Binary32 a /\ floating_raw_valid Binary32 b /\ floating_raw_valid Binary32 y.
Proof.
  intros a b y [[AV _] [Range [[YV _] _]]].
  split;[exact AV|split;[|exact YV]].
  unfold h100_div_fp32_denominator in Range. change (0<=b<4294967296). lia.
Qed.

Lemma h100_div_fp32_one : h100_div_fp32_permitted fp32_hw_one fp32_hw_one fp32_hw_one.
Proof.
  refine (conj _ (conj _ (conj _ (ex_intro _ 1065353216 _))));
    vm_compute;repeat split;congruence.
Qed.
Lemma h100_div_fp32_subnormal : h100_div_fp32_permitted 2 1073741824 1.
Proof.
  refine (conj _ (conj _ (conj _ (ex_intro _ 1 _))));
    vm_compute;repeat split;congruence.
Qed.
Lemma h100_div_fp32_signed_zero : h100_div_fp32_word_order fp32_hw_negative_zero=h100_div_fp32_word_order 0.
Proof. reflexivity. Qed.
Lemma h100_div_fp32_negative : h100_div_fp32_permitted 3212836864 1073741824 3204448256.
Proof.
  refine (conj _ (conj _ (conj _ (ex_intro _ 3204448256 _))));
    vm_compute;repeat split;congruence.
Qed.

(** This maximum-error word from the survey is exactly two representable
    steps below the correctly rounded quotient. Its exact quotient error
    in units of its binade is 32092849/15531841, which exceeds two. *)
Lemma h100_div_fp32_vista_witness : h100_div_fp32_permitted 2112545569 1911357249 1266530447.
Proof.
  refine (conj _ (conj _ (conj _ (ex_intro _ 1266530449 _))));
    vm_compute;repeat split;congruence.
Qed.
Lemma h100_div_fp32_vista_exact_real_counterexample :
  Z.abs (fp32_hw_signed_units 1266530447 * fp32_hw_units 1911357249 -
         fp32_hw_signed_units 2112545569 * 2^149) > 2 * 2^149 * fp32_hw_units 1911357249.
Proof. vm_compute;reflexivity. Qed.
