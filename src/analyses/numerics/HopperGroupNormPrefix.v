(** Bind the shared Hopper Swish prefix to the original real linear
    contraction and the original channel bias words. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra.
From Flocq.IEEE754 Require Import Binary.
From Kcert.Spec.ir Require Import FloatingHardware FloatingCompute FloatingResult.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge FloatingExpInput
  FloatingApproxRounding FloatingHardwareWords FloatingHardwareBound FloatingHardwareContract
  PolicyOperations PolicyActivations HopperGroupNormArithmetic.
From Kcert.Spec.profiles.h100_v0 Require Import Division Rsqrt HardwareArithmetic.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import PolicyNormalization.
From Kcert.Analyses.numerics Require Import WgmmaRnaGroupNormArithmetic HopperGroupNormCertificate.
Open Scope R_scope.

Definition hgn_negated_ref x :=
  Binary.Bopp _ _ (fun _=>reference_nan Binary32) (reference_from_bits Binary32 x).
Definition hgn_negated_word x := reference_to_bits Binary32 (hgn_negated_ref x).

Lemma hgn_negated_finite : forall x,
  policy_finite x -> policy_finite (hgn_negated_word x) /\ fp32_word_real (hgn_negated_word x)= -fp32_word_real x.
Proof.
  intros x [_ F];unfold hgn_negated_word,fp32_word_real.
  rewrite reference_value_roundtrip.
  unfold hgn_negated_ref;split.
  - split;[apply reference_bits_valid|].
    rewrite reference_value_roundtrip.
    destruct (reference_from_bits Binary32 x);try discriminate F;reflexivity.
  - apply Binary.B2R_Bopp.
Qed.

Lemma hgn_negative_log2_product : forall x,
  policy_finite x ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply (hgn_negated_word x) fp32_hw_log2e=
    Some (wgrn_exp_input x).
Proof.
  intros x [X F].
  pose proof (proj1 (hgn_negated_finite x (conj X F))) as [Neg _].
  unfold wgrn_exp_input,policy_multiply,policy_binary.
  unfold floating_compute_binary.
  rewrite (proj2 (floating_raw_validb_spec _ _) X),
    (proj2 (floating_raw_validb_spec _ _) Neg).
  change (floating_raw_validb Binary32 fp32_hw_log2e) with true.
  change (floating_raw_validb Binary32 wgrn_minus_log2_e) with true.
  change (floating_compute_decode Binary32 fp32_hw_log2e) with (SpecFloat.S754_finite false 12102203%positive (-23)%Z).
  change (floating_compute_decode Binary32 wgrn_minus_log2_e) with (SpecFloat.S754_finite true 12102203%positive (-23)%Z).
  rewrite !compute_decode_reference.
  unfold hgn_negated_word;rewrite reference_value_roundtrip;unfold hgn_negated_ref.
  destruct (reference_from_bits Binary32 x);try discriminate F;destruct s;reflexivity.
Qed.

Lemma hgn_ex2_permitted : forall hw rcp lg2 ops t,
  h100_fp32_approx_instructions_conformance hw (fun a b=>wgrn_ex2 ops a=b) rcp lg2 ->
  floating_raw_valid Binary32 t -> fp32_ex2_approx_permitted t (wgrn_ex2 ops t).
Proof.
  intros hw rcp lg2 ops t [Documented Native] Valid.
  pose proof (hardware_ex2_documented hw Documented t Valid) as Allowed.
  destruct (device_ex2_is_hw_ex2 _ _ _ _ Native t _ Valid eq_refl) as [_ [Result [Same|[A B]]]].
  - rewrite <-Same;exact Allowed.
  - unfold floating_is_nan in A,B;fold (fp32_hw_class (hardware_ex2 hw t)) in A.
    fold (fp32_hw_class (wgrn_ex2 ops t)) in B.
    destruct Allowed as [_ [_ Allowed]].
    unfold fp32_ex2_approx_permitted;split;[exact Valid|split;[exact Result|]].
    destruct (fp32_hw_class t);try (rewrite Allowed in A;discriminate).
    + destruct Allowed as [_ Allowed];rewrite A in Allowed;contradiction.
    + destruct (fp32_hw_negative t);rewrite Allowed in A;discriminate.
    + exact B.
Qed.

Definition hgn_exp_error linear :=
  fp32_exp_hw_rho (-fp32_word_real linear)*exp(-fp32_word_real linear)+policy_exp_floor.

Lemma hgn_exp_bound : forall hw rcp lg2 ops linear,
  h100_fp32_approx_instructions_conformance hw (fun a b=>wgrn_ex2 ops a=b) rcp lg2 -> policy_finite linear ->
  policy_finite (wgrn_ex2 ops (wgrn_exp_input linear)) ->
  Rabs (fp32_word_real (wgrn_ex2 ops (wgrn_exp_input linear))-exp(-fp32_word_real linear))<=hgn_exp_error linear.
Proof.
  intros hw rcp lg2 ops linear Ex2 Linear Observed.
  destruct (hgn_negated_finite linear Linear) as [[Valid Finite] Value].
  pose proof (hgn_negative_log2_product linear Linear) as P.
  pose proof (floating_compute_binary_valid _ _ _ _ _ _ P) as T.
  pose proof (hgn_ex2_permitted hw rcp lg2 ops _ Ex2 T) as Allowed.
  pose proof (fp32_exp_hw_finite_case (hgn_negated_word linear) (wgrn_exp_input linear)
    (wgrn_exp_input linear) (wgrn_ex2 ops (wgrn_exp_input linear)) Valid
    (hw_reference_finite_class _ Valid Finite) P
    (conj T (conj T (or_introl eq_refl))) Allowed) as B.
  unfold fp32_exp_hw_finite_bound in B.
  destruct B as [_ [[_ Error]|[Infinite _]]].
  - rewrite Value in Error;exact Error.
  - rewrite Infinite in Observed;discriminate (proj2 Observed).
Qed.

Definition hgn_ideal_prefix c bias extra :=
  let linear:=c+fp32_word_real bias in
  linear*policy_sigmoid linear+fp32_word_real extra.

Definition hgn_prefix_error ops c bias extra (ideal_dot error_dot:R) :=
  let linear:=wgrn_linear c bias in
  let a:=fp32_word_real linear in
  let ideal:=ideal_dot+fp32_word_real bias in
  let e:=fp32_word_real (wgrn_ex2 ops (wgrn_exp_input linear)) in
  let den:=wgrn_denominator ops linear in
  let q:=wgrn_div ops linear den in
  fp32_u*Rabs (fp32_word_real q+fp32_word_real extra)+wgrn_division_budget linear den q+
    Rabs a*(fp32_u*Rabs (e+1)+hgn_exp_error linear)/(fp32_word_real den*(1+exp(-a)))+
    (1+Rabs ideal/4)*(fp32_u*Rabs (fp32_word_real c+fp32_word_real bias)+error_dot).

Theorem hgn_original_prefix_bound : forall hw rcp lg2 ops c bias extra dot error_dot,
  h100_fp32_approx_instructions_conformance hw (fun a b=>wgrn_ex2 ops a=b) rcp lg2 ->
  h100_div_fp32_swish_conformance (fun a b y=>wgrn_div ops a b=y) ->
  hgn_bound c 4 -> hgn_bound bias 1 -> hgn_bound extra 8 ->
  Rabs (fp32_word_real c-dot)<=error_dot ->
  let linear:=wgrn_linear c bias in
  let exponential:=wgrn_ex2 ops (wgrn_exp_input linear) in
  let denominator:=wgrn_denominator ops linear in
  let q:=wgrn_div ops linear denominator in
  hgn_bound exponential 8 -> hgn_bound q 3 ->
  h100_div_fp32_numerator linear -> h100_div_fp32_denominator denominator ->
  hgn_bound (wgrn_prefix ops c bias extra) 16 /\
  Rabs (fp32_word_real (wgrn_prefix ops c bias extra)-hgn_ideal_prefix dot bias extra)
    <=hgn_prefix_error ops c bias extra dot error_dot.
Proof.
  intros hw rcp lg2 ops c bias extra Dot Err ExpConformance DivConformance C Bias Extra DotErr linear exponential denominator q
    Exp Q Numerator Denominator.
  assert (LinearRoom:hgn_room (fp32_word_real c+fp32_word_real bias))
    by (apply (hgn_sum_room _ _ 4 1 C Bias);unfold policy_overflow;lra).
  destruct (policy_add_relative c bias (proj1 C) (proj1 Bias) LinearRoom) as [Linear [_ LinearRound]].
  change (Rabs (fp32_word_real linear-(fp32_word_real c+fp32_word_real bias))
    <=fp32_u*Rabs (fp32_word_real c+fp32_word_real bias)) in LinearRound.
  assert (LinearError:Rabs (fp32_word_real linear-(Dot+fp32_word_real bias))<=
    fp32_u*Rabs (fp32_word_real c+fp32_word_real bias)+Err).
  { replace (fp32_word_real linear-(Dot+fp32_word_real bias)) with
      ((fp32_word_real linear-(fp32_word_real c+fp32_word_real bias))+(fp32_word_real c-Dot)) by ring.
    pose proof (Rabs_triang (fp32_word_real linear-(fp32_word_real c+fp32_word_real bias)) (fp32_word_real c-Dot));lra. }
  pose proof (hgn_exp_bound hw rcp lg2 ops linear ExpConformance Linear (proj1 Exp)) as EExp.
  fold exponential in EExp.
  destruct policy_one_finite as [One OneV].
  assert (DenRoom:Rabs (fp32_word_real exponential+1)<=policy_overflow).
  { rewrite <-OneV;apply (hgn_sum_room _ _ 8 1 Exp);[split;[exact One|rewrite OneV,Rabs_R1;lra]|
      unfold policy_overflow;lra]. }
  destruct (policy_add_relative exponential policy_one (proj1 Exp) One ltac:(rewrite OneV;exact DenRoom)) as [FinDen _].
  change (policy_finite denominator) in FinDen.
  assert (DenPositive:1<=fp32_word_real denominator).
  { rewrite <-OneV. apply fp32_positive_real_nondecreasing.
    unfold h100_div_fp32_denominator,policy_one in *;lia. }
  assert (DivRoom:Rabs (fp32_word_real linear/fp32_word_real denominator)<=policy_overflow).
  { pose proof (proj2 (hgn_add_bounded c bias 4 1 C Bias ltac:(unfold policy_overflow;lra))) as L.
    change (Rabs (fp32_word_real linear)<=2*(4+1)) in L.
    unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/fp32_word_real denominator)) by
      (apply Rlt_le,Rinv_0_lt_compat;lra).
    assert (Inv:/fp32_word_real denominator<=1).
    { replace (1:R) with (/1) by apply Rinv_1;apply Rinv_le_contravar;lra. }
    pose proof (Rinv_0_lt_compat (fp32_word_real denominator) ltac:(lra)).
    pose proof (Rabs_pos (fp32_word_real linear));unfold policy_overflow;nra. }
  destruct (wgrn_division_real_bound ops linear denominator DivConformance Numerator Denominator
    Linear FinDen ltac:(lra) DivRoom) as [_ EDiv].
  change (Rabs (fp32_word_real q-fp32_word_real linear/fp32_word_real denominator)
    <=wgrn_division_budget linear denominator q) in EDiv.
  assert (OutRoom:Rabs (fp32_word_real q+fp32_word_real extra)<=policy_overflow)
    by (apply (hgn_sum_room _ _ 3 8 Q Extra);unfold policy_overflow;lra).
  destruct (wgrn_swish_prefix_error c bias extra exponential q (Dot+fp32_word_real bias) _ _ _
    (proj1 C) (proj1 Bias) (proj1 Extra) (proj1 Exp) (proj1 Q)
    LinearError EExp DenRoom ltac:(change (0<fp32_word_real denominator);lra) EDiv OutRoom) as [Finite Error].
  split.
  - split;[exact Finite|].
    destruct (policy_add_relative q extra (proj1 Q) (proj1 Extra) OutRoom) as [_ [_ Round]].
    pose proof (proj2 Q);pose proof (proj2 Extra);pose proof (Rabs_triang (fp32_word_real q) (fp32_word_real extra)).
    change (Rabs (fp32_word_real (policy_add q extra))<=16).
    pose proof (Rabs_triang (fp32_word_real (policy_add q extra)-(fp32_word_real q+fp32_word_real extra))
      (fp32_word_real q+fp32_word_real extra)) as Last.
    replace (fp32_word_real (policy_add q extra)) with
      ((fp32_word_real (policy_add q extra)-(fp32_word_real q+fp32_word_real extra))+
        (fp32_word_real q+fp32_word_real extra)) at 1 by ring.
    rewrite fp32_u_value in Round;lra.
  - exact Error.
Qed.

Definition hgn_prefix_in_range ops c bias extra :=
  hgn_bound c 4 /\ hgn_bound bias 1 /\ hgn_bound extra 8 /\
  let linear:=wgrn_linear c bias in
  let exp:=wgrn_ex2 ops (wgrn_exp_input linear) in
  let den:=wgrn_denominator ops linear in
  hgn_bound exp 8 /\ hgn_bound (wgrn_div ops linear den) 3 /\
  h100_div_fp32_numerator linear /\ h100_div_fp32_denominator den.

Definition hgn_ideal_group_output values j gain offset :=
  wgrn_ideal_center values j/sqrt (policy_variance 64 values+fp32_word_real wgrn_epsilon)*
    fp32_word_real gain+fp32_word_real offset.

Theorem hgn_original_group_bound : forall hw rcp lg2 S ops C B X D E (lane j:nat) gain offset,
  (forall l,(hgn_depth (hgn_tree S l)<=10)%nat) ->
  h100_fp32_approx_instructions_conformance hw (fun a b=>wgrn_ex2 ops a=b) rcp lg2 ->
  h100_div_fp32_swish_conformance (fun a b y=>wgrn_div ops a b=y) ->
  h100_rsqrt_fp32_positive_normal_conformance (fun a b=>wgrn_rsqrt ops a=b) ->
  (forall i,hgn_prefix_in_range ops (C i) (B i) (X i)) ->
  (forall i,Rabs (fp32_word_real (C i)-D i)<=E i) ->
  hgn_bound gain 8 -> hgn_bound offset 8 ->
  let W i:=wgrn_prefix ops (C i) (B i) (X i) in
  let V i:=hgn_ideal_prefix (D i) (B i) (X i) in
  let error i:=hgn_prefix_error ops (C i) (B i) (X i) (D i) (E i) in
  h100_rsqrt_fp32_normal (hgn_shifted S W lane) ->
  hgn_bound (wgrn_rsqrt ops (hgn_shifted S W lane)) 8 ->
  policy_finite (hgn_output S ops W lane j gain offset) /\
  Rabs (fp32_word_real (hgn_output S ops W lane j gain offset)-hgn_ideal_group_output V j gain offset)
    <=hgn_output_budget S ops W V error lane j gain offset.
Proof.
  intros hw rcp lg2 S ops C B X D E lane j gain offset Depth Exp Div Sqrt P Dot G O W V error Shifted Inverse.
  apply hgn_source_prefix_group_bound;try assumption.
  intros i;destruct (P i) as [CR [BR [XR [ExpRange [Q [Num Den]]]]]].
  exact (hgn_original_prefix_bound hw rcp lg2 _ _ _ _ _ _ Exp Div CR BR XR (Dot i) ExpRange Q Num Den).
Qed.
