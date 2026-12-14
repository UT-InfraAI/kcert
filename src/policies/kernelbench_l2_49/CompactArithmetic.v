(** Hardware arithmetic bounds for the compact channel tail. The lane
    seed and butterfly add order are proved separately. The exponential
    and reciprocal facts are the existing documented target profile. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Floats.SpecFloat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingHardwareBound
  FloatingArithmetic FloatingComputeBridge FloatingHardwareWords FloatingLogBound FloatingSubtraction FlocqBridge
  PolicyActivations PolicyOperations PolicySoftmax PolicySoftmaxWords PolicySums PolicyTransport PolicyWinograd.
From Kcert.Policies.kernelbench_l2_3d_activations Require Import HardwarePolicy.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactChannel.

Open Scope R_scope.

(** The ordered comparison can preserve either zero sign on a tie. Both
    signs give the same exact exponential under the documented profile. *)
Lemma l49_hardware_exp_zero_signs : forall hw,
  fp32_hardware_documented hw ->
  floating_hardware_compute hw HardwareFP32ExpV1 0%Z=Some fp32_hw_one /\
  floating_hardware_compute hw HardwareFP32ExpV1 2147483648%Z=Some fp32_hw_one.
Proof.
  intros hw Documented.
  assert (Plus:floating_raw_valid Binary32 0%Z) by (change (0<=0<4294967296)%Z;lia).
  assert (Minus:floating_raw_valid Binary32 2147483648%Z)
    by (change (0<=2147483648<4294967296)%Z;lia).
  destruct (hardware_ex2_documented hw Documented _ Plus) as [_ [_ Zero]].
  destruct (hardware_ex2_documented hw Documented _ Minus) as [_ [_ NegativeZero]].
  change (hardware_ex2 hw 0%Z=fp32_hw_one) in Zero.
  change (hardware_ex2 hw 2147483648%Z=fp32_hw_one) in NegativeZero.
  assert (TimesPlus:floating_compute_binary Binary32 NearestEven ComputeMultiply 0%Z fp32_hw_log2e=Some 0%Z)
    by (vm_compute;reflexivity).
  assert (TimesMinus:floating_compute_binary Binary32 NearestEven ComputeMultiply 2147483648%Z fp32_hw_log2e=Some 2147483648%Z)
    by (vm_compute;reflexivity).
  cbn [floating_hardware_compute]. unfold fp32_exp_hw_compute.
  rewrite TimesPlus,TimesMinus,Zero,NegativeZero. vm_compute. split;reflexivity.
Qed.

Lemma l49_equal_finite_words : forall left right,
  policy_finite left -> policy_finite right -> fp32_word_real left=fp32_word_real right ->
  left=right \/
    ((left=0%Z \/ left=2147483648%Z) /\ (right=0%Z \/ right=2147483648%Z)).
Proof.
  intros left right [LValid LFinite] [RValid RFinite] Same.
  set (x:=reference_from_bits Binary32 left) in *.
  set (y:=reference_from_bits Binary32 right) in *.
  change (B2R _ _ x=B2R _ _ y) in Same.
  pose proof (reference_bits_roundtrip _ _ LValid) as Left. fold x in Left.
  pose proof (reference_bits_roundtrip _ _ RValid) as Right. fold y in Right.
  destruct x as [sx| | |sx mx ex BX],y as [sy| | |sy my ey BY];try discriminate.
  - right. split.
    + destruct sx; [right|left];symmetry;exact Left.
    + destruct sy; [right|left];symmetry;exact Right.
  - cbn [B2R F2R Fnum Fexp] in Same. symmetry in Same.
    apply Rmult_integral in Same as [Mantissa|Power].
    + apply eq_IZR in Mantissa. destruct sy;discriminate.
    + exfalso. exact (Rgt_not_eq _ _ (bpow_gt_0 radix2 ey) Power).
  - cbn [B2R F2R Fnum Fexp] in Same.
    apply Rmult_integral in Same as [Mantissa|Power].
    + apply eq_IZR in Mantissa. destruct sx;discriminate.
    + exfalso. exact (Rgt_not_eq _ _ (bpow_gt_0 radix2 ex) Power).
  - left. rewrite <-Left,<-Right. f_equal.
    now apply B2R_inj.
Qed.

Lemma l49_hardware_shift_zero_signs : forall hw word,
  fp32_hardware_documented hw -> policy_finite word ->
  floating_hardware_compute hw HardwareFP32ExpV1 (policy_subtract word 0%Z)=
  floating_hardware_compute hw HardwareFP32ExpV1 (policy_subtract word 2147483648%Z).
Proof.
  intros hw word Documented [Valid Finite].
  unfold policy_subtract,policy_binary,floating_compute_binary.
  rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
  change (floating_compute_decode Binary32 0%Z) with (S754_zero false).
  change (floating_compute_decode Binary32 2147483648%Z) with (S754_zero true).
  destruct (l49_hardware_exp_zero_signs hw Documented) as [Positive Negative].
  rewrite compute_decode_reference.
  destruct (reference_from_bits Binary32 word) as [sign| | |sign mantissa exponent proof];try discriminate.
  - destruct sign;[|reflexivity].
    change (floating_hardware_compute hw HardwareFP32ExpV1 2147483648%Z=
      floating_hardware_compute hw HardwareFP32ExpV1 0%Z). now rewrite Positive,Negative.
  - reflexivity.
Qed.

Theorem l49_hardware_shift_same_maximum : forall hw word left right,
  fp32_hardware_documented hw -> policy_finite word ->
  policy_finite left -> policy_finite right -> fp32_word_real left=fp32_word_real right ->
  floating_hardware_compute hw HardwareFP32ExpV1 (policy_subtract word left)=
  floating_hardware_compute hw HardwareFP32ExpV1 (policy_subtract word right).
Proof.
  intros hw word left right Documented Word L R Same.
  destruct (l49_equal_finite_words _ _ L R Same) as [-> | [[-> | ->] [-> | ->]]];try reflexivity.
  - now apply l49_hardware_shift_zero_signs.
  - symmetry. now apply l49_hardware_shift_zero_signs.
Qed.

Lemma l49_encode_non_nan_word : forall word,
  floating_raw_valid Binary32 word -> floating_compute_decode Binary32 word<>S754_nan ->
  floating_compute_encode Binary32 (floating_compute_decode Binary32 word)=word.
Proof.
  intros word Valid NonNaN. rewrite compute_decode_reference in *.
  rewrite <-Binary.B2SF_B2BSN,compute_encode_reference_bsn.
  rewrite <-(reference_bits_roundtrip _ _ Valid) at 2. f_equal.
  destruct (reference_from_bits Binary32 word);reflexivity || (exfalso;apply NonNaN;reflexivity).
Qed.

(** The serial graph uses subtraction from zero. The measured lowering
    flips the sign bit directly. The exponential agrees in both zero cases. *)
Theorem l49_hardware_exp_negation : forall hw word,
  fp32_hardware_documented hw -> policy_finite word ->
  floating_hardware_compute hw HardwareFP32ExpV1 (policy_subtract 0%Z word)=
  floating_hardware_compute hw HardwareFP32ExpV1 (floating_compute_flip_sign Binary32 word).
Proof.
  intros hw word Documented [Valid Finite].
  set (opposite:=floating_compute_flip_sign Binary32 word).
  assert (Opposite:floating_raw_valid Binary32 opposite).
  { change (0<=word<4294967296)%Z in Valid.
    change (0<=(if word<?2147483648 then word+2147483648 else word-2147483648)<4294967296)%Z.
    destruct (word<?2147483648)%Z eqn:Sign; [apply Z.ltb_lt in Sign|apply Z.ltb_ge in Sign];lia. }
  unfold policy_subtract,policy_binary. rewrite compute_subtract_flip_sign by exact Valid.
  fold opposite. unfold floating_compute_binary.
  rewrite (proj2 (floating_raw_validb_spec _ _) Opposite).
  change (floating_hardware_compute hw HardwareFP32ExpV1
    (floating_compute_encode Binary32 (floating_compute_add Binary32 (floating_compute_mode NearestEven)
       (S754_zero false) (floating_compute_decode Binary32 opposite)))=
    floating_hardware_compute hw HardwareFP32ExpV1 opposite).
  pose proof (floating_compute_decode_flip_sign _ _ Valid) as Decode. fold opposite in Decode.
  rewrite (compute_decode_reference Binary32 word) in Decode.
  destruct (reference_from_bits Binary32 word) as [sign|sign|sign payload proof|sign mantissa exponent proof];
    try discriminate;cbn [B2SF SFopp] in Decode.
  - destruct sign.
    + rewrite Decode. change (floating_hardware_compute hw HardwareFP32ExpV1 0%Z=
        floating_hardware_compute hw HardwareFP32ExpV1 opposite).
      rewrite <-(l49_encode_non_nan_word _ Opposite ltac:(rewrite Decode;discriminate)) at 1.
      rewrite Decode. reflexivity.
    + pose proof (l49_encode_non_nan_word _ Opposite ltac:(rewrite Decode;discriminate)) as Encode.
      rewrite Decode in Encode. change (2147483648%Z=opposite) in Encode.
      rewrite Decode,<-Encode.
      destruct (l49_hardware_exp_zero_signs hw Documented) as [Plus Minus].
      change (floating_hardware_compute hw HardwareFP32ExpV1 0%Z=
        floating_hardware_compute hw HardwareFP32ExpV1 2147483648%Z). now rewrite Plus,Minus.
  - pose proof (l49_encode_non_nan_word _ Opposite ltac:(rewrite Decode;discriminate)) as Encode.
    rewrite Decode in Encode |- *. cbn [floating_compute_add]. now rewrite Encode.
Qed.

Lemma l49_multiply_left_one : forall word,
  policy_finite word ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply policy_one word=Some word.
Proof.
  intros word [Valid Finite].
  set (one:=reference_from_bits Binary32 policy_one).
  set (input:=reference_from_bits Binary32 word).
  set (nan:=fun _ _ : reference_value Binary32=>reference_nan Binary32).
  assert (Exact:fp32_round (reference_real Binary32 one*reference_real Binary32 input)=fp32_word_real word).
  { change (fp32_round (fp32_word_real policy_one*fp32_word_real word)=fp32_word_real word).
    rewrite (proj2 policy_one_finite),Rmult_1_l.
    apply policy_round_format,policy_word_format. }
  assert (Within:Rabs (fp32_word_real word)<bpow radix2 (reference_emax Binary32)).
  { pose proof (fp32_finite_magnitude_bound word Valid Finite) as Headroom.
    eapply Rle_lt_trans;[exact Headroom|].
    change (fp32_max_real<340282366920938463463374607431768211456). unfold fp32_max_real;lra. }
  pose proof (Binary.Bmult_correct _ _ (reference_precision_positive Binary32)
    (reference_precision_bounded Binary32) nan (reference_mode NearestEven) one input) as Correct.
  change (round radix2 _ _ (B2R _ _ one*B2R _ _ input)) with
    (fp32_round (reference_real Binary32 one*reference_real Binary32 input)) in Correct.
  rewrite Exact,Rlt_bool_true in Correct by exact Within.
  destruct Correct as [Value [OutFinite Sign]].
  set (result:=reference_binary Binary32 NearestEven FloatingMultiply one input) in *.
  change (is_finite _ _ input=true) in Finite. rewrite Finite in OutFinite.
  change (is_finite _ _ result=true) in OutFinite.
  assert (Equal:result=input).
  { apply B2R_Bsign_inj; [exact OutFinite|exact Finite|exact Value|].
    assert (NotNaN:is_nan _ _ result=false).
    { destruct result;try reflexivity;discriminate OutFinite. }
    exact (Sign NotNaN). }
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply).
  apply floating_binary_spec. split;[exact (proj1 (proj1 policy_one_finite))|]. split;[exact Valid|].
  change (word=reference_to_bits Binary32 result).
  rewrite Equal. symmetry. now apply reference_bits_roundtrip.
Qed.

(** The native sigmoid publishes the reciprocal directly. In the serial
    graph the profile multiplies that reciprocal by one. For the admitted
    denominator range both paths publish the same word. *)
Theorem l49_hardware_divide_one : forall hw denominator,
  fp32_hardware_documented hw ->
  floating_raw_valid Binary32 denominator ->
  bpow radix2 (-126)<=Rabs (fp32_word_real denominator)<bpow radix2 126 ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 policy_one denominator=
    Some (hardware_rcp hw denominator).
Proof.
  intros hw denominator Documented Valid Range.
  pose proof (hardware_rcp_documented hw Documented _ Valid) as Permitted.
  destruct (hw_reciprocal_residual _ _ Permitted Range) as [[NotNaN NotInf] _].
  pose proof (fp32_rcp_approx_permitted_valid _ _ Permitted) as Word.
  destruct (fp32_hw_finite_value _ Word NotNaN NotInf) as [Finite _].
  unfold floating_hardware_binary_compute,fp32_div_hw_compute.
  rewrite (proj2 (floating_raw_validb_spec _ _) Valid),fp32_hw_register_word by exact Word.
  apply l49_multiply_left_one. now split.
Qed.

Definition l49_div_denominator e := policy_add policy_one e.
Definition l49_sigmoid_own q e :=
  let d := fp32_word_real (l49_div_denominator e) in
  (l47_exp_error (-fp32_word_real q) + fp32_u * Rabs (1 + fp32_word_real e)) / d +
  l47_div_error (1 / d).

Lemma l49_negate_finite :
  forall value, policy_finite value -> Rabs (fp32_word_real value) <= policy_overflow ->
  policy_finite (policy_subtract 0%Z value) /\
  fp32_word_real (policy_subtract 0%Z value) = -fp32_word_real value.
Proof.
  intros value Finite Room.
  destruct policy_zero_finite as [Zero Value].
  destruct (policy_subtract_relative 0%Z value Zero Finite) as [Negated [Rounded _]].
  { rewrite Value, Rminus_0_l, Rabs_Ropp. exact Room. }
  rewrite Value, Rminus_0_l in Rounded.
  split; [exact Negated|]. rewrite Rounded.
  apply policy_round_format, generic_format_opp, policy_word_format.
Qed.

Theorem l49_hardware_sigmoid_local :
  forall hw q e output,
  fp32_hardware_documented hw ->
  policy_finite q ->
  Rabs (fp32_word_real q) <= policy_overflow ->
  floating_hardware_compute hw HardwareFP32ExpV1 (policy_subtract 0%Z q) = Some e ->
  exp (-fp32_word_real q) * (1 + fp32_exp_hw_rho (-fp32_word_real q)) < bpow radix2 128 ->
  Rabs (1 + fp32_word_real e) <= policy_overflow ->
  let d := fp32_word_real (l49_div_denominator e) in
  bpow radix2 (-126) <= d < bpow radix2 126 ->
  Rabs (1/d) < bpow radix2 128*(2097151/2097152) ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 policy_one (l49_div_denominator e) = Some output ->
  policy_finite output /\
  Rabs (fp32_word_real output - policy_sigmoid (fp32_word_real q)) <= l49_sigmoid_own q e.
Proof.
  intros hw q e output Documented Q QR Exp ExpRoom AddRoom d DenRoom DivRoom Divide.
  destruct (l49_negate_finite _ Q QR) as [Neg FiniteValue].
  destruct (l47_exp_accuracy _ _ _ Documented Neg Exp) as [EF EE].
  { now rewrite FiniteValue. }
  rewrite FiniteValue in EE.
  destruct policy_one_finite as [One OneValue].
  destruct (policy_transport_add_word _ policy_one _ _ EF One
    ltac:(rewrite OneValue,Rplus_comm;exact AddRoom) EE) as [DenFinite DenError].
  rewrite OneValue in DenError.
  rewrite (l49_add_commutative e policy_one) in DenFinite, DenError.
  fold (l49_div_denominator e) in DenFinite, DenError. fold d in DenError.
  assert (Positive : 0 < d) by (pose proof (bpow_gt_0 radix2 (-126)); lra).
  destruct (l47_div_accuracy _ _ _ _ Documented One DenFinite Divide) as [OF OE].
  { fold d. now rewrite Rabs_pos_eq by lra. }
  { rewrite OneValue. exact DivRoom. }
  rewrite OneValue in OE. fold d in OE.
  assert (Den : Rabs (d - (1 + exp (-fp32_word_real q))) <=
                l47_exp_error (-fp32_word_real q) + fp32_u * Rabs (1 + fp32_word_real e)).
  { rewrite (Rplus_comm 1 (exp (-fp32_word_real q))), (Rplus_comm 1 (fp32_word_real e)).
    exact DenError. }
  pose proof (exp_pos (-fp32_word_real q)) as EPos.
  pose proof (l47_ratio_transport 1 d 1 (1+exp (-fp32_word_real q)) (fp32_word_real output)
    0 (l47_exp_error (-fp32_word_real q) + fp32_u * Rabs (1 + fp32_word_real e)) (l47_div_error (1/d))
    Positive ltac:(lra) ltac:(rewrite Rabs_R1;lra) ltac:(rewrite Rminus_diag,Rabs_R0;lra) Den OE) as Out.
  split; [exact OF|].
  unfold l49_sigmoid_own, policy_sigmoid.
  fold d. rewrite Rplus_0_l in Out.
  unfold Rdiv in Out.
  rewrite Rmult_1_l in Out. exact Out.
Qed.

Definition l49_softmax_alpha low high gamma floor :=
  Rmax (policy_softmax_high low high gamma floor 64 - 1)
    (1 - policy_softmax_low low high gamma).

(** The division contribution uses the measured divisor and the profile's
    documented rho, preserving the shared reciprocal evaluation order. *)
Theorem l49_hardware_softmax_local :
  forall hw (logits terms : nat -> Z) maximum denominator output low high gamma floor channel,
  fp32_hardware_documented hw ->
  (channel < 64)%nat ->
  policy_row_max 64 logits maximum 64 ->
  policy_finite denominator ->
  0 <= low -> 0 <= high -> 0 <= floor -> 0 <= gamma < 1 -> low + INR 64 * floor < 1 ->
  let ideal := fun j => exp (fp32_word_real (logits j) - fp32_word_real maximum) in
  let actual := fun j => fp32_word_real (terms j) in
  (forall j, (j < 64)%nat -> policy_finite (terms j) /\
   0 <= actual j /\ (1-low)*ideal j-floor <= actual j <= (1+high)*ideal j) ->
  Rabs (fp32_word_real denominator - policy_sum 64 actual) <= gamma * policy_sum 64 actual ->
  let d := fp32_word_real denominator in
  let r := actual channel / d in
  bpow radix2 (-126) <= Rabs d < bpow radix2 126 ->
  Rabs r < bpow radix2 128*(2097151/2097152) ->
  floating_hardware_binary_compute hw HardwareFP32DivV1 (terms channel) denominator = Some output ->
  policy_finite output /\
  Rabs (fp32_word_real output - policy_softmax 64 (policy_row_values logits) channel) <=
    l49_softmax_alpha low high gamma floor * policy_softmax 64 (policy_row_values logits) channel +
    floor + l47_div_error r.
Proof.
  intros hw logits terms maximum denominator output low high gamma floor channel
    Documented C Row DF Low High Floor Gamma Positive ideal actual Terms Sum d r DRoom RRoom Div.
  destruct (policy_row_facts 64 logits maximum 64 Row ltac:(rewrite fp32_u_value;lra))
    as [_ [Ideal [Pos _]]].
  assert (A : 1 <= policy_sum 64 ideal) by (apply Ideal).
  assert (T : forall j, (j<64)%nat -> 0 <= actual j /\
                    (1-low)*ideal j-floor <= actual j <= (1+high)*ideal j)
    by (intros;apply (Terms j H)).
  destruct (policy_softmax_terms 64 ideal actual d low high gamma floor channel
    C Low High Floor Gamma Positive Pos A T Sum) as [DPos [Upper Lower]].
  destruct (l47_div_accuracy _ _ _ _ Documented (proj1 (Terms channel C)) DF Div DRoom RRoom) as [OF Error].
  set (p := ideal channel / policy_sum 64 ideal) in *.
  assert (P : 0 <= p).
  { unfold p, Rdiv. apply Rmult_le_pos; [left; apply Pos; exact C|left; apply Rinv_0_lt_compat; lra]. }
  assert (Physical : p = policy_softmax 64 (policy_row_values logits) channel).
  { change (policy_softmax 64 (fun j => policy_row_values logits j - fp32_word_real maximum) channel =
            policy_softmax 64 (policy_row_values logits) channel).
    apply policy_softmax_shift. }
  set (alpha := l49_softmax_alpha low high gamma floor).
  assert (AlphaUp : policy_softmax_high low high gamma floor 64 - 1 <= alpha)
    by (unfold alpha,l49_softmax_alpha;apply Rmax_l).
  assert (AlphaDown : 1-policy_softmax_low low high gamma <= alpha)
    by (unfold alpha,l49_softmax_alpha;apply Rmax_r).
  assert (Arithmetic : Rabs (r-p) <= alpha*p + floor).
  { unfold r. apply Rabs_le. split; nra. }
  split; [exact OF|].
  rewrite <- Physical.
  pose proof (Rabs_triang (fp32_word_real output-r) (r-p)) as Triangle.
  replace (fp32_word_real output-r+(r-p)) with (fp32_word_real output-p) in Triangle by ring.
  change (Rabs (fp32_word_real output - r) <= l47_div_error r) in Error. lra.
Qed.

Theorem l49_sigmoid_transports_softmax :
  forall logits reference channel computed output own error delta,
  (channel < 64)%nat -> 0 <= delta ->
  (forall j, (j<64)%nat -> Rabs (logits j - reference j) <= delta) ->
  Rabs (computed - policy_softmax 64 logits channel) <= error ->
  Rabs (output - policy_sigmoid computed) <= own ->
  Rabs (output - policy_sigmoid (policy_softmax 64 reference channel)) <=
    own + (error + (exp (2*delta) - 1)*policy_softmax 64 logits channel)/4.
Proof.
  intros logits reference channel computed output own error delta C Delta Each Normalized Sigmoid.
  pose proof (policy_softmax_relative_perturbation 64 logits reference delta channel
    ltac:(lia) C Delta Each) as Norm.
  set (p := policy_softmax 64 logits channel) in *.
  set (q := policy_softmax 64 reference channel) in *.
  pose proof (Rabs_triang (computed-p) (p-q)) as Triangle.
  replace (computed-p+(p-q)) with (computed-q) in Triangle by ring.
  pose proof (policy_sigmoid_lipschitz computed q) as Lipschitz.
  pose proof (Rabs_triang (output-policy_sigmoid computed) (policy_sigmoid computed-policy_sigmoid q)) as Tail.
  replace (output-policy_sigmoid computed+
    (policy_sigmoid computed-policy_sigmoid q)) with (output-policy_sigmoid q) in Tail by ring.
  lra.
Qed.

Definition l49_exp_floor := bpow radix2 (-125).
Definition l49_exp_low rho radius := 1-(1-rho)*exp (-(fp32_u*radius)).
Definition l49_exp_high rho radius :=
  (1+rho)*exp (fp32_u*radius) + l49_exp_floor / exp (-radius) - 1.

Theorem l49_shifted_hardware_term :
  forall hw x maximum term radius rho,
  fp32_hardware_documented hw ->
  policy_finite x -> policy_finite maximum ->
  0 <= fp32_word_real maximum - fp32_word_real x <= radius ->
  radius <= policy_overflow ->
  0 <= rho < 1 ->
  let shifted := policy_subtract x maximum in
  let v := fp32_word_real shifted in
  let real_shift := fp32_word_real x - fp32_word_real maximum in
  fp32_exp_hw_rho v <= rho ->
  exp v * (1 + fp32_exp_hw_rho v) < bpow radix2 128 ->
  l49_exp_floor <= (1-rho)*exp (-radius-fp32_u*radius) ->
  floating_hardware_compute hw HardwareFP32ExpV1 shifted = Some term ->
  policy_finite term /\ 0 <= fp32_word_real term /\
  (1-l49_exp_low rho radius)*exp real_shift-l49_exp_floor <= fp32_word_real term <=
  (1+l49_exp_high rho radius)*exp real_shift.
Proof.
  intros hw x maximum term radius rho Doc X M Spread Room Rho shifted v real_shift
    TermRho ExRoom Positive Compute.
  destruct (policy_subtract_relative x maximum X M) as [Finite [_ ShiftError]].
  { fold real_shift. rewrite Rabs_left1 by (unfold real_shift;lra). unfold real_shift. lra. }
  destruct (l47_exp_accuracy _ _ _ Doc Finite Compute ExRoom) as [TF Error].
  fold shifted v real_shift in ShiftError, Error.
  pose proof (proj1 policy_constants_positive) as U.
  assert (ShiftBound : Rabs (v-real_shift) <= fp32_u * radius).
  { eapply Rle_trans; [exact ShiftError|].
    rewrite Rabs_left1 by (unfold real_shift;lra).
    apply Rmult_le_compat_l; [lra|unfold real_shift;lra]. }
  apply policy_abs_bounds in ShiftBound.
  pose proof (exp_pos v) as ExpV.
  pose proof (exp_pos real_shift) as IdealPositive.
  assert (ErrorBound : Rabs (fp32_word_real term - exp v) <= rho * exp v + l49_exp_floor).
  { unfold l47_exp_error in Error. unfold l49_exp_floor.
    eapply Rle_trans; [exact Error|].
    apply Rplus_le_compat_r, Rmult_le_compat_r; lra. }
  apply policy_abs_bounds in ErrorBound.
  assert (Lower : exp (real_shift-fp32_u*radius) <= exp v)
    by (apply policy_exp_monotone;lra).
  assert (Upper : exp v <= exp (real_shift+fp32_u*radius))
    by (apply policy_exp_monotone;lra).
  assert (Bottom : exp (-radius-fp32_u*radius) <= exp (real_shift-fp32_u*radius))
    by (apply policy_exp_monotone;unfold real_shift;lra).
  assert (Floor : l49_exp_floor <= (l49_exp_floor / exp (-radius))*exp real_shift).
  { pose proof (exp_pos (-radius)) as Pos.
    assert (0 <= l49_exp_floor / exp (-radius)).
    { unfold Rdiv. apply Rmult_le_pos; [left; apply bpow_gt_0|left; apply Rinv_0_lt_compat; lra]. }
    replace l49_exp_floor with ((l49_exp_floor / exp (-radius))*exp (-radius)) at 1 by (field;lra).
    apply Rmult_le_compat_l; [assumption|apply policy_exp_monotone;unfold real_shift;lra]. }
  assert (Nonnegative : 0 <= fp32_word_real term).
  { assert (l49_exp_floor <= (1-rho)*exp v).
    { eapply Rle_trans; [exact Positive|apply Rmult_le_compat_l;lra]. }
    lra. }
  split; [exact TF|]. split; [exact Nonnegative|].
  unfold l49_exp_low, l49_exp_high.
  rewrite Rminus_def, exp_plus in Lower. rewrite exp_plus in Upper.
  split; nra.
Qed.
