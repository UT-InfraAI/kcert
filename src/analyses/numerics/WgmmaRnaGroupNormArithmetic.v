(** The arithmetic trace of the width-128 register epilogue. Its inputs are
    the published FP32 accumulator words and the four original channel
    views. Division and reciprocal square roots take their device results
    as explicit arguments to the refinement. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation ZArith.ZArith Reals.Reals Lia Lra.
From Kcert.Spec.ir Require Import FloatingHardware FloatingBits.
From Kcert.Spec.numerics Require Import FloatingApproxRounding FloatingExpInput HopperGroupNormArithmetic
  PolicyOperations PolicyChains.
From Kcert.Spec.profiles.h100_v0 Require Import Division Rsqrt.
From Kcert.Analyses.wgmma Require Import WgmmaRnaGroupNorm.
Import ListNotations.

Record wgrn_scalar_operations := {
  wgrn_ex2 : Z->Z;
  wgrn_div : Z->Z->Z;
  wgrn_rsqrt : Z->Z
}.

Definition wgrn_linear c bias := policy_add c bias.
Definition wgrn_minus_log2_e := 0xbfb8aa3b%Z.
Definition wgrn_exp_input linear := policy_multiply linear wgrn_minus_log2_e.
Definition wgrn_denominator ops linear := policy_add (wgrn_ex2 ops (wgrn_exp_input linear)) policy_one.
Definition wgrn_prefix ops c bias extra :=
  let linear:=wgrn_linear c bias in
  policy_add (wgrn_div ops linear (wgrn_denominator ops linear)) extra.

Definition wgrn_group_index (lane pair word:nat) := wgrn_local_column lane pair word.
Definition wgrn_lane_pairs (pair:nat->Z) :=
  fold_left policy_add (map pair (seq 0 8)) 0%Z.
Definition wgrn_butterfly_sum (v:nat->Z) lane :=
  let pair l:=policy_add (v l) (v (Nat.lxor l 1)) in
  policy_add (pair lane) (pair (Nat.lxor lane 2)).

Definition wgrn_center_scale := 0x3c800000%Z. (* 0x3c800000 = 1/64 *)
Definition wgrn_epsilon := 0x3727c5ac%Z. (* 0x3727c5ac = RN(1e-5) *)
Definition wgrn_mean (v:nat->Z) (lane:nat) :=
  let lane_sum l:=wgrn_lane_pairs (fun pair=>
    policy_add (v (wgrn_group_index l pair 0)) (v (wgrn_group_index l pair 1))) in
  policy_multiply (wgrn_butterfly_sum lane_sum lane) wgrn_center_scale.
Definition wgrn_centered (v:nat->Z) lane column := policy_subtract (v column) (wgrn_mean v lane).
Definition wgrn_variance_plus_epsilon (v:nat->Z) lane :=
  let lane_squares l:=wgrn_lane_pairs (fun pair=>
    let x:=wgrn_centered v l (wgrn_group_index l pair 0) in
    let y:=wgrn_centered v l (wgrn_group_index l pair 1) in
    policy_fma y y (policy_multiply x x)) in
  policy_fma (wgrn_butterfly_sum lane_squares lane) wgrn_center_scale wgrn_epsilon.
Definition wgrn_group_output ops (v:nat->Z) lane column gamma beta :=
  let shifted:=wgrn_variance_plus_epsilon v lane in
  let normalized:=policy_multiply (wgrn_centered v lane column) (wgrn_rsqrt ops shifted) in
  policy_fma normalized gamma beta.

Lemma wgrn_butterfly_members : forall lane, (lane<4)%nat ->
  Permutation.Permutation [lane;Nat.lxor lane 1;Nat.lxor lane 2;Nat.lxor (Nat.lxor lane 2) 1] [0;1;2;3].
Proof.
  intros [|[|[|[|lane]]]] L;try lia;cbn.
  - reflexivity.
  - apply Permutation.perm_trans with [0;1;3;2];[apply Permutation.perm_swap|].
    do 2 apply Permutation.perm_skip;apply Permutation.perm_swap.
  - exact (Permutation.Permutation_app_comm [2;3] [0;1]).
  - apply Permutation.perm_trans with [2;3;0;1].
    + apply Permutation.perm_trans with [2;3;1;0];[apply Permutation.perm_swap|].
      do 2 apply Permutation.perm_skip;apply Permutation.perm_swap.
    + exact (Permutation.Permutation_app_comm [2;3] [0;1]).
Qed.

Theorem wgrn_prefix_division_bound : forall ops c bias,
  h100_div_fp32_swish_conformance (fun a b y=>wgrn_div ops a b=y) ->
  h100_div_fp32_numerator (wgrn_linear c bias) ->
  h100_div_fp32_denominator (wgrn_denominator ops (wgrn_linear c bias)) ->
  exists r,h100_div_fp32_rounded (wgrn_linear c bias) (wgrn_denominator ops (wgrn_linear c bias))=Some r /\
    policy_finite (wgrn_div ops (wgrn_linear c bias) (wgrn_denominator ops (wgrn_linear c bias))) /\
    policy_finite r /\
    (Rabs (fp32_word_real (wgrn_div ops (wgrn_linear c bias) (wgrn_denominator ops (wgrn_linear c bias)))-
      fp32_word_real r)<=hopper_div_step_bound
      (wgrn_div ops (wgrn_linear c bias) (wgrn_denominator ops (wgrn_linear c bias))) r)%R.
Proof.
  intros ops c bias Native Num Den.
  apply hopper_div_device_error with (native:=fun a b y=>wgrn_div ops a b=y);auto.
Qed.

Theorem wgrn_variance_inverse_bound : forall ops v lane,
  h100_rsqrt_fp32_positive_normal_conformance (fun x y=>wgrn_rsqrt ops x=y) ->
  h100_rsqrt_fp32_normal (wgrn_variance_plus_epsilon v lane) ->
  let shifted:=fp32_word_real (wgrn_variance_plus_epsilon v lane) in
  let inverse:=fp32_word_real (wgrn_rsqrt ops (wgrn_variance_plus_epsilon v lane)) in
  (0<shifted /\ 0<inverse /\ Rabs (inverse*sqrt shifted-1)<=hopper_rsqrt_error)%R.
Proof.
  intros ops v lane Native Range shifted inverse.
  apply hopper_rsqrt_device_error with (native:=fun x y=>wgrn_rsqrt ops x=y);auto.
Qed.

Local Open Scope R_scope.

Lemma wgrn_rsqrt_product_error : forall value inverse shifted error,
  0<shifted -> Rabs (inverse*sqrt shifted-1)<=error ->
  Rabs (value*inverse-value/sqrt shifted)<=Rabs (value/sqrt shifted)*error.
Proof.
  intros value inverse shifted error Positive Relative.
  assert (Root:0<sqrt shifted) by (apply sqrt_lt_R0;exact Positive).
  replace (value*inverse-value/sqrt shifted) with ((value/sqrt shifted)*(inverse*sqrt shifted-1)) by (field;lra).
  rewrite Rabs_mult;apply Rmult_le_compat_l;[apply Rabs_pos|exact Relative].
Qed.

Lemma wgrn_sqrt_distance : forall first second,
  0<first -> 0<second ->
  Rabs (sqrt first - sqrt second)=Rabs (first-second)/(sqrt first+sqrt second).
Proof.
  intros first second F S.
  pose proof (sqrt_lt_R0 _ F) as RF;pose proof (sqrt_lt_R0 _ S) as RS.
  assert (Same:(sqrt first-sqrt second)*(sqrt first+sqrt second)=first-second).
  { replace ((sqrt first-sqrt second)*(sqrt first+sqrt second)) with
      (sqrt first*sqrt first-sqrt second*sqrt second) by ring.
    rewrite !sqrt_sqrt by lra;reflexivity. }
  rewrite <-Same,Rabs_mult,(Rabs_pos_eq (sqrt first+sqrt second) ltac:(lra));field;lra.
Qed.

Definition wgrn_affine_local_budget center inverse gain offset :=
  let product:=policy_multiply center inverse in
  Rabs (fp32_word_real gain)*(fp32_u*Rabs (fp32_word_real center*fp32_word_real inverse)+policy_tiny)+
  (fp32_u*Rabs (fp32_word_real product*fp32_word_real gain+fp32_word_real offset)+policy_tiny).

Theorem wgrn_affine_with_normalizer_budget : forall center inverse gain offset ideal error,
  policy_finite center -> policy_finite inverse -> policy_finite gain -> policy_finite offset ->
  Rabs (fp32_word_real center*fp32_word_real inverse)<=policy_overflow ->
  let product:=policy_multiply center inverse in
  Rabs (fp32_word_real product*fp32_word_real gain+fp32_word_real offset)<=policy_overflow ->
  Rabs (fp32_word_real center*fp32_word_real inverse-ideal)<=error ->
  policy_finite (policy_fma product gain offset) /\
  Rabs (fp32_word_real (policy_fma product gain offset)-(ideal*fp32_word_real gain+fp32_word_real offset))<=
    wgrn_affine_local_budget center inverse gain offset+Rabs (fp32_word_real gain)*error.
Proof.
  intros center inverse gain offset ideal error C I G O Mul product Aff Norm.
  destruct (policy_multiply_error _ _ C I Mul) as [Finite [_ RoundProduct]].
  destruct (policy_fma_error product gain offset Finite G O Aff) as [Published [_ RoundAffine]].
  split;[exact Published|].
  set (c:=fp32_word_real center) in *;set (i:=fp32_word_real inverse) in *.
  set (p:=fp32_word_real product) in *;set (g:=fp32_word_real gain) in *;set (o:=fp32_word_real offset) in *.
  set (z:=fp32_word_real (policy_fma product gain offset)) in *.
  fold product p in RoundProduct.
  assert (E:Rabs (p-ideal)<=fp32_u*Rabs (c*i)+policy_tiny+error).
  { replace (p-ideal) with ((p-c*i)+(c*i-ideal)) by ring.
    pose proof (Rabs_triang (p-c*i) (c*i-ideal));lra. }
  replace (z-(ideal*g+o)) with ((z-(p*g+o))+((p-ideal)*g)) by ring.
  pose proof (Rabs_triang (z-(p*g+o)) ((p-ideal)*g)) as Sum.
  rewrite Rabs_mult in Sum.
  pose proof (Rmult_le_compat_r (Rabs g) _ _ (Rabs_pos g) E).
  unfold wgrn_affine_local_budget;fold product p c i g o;nra.
Qed.

From Kcert.Spec.numerics Require Import PolicyActivations.

Lemma wgrn_stable_swish_reference : forall linear,
  linear*((if Rlt_dec linear 0 then exp linear else 1) /
    (1+exp (if Rlt_dec linear 0 then linear else -linear)))=linear*policy_sigmoid linear.
Proof.
  intros linear;unfold policy_sigmoid;destruct (Rlt_dec linear 0).
  - rewrite exp_Ropp;pose proof (exp_pos linear);field;lra.
  - unfold Rdiv;rewrite Rmult_1_l;reflexivity.
Qed.

Lemma wgrn_division_denominator_error : forall numerator actual exact quotient error_den error_div,
  0<actual -> 0<exact -> Rabs (actual-exact)<=error_den ->
  Rabs (quotient-numerator/actual)<=error_div ->
  Rabs (quotient-numerator/exact)<=error_div+Rabs numerator*error_den/(actual*exact).
Proof.
  intros numerator actual exact quotient error_den error_div A E Den Div.
  replace (quotient-numerator/exact) with
    ((quotient-numerator/actual) + numerator*(exact-actual)/(actual*exact)) by (field;lra).
  eapply Rle_trans;[apply Rabs_triang|].
  assert (AE:0<actual*exact) by (apply Rmult_lt_0_compat;lra).
  assert (R: Rabs (numerator*(exact-actual)/(actual*exact))<=Rabs numerator*error_den/(actual*exact)).
  { unfold Rdiv;rewrite !Rabs_mult,(Rabs_pos_eq (/(actual*exact))) by (left;apply Rinv_0_lt_compat;exact AE).
    replace (exact-actual) with (-(actual-exact)) by ring;rewrite Rabs_Ropp.
    apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;exact AE|].
    apply Rmult_le_compat_l;[apply Rabs_pos|exact Den]. }
  lra.
Qed.

Theorem wgrn_swish_prefix_error : forall c bias extra exponential quotient ideal error_linear error_exp error_div,
  policy_finite c -> policy_finite bias -> policy_finite extra -> policy_finite exponential -> policy_finite quotient ->
  let linear:=wgrn_linear c bias in
  let denominator:=policy_add exponential policy_one in
  Rabs (fp32_word_real linear-ideal)<=error_linear ->
  Rabs (fp32_word_real exponential-exp(-fp32_word_real linear))<=error_exp ->
  Rabs (fp32_word_real exponential+1)<=policy_overflow ->
  0<fp32_word_real denominator ->
  Rabs (fp32_word_real quotient-fp32_word_real linear/fp32_word_real denominator)<=error_div ->
  Rabs (fp32_word_real quotient+fp32_word_real extra)<=policy_overflow ->
  policy_finite (policy_add quotient extra) /\
  Rabs (fp32_word_real (policy_add quotient extra)-(ideal*policy_sigmoid ideal+fp32_word_real extra))<=
    fp32_u*Rabs (fp32_word_real quotient+fp32_word_real extra)+error_div+
    Rabs (fp32_word_real linear)*(fp32_u*Rabs (fp32_word_real exponential+1)+error_exp)/
      (fp32_word_real denominator*(1+exp(-fp32_word_real linear)))+
    (1+Rabs ideal/4)*error_linear.
Proof.
  intros c bias extra exponential quotient ideal error_linear error_exp error_div _ _ Extra Exp Q linear denominator
    X ErrExp RoomDen PosDen Div RoomOut.
  destruct policy_one_finite as [One OneValue].
  destruct (policy_add_relative exponential policy_one Exp One ltac:(rewrite OneValue;exact RoomDen)) as [_ [_ DenRound]].
  rewrite OneValue in DenRound;fold denominator in DenRound.
  destruct (policy_add_relative quotient extra Q Extra RoomOut) as [Out [_ AddRound]].
  split;[exact Out|].
  set (x:=fp32_word_real linear) in *;set (e:=fp32_word_real exponential) in *.
  set (d:=fp32_word_real denominator) in *;set (q:=fp32_word_real quotient) in *.
  set (u:=fp32_word_real extra) in *;set (z:=fp32_word_real (policy_add quotient extra)) in *.
  assert (ExactPositive:0<1+exp(-x)) by (pose proof (exp_pos (-x));lra).
  assert (DenError:Rabs (d-(1+exp(-x)))<=fp32_u*Rabs (e+1)+error_exp).
  { replace (d-(1+exp(-x))) with ((d-(e+1))+(e-exp(-x))) by ring.
    pose proof (Rabs_triang (d-(e+1)) (e-exp(-x)));lra. }
  pose proof (wgrn_division_denominator_error x d (1+exp(-x)) q _ _ PosDen ExactPositive DenError Div) as D.
  replace (x/(1+exp(-x))) with (x*policy_sigmoid x) in D by reflexivity.
  assert (Sigmoid : 0<policy_sigmoid x<=1).
  { unfold policy_sigmoid;split;[apply Rinv_0_lt_compat;exact ExactPositive|].
    apply (Rmult_le_reg_r (1+exp(-x)));[exact ExactPositive|].
    rewrite Rinv_l,Rmult_1_l by lra;pose proof (exp_pos (-x));lra. }
  assert (Carry:Rabs (x*policy_sigmoid x-ideal*policy_sigmoid ideal)<=(1+Rabs ideal/4)*error_linear).
  { replace (x*policy_sigmoid x-ideal*policy_sigmoid ideal) with
      ((x-ideal)*policy_sigmoid x+ideal*(policy_sigmoid x-policy_sigmoid ideal)) by ring.
    pose proof (policy_sigmoid_lipschitz x ideal) as S.
    eapply Rle_trans;[apply Rabs_triang|].
    rewrite !Rabs_mult,(Rabs_pos_eq (policy_sigmoid x)) by lra.
    assert (A:Rabs (x-ideal)*policy_sigmoid x<=error_linear).
    { eapply Rle_trans;[apply (Rmult_le_compat_l (Rabs (x-ideal)) _ 1);[apply Rabs_pos|lra]|rewrite Rmult_1_r;exact X]. }
    assert (B:Rabs ideal*Rabs (policy_sigmoid x-policy_sigmoid ideal)<=Rabs ideal*((1/4)*error_linear)).
    { apply Rmult_le_compat_l;[apply Rabs_pos|]. eapply Rle_trans;[exact S|apply Rmult_le_compat_l;lra]. }
    replace ((1+Rabs ideal/4)*error_linear) with (error_linear+Rabs ideal*((1/4)*error_linear)) by (unfold Rdiv;ring).
    lra. }
  replace (z-(ideal*policy_sigmoid ideal+u)) with
    ((z-(q+u)) + ((q-x*policy_sigmoid x)+(x*policy_sigmoid x-ideal*policy_sigmoid ideal))) by ring.
  pose proof (Rabs_triang (q-x*policy_sigmoid x) (x*policy_sigmoid x-ideal*policy_sigmoid ideal)).
  pose proof (Rabs_triang (z-(q+u)) ((q-x*policy_sigmoid x)+(x*policy_sigmoid x-ideal*policy_sigmoid ideal))).
  lra.
Qed.

Definition wgrn_normalizer_budget center ideal variance exact_variance center_error variance_error :=
  Rabs (center/sqrt variance)*hopper_rsqrt_error+center_error/sqrt variance+
  Rabs ideal*variance_error/(sqrt variance*sqrt exact_variance*(sqrt variance+sqrt exact_variance)).

Lemma wgrn_normalizer_error : forall center inverse ideal variance exact_variance center_error variance_error,
  0<variance -> 0<exact_variance ->
  Rabs (inverse*sqrt variance-1)<=hopper_rsqrt_error ->
  Rabs (center-ideal)<=center_error -> Rabs (variance-exact_variance)<=variance_error ->
  Rabs (center*inverse-ideal/sqrt exact_variance)<=
    wgrn_normalizer_budget center ideal variance exact_variance center_error variance_error.
Proof.
  intros c r i v w Ec Ev V W Rel Center Variance.
  pose proof (sqrt_lt_R0 _ V) as SV;pose proof (sqrt_lt_R0 _ W) as SW.
  pose proof (wgrn_rsqrt_product_error c r v _ V Rel) as E1.
  assert (E2:Rabs (c/sqrt v-i/sqrt v)<=Ec/sqrt v).
  { replace (c/sqrt v-i/sqrt v) with ((c-i)/sqrt v) by (unfold Rdiv;ring).
    unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/sqrt v)) by (left;apply Rinv_0_lt_compat;exact SV).
    apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;exact SV|exact Center]. }
  assert (E3:Rabs (i/sqrt v-i/sqrt w)<=Rabs i*Ev/(sqrt v*sqrt w*(sqrt v+sqrt w))).
  { assert (Den:0<sqrt v*sqrt w) by (apply Rmult_lt_0_compat;assumption).
    assert (Both:0<sqrt v+sqrt w) by lra.
    replace (i/sqrt v-i/sqrt w) with (i*((sqrt w-sqrt v)/(sqrt v*sqrt w))) by (field;lra).
    unfold Rdiv at 1;rewrite !Rabs_mult,(Rabs_pos_eq (/(sqrt v*sqrt w))) by
      (left;apply Rinv_0_lt_compat;exact Den).
    rewrite (wgrn_sqrt_distance w v W V).
    replace (w-v) with (-(v-w)) by ring;rewrite Rabs_Ropp.
    replace (Rabs i*Ev/(sqrt v*sqrt w*(sqrt v+sqrt w))) with
      (Rabs i*(Ev/(sqrt w+sqrt v)* /(sqrt v*sqrt w))) by
        (field;repeat split;try lra;apply Rmult_integral_contrapositive;split;lra).
    apply Rmult_le_compat_l;[apply Rabs_pos|].
    apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;exact Den|].
    apply Rmult_le_compat_r;[left;apply Rinv_0_lt_compat;lra|exact Variance]. }
  replace (c*r-i/sqrt w) with ((c*r-c/sqrt v)+((c/sqrt v-i/sqrt v)+(i/sqrt v-i/sqrt w))) by ring.
  pose proof (Rabs_triang (c/sqrt v-i/sqrt v) (i/sqrt v-i/sqrt w)).
  pose proof (Rabs_triang (c*r-c/sqrt v) ((c/sqrt v-i/sqrt v)+(i/sqrt v-i/sqrt w))).
  unfold wgrn_normalizer_budget;lra.
Qed.

From Kcert.Spec.numerics Require Import FloatingHardwareWords PolicyNormalization.

Theorem wgrn_group_output_error : forall ops words ideal lane column gamma beta center_error variance_error,
  let center:=wgrn_centered words lane column in
  let variance:=wgrn_variance_plus_epsilon words lane in
  let inverse:=wgrn_rsqrt ops variance in
  let centered_ideal:=ideal column-policy_mean 64 ideal in
  let variance_ideal:=policy_variance 64 ideal+fp32_word_real wgrn_epsilon in
  h100_rsqrt_fp32_positive_normal_conformance (fun x y=>wgrn_rsqrt ops x=y) ->
  h100_rsqrt_fp32_normal variance ->
  policy_finite center -> policy_finite gamma -> policy_finite beta ->
  0<variance_ideal ->
  Rabs (fp32_word_real center-centered_ideal)<=center_error ->
  Rabs (fp32_word_real variance-variance_ideal)<=variance_error ->
  Rabs (fp32_word_real center*fp32_word_real inverse)<=policy_overflow ->
  Rabs (fp32_word_real (policy_multiply center inverse)*fp32_word_real gamma+fp32_word_real beta)<=policy_overflow ->
  policy_finite (wgrn_group_output ops words lane column gamma beta) /\
  Rabs (fp32_word_real (wgrn_group_output ops words lane column gamma beta) -
    (centered_ideal/sqrt variance_ideal*fp32_word_real gamma+fp32_word_real beta)) <=
  wgrn_affine_local_budget center inverse gamma beta +
  Rabs (fp32_word_real gamma)*wgrn_normalizer_budget (fp32_word_real center) centered_ideal
    (fp32_word_real variance) variance_ideal center_error variance_error.
Proof.
  intros ops words ideal lane column gamma beta Ec Ev center variance inverse ci vi Native Range
    FiniteCenter FiniteGain FiniteOffset VI Center Variance Mul Aff.
  pose proof (Native variance inverse Range eq_refl) as Permitted.
  destruct (hopper_rsqrt_permitted_error _ _ Permitted) as [PV [_ Rel]].
  destruct (hopper_positive_normal_fields _ (proj1 (proj2 Permitted))) as [IV [IC _]].
  assert (FiniteInverse:policy_finite inverse).
  { split;[exact IV|].
    exact (proj1 (fp32_hw_finite_value inverse IV ltac:(rewrite IC;discriminate) ltac:(rewrite IC;discriminate))). }
  apply (wgrn_affine_with_normalizer_budget center inverse gamma beta (ci/sqrt vi)
    (wgrn_normalizer_budget (fp32_word_real center) ci (fp32_word_real variance) vi Ec Ev));
    try assumption.
  apply wgrn_normalizer_error;assumption.
Qed.

(** The same four lane trees serve the sum and centered-square stages.
    The local error at every internal node is the bound for one FP32 add.
    Leaves can carry their own errors, including a rounded pair or an FMA. *)
Inductive wgrn_reduction :=
| WgrnZero
| WgrnPair (lane pair:nat)
| WgrnJoin (left right:wgrn_reduction).

Fixpoint wgrn_reduction_word (value:nat->nat->Z) tree :=
  match tree with WgrnZero=>0%Z | WgrnPair lane position=>value lane position
  | WgrnJoin a b=>policy_add (wgrn_reduction_word value a) (wgrn_reduction_word value b)
  end.
Fixpoint wgrn_reduction_real (value:nat->nat->R) tree : R :=
  match tree with WgrnZero=>0 | WgrnPair lane position=>value lane position
  | WgrnJoin a b=>wgrn_reduction_real value a+wgrn_reduction_real value b
  end.
Fixpoint wgrn_reduction_room (value:nat->nat->Z) tree : Prop :=
  match tree with WgrnZero=>True | WgrnPair lane position=>policy_finite (value lane position)
  | WgrnJoin a b=>wgrn_reduction_room value a /\ wgrn_reduction_room value b /\
    Rabs (fp32_word_real (wgrn_reduction_word value a)+fp32_word_real (wgrn_reduction_word value b))<=policy_overflow
  end.
Fixpoint wgrn_reduction_budget (value:nat->nat->Z) (local_error:nat->nat->R) tree : R :=
  match tree with WgrnZero=>0 | WgrnPair lane position=>local_error lane position
  | WgrnJoin a b=>wgrn_reduction_budget value local_error a+wgrn_reduction_budget value local_error b+
    fp32_u * Rabs (fp32_word_real (wgrn_reduction_word value a)+fp32_word_real (wgrn_reduction_word value b))
  end.

Lemma wgrn_reduction_error : forall value ideal local_error tree,
  wgrn_reduction_room value tree ->
  (forall lane pair,Rabs (fp32_word_real (value lane pair)-ideal lane pair)<=local_error lane pair) ->
  policy_finite (wgrn_reduction_word value tree) /\
  Rabs (fp32_word_real (wgrn_reduction_word value tree)-wgrn_reduction_real ideal tree)<=
    wgrn_reduction_budget value local_error tree.
Proof.
  intros value ideal local_error tree;induction tree as [|lane pair|left IHl right IHr];intros Room Leaves;
    cbn [wgrn_reduction_room wgrn_reduction_word wgrn_reduction_real wgrn_reduction_budget] in Room |- *.
  - destruct policy_zero_finite as [Finite Zero];split;[exact Finite|rewrite Zero,Rminus_diag,Rabs_R0;lra].
  - split;[exact Room|apply Leaves].
  - destruct Room as [L [R Headroom]].
    destruct (IHl L Leaves) as [FL El];destruct (IHr R Leaves) as [FR Er].
    destruct (policy_add_relative _ _ FL FR Headroom) as [Finite [_ Round]].
    split;[exact Finite|].
    set (a:=fp32_word_real (wgrn_reduction_word value left)) in *.
    set (b:=fp32_word_real (wgrn_reduction_word value right)) in *.
    set (c:=fp32_word_real (policy_add (wgrn_reduction_word value left) (wgrn_reduction_word value right))) in *.
    set (u:=wgrn_reduction_real ideal left) in *;set (v:=wgrn_reduction_real ideal right) in *.
    replace (c-(u+v)) with ((c-(a+b))+((a-u)+(b-v))) by ring.
    pose proof (Rabs_triang (c-(a+b)) ((a-u)+(b-v))).
    pose proof (Rabs_triang (a-u) (b-v));lra.
Qed.

Fixpoint wgrn_lane_tree lane pairs :=
  match pairs with O=>WgrnZero | S p=>WgrnJoin (wgrn_lane_tree lane p) (WgrnPair lane p) end.
Definition wgrn_quad_tree lane :=
  let two l:=WgrnJoin (wgrn_lane_tree l 8) (wgrn_lane_tree (Nat.lxor l 1) 8) in
  WgrnJoin (two lane) (two (Nat.lxor lane 2)).

Lemma wgrn_lane_tree_word : forall value lane count,
  wgrn_reduction_word value (wgrn_lane_tree lane count)=
    fold_left policy_add (map (value lane) (seq 0 count)) 0%Z.
Proof.
  intros value lane count;induction count as [|count IH];[reflexivity|].
  rewrite seq_S,map_app,fold_left_app;cbn [wgrn_lane_tree wgrn_reduction_word map fold_left].
  now rewrite IH,Nat.add_0_l.
Qed.

Lemma wgrn_quad_tree_word : forall value lane,
  wgrn_reduction_word value (wgrn_quad_tree lane)=
  wgrn_butterfly_sum (fun l=>wgrn_lane_pairs (value l)) lane.
Proof.
  intros;unfold wgrn_quad_tree,wgrn_butterfly_sum,wgrn_lane_pairs;
    cbn [wgrn_reduction_word];
    repeat rewrite wgrn_lane_tree_word;reflexivity.
Qed.

From Kcert.Spec.numerics Require Import PolicySums PolicyMoments.

Lemma wgrn_lane_tree_real : forall ideal lane count,
  wgrn_reduction_real ideal (wgrn_lane_tree lane count)=policy_sum count (ideal lane).
Proof. intros ideal lane count;induction count;cbn;[reflexivity|now rewrite IHcount]. Qed.

Lemma wgrn_quad_tree_real : forall ideal lane,
  (lane<4)%nat ->
  wgrn_reduction_real ideal (wgrn_quad_tree lane)=policy_sum 4 (fun l=>policy_sum 8 (ideal l)).
Proof.
  intros ideal lane L.
  set (f:=fun l=>policy_sum 8 (ideal l)).
  assert (SumPermutation: forall xs ys,
    Permutation xs ys -> fold_right (fun l v=>f l+v) 0 xs=fold_right (fun l v=>f l+v) 0 ys).
  { intros xs ys P;induction P;cbn [fold_right];[reflexivity|now rewrite IHP|ring|etransitivity;eassumption]. }
  unfold wgrn_quad_tree;cbn [wgrn_reduction_real];repeat rewrite wgrn_lane_tree_real;fold f.
  transitivity (fold_right (fun l v=>f l+v) 0
    [lane;Nat.lxor lane 1;Nat.lxor lane 2;Nat.lxor (Nat.lxor lane 2) 1]).
  - cbn [fold_right];unfold f;ring.
  - rewrite (SumPermutation _ _ (wgrn_butterfly_members lane L));cbn [fold_right policy_sum];ring.
Qed.

Lemma wgrn_quad_real_channel_sum : forall ideal lane,
  (lane<4)%nat ->
  wgrn_reduction_real (fun l p=>ideal (wgrn_local_column l p 0)+ideal (wgrn_local_column l p 1))
    (wgrn_quad_tree lane)=policy_sum 64 ideal.
Proof.
  intros ideal lane L;rewrite wgrn_quad_tree_real by exact L.
  change 64%nat with (8*8)%nat;rewrite policy_sum_split.
  rewrite policy_sum_swap.
  apply policy_sum_ext;intros pair P.
  change 8%nat with (4*2)%nat at 2.
  rewrite (@policy_sum_split 4 2).
  apply policy_sum_ext;intros q Q.
  unfold wgrn_local_column;rewrite (Nat.mod_small q 4 Q).
  cbn [policy_sum].
  replace (pair*(4*2)+(q*2+0))%nat with (8*pair+2*q+0)%nat by lia.
  replace (pair*(4*2)+(q*2+1))%nat with (8*pair+2*q+1)%nat by lia;ring.
Qed.

From Kcert.Spec.numerics Require Import FloatingExpApproxBound FloatingHardwareContract.

Lemma wgrn_center_scale_valid : policy_finite wgrn_center_scale /\ fp32_word_real wgrn_center_scale=1/64.
Proof.
  split.
  - split;[unfold floating_raw_valid,wgrn_center_scale;cbn;lia|].
    apply expa_constant_finite;unfold wgrn_center_scale;lia.
  - unfold wgrn_center_scale;fp32_constant_value 8388608 536870912.
Qed.
Lemma wgrn_epsilon_valid : policy_finite wgrn_epsilon /\ 0<fp32_word_real wgrn_epsilon.
Proof.
  assert (Domain:h100_rsqrt_fp32_normal wgrn_epsilon) by (unfold h100_rsqrt_fp32_normal,wgrn_epsilon;lia).
  destruct (hopper_positive_normal_fields _ Domain) as [Valid [Class Sign]].
  split;[split;[exact Valid|apply expa_constant_finite;unfold wgrn_epsilon;lia]|].
  destruct (fp32_hw_positive_value _ Valid (or_intror Class) Sign);tauto.
Qed.

Definition wgrn_pair_sum (words:nat->Z) lane pair :=
  policy_add (words (wgrn_local_column lane pair 0)) (words (wgrn_local_column lane pair 1)).
Definition wgrn_real_pair (ideal:nat->R) lane pair :=
  ideal (wgrn_local_column lane pair 0)+ideal (wgrn_local_column lane pair 1).

Lemma wgrn_pair_sum_error : forall words ideal component_error lane pair,
  let left:=wgrn_local_column lane pair 0 in let right:=wgrn_local_column lane pair 1 in
  policy_finite (words left) -> policy_finite (words right) ->
  Rabs (fp32_word_real (words left)+fp32_word_real (words right))<=policy_overflow ->
  Rabs (fp32_word_real (words left)-ideal left)<=component_error left ->
  Rabs (fp32_word_real (words right)-ideal right)<=component_error right ->
  policy_finite (wgrn_pair_sum words lane pair) /\
  Rabs (fp32_word_real (wgrn_pair_sum words lane pair)-wgrn_real_pair ideal lane pair)<=
    component_error left+component_error right+fp32_u*Rabs (fp32_word_real (words left)+fp32_word_real (words right)).
Proof.
  intros words ideal E lane pair left right L R Room El Er.
  destruct (policy_add_relative _ _ L R Room) as [F [_ Round]];split;[exact F|].
  unfold wgrn_pair_sum,wgrn_real_pair;fold left right.
  set (a:=fp32_word_real (words left)) in *;set (b:=fp32_word_real (words right)) in *.
  set (z:=fp32_word_real (policy_add (words left) (words right))) in *.
  replace (z-(ideal left+ideal right)) with ((z-(a+b))+((a-ideal left)+(b-ideal right))) by ring.
  pose proof (Rabs_triang (z-(a+b)) ((a-ideal left)+(b-ideal right))).
  pose proof (Rabs_triang (a-ideal left) (b-ideal right));lra.
Qed.

Lemma wgrn_scaled_reduction_error : forall sum reference result offset reduction_error rounding_error,
  Rabs (sum-reference)<=reduction_error ->
  Rabs (result-(sum/64+offset))<=rounding_error ->
  Rabs (result-(reference/64+offset))<=rounding_error+reduction_error/64.
Proof.
  intros sum reference result offset reduction_error rounding_error Sum Round.
  replace (result-(reference/64+offset)) with
    ((result-(sum/64+offset))+(sum-reference)/64) by (unfold Rdiv;ring).
  pose proof (Rabs_triang (result-(sum/64+offset)) ((sum-reference)/64)) as Combine.
  assert (Scaled:Rabs ((sum-reference)/64)=Rabs (sum-reference)/64).
  { unfold Rdiv;rewrite Rabs_mult,(Rabs_pos_eq (/64)) by lra;reflexivity. }
  rewrite Scaled in Combine;unfold Rdiv in *;lra.
Qed.

Theorem wgrn_mean_budget : forall words ideal leaf_error lane,
  (lane<4)%nat ->
  let leaves:=wgrn_pair_sum words in let tree:=wgrn_quad_tree lane in
  let sum:=wgrn_reduction_word leaves tree in
  wgrn_reduction_room leaves tree ->
  (forall l p,Rabs (fp32_word_real (leaves l p)-wgrn_real_pair ideal l p)<=leaf_error l p) ->
  Rabs (fp32_word_real sum/64)<=policy_overflow ->
  policy_finite (wgrn_mean words lane) /\
  Rabs (fp32_word_real (wgrn_mean words lane)-policy_mean 64 ideal)<=
    fp32_u*Rabs (fp32_word_real sum/64)+policy_tiny+wgrn_reduction_budget leaves leaf_error tree/64.
Proof.
  intros words ideal leaf_error lane L leaves tree sum Room Leaves Scale.
  destruct (wgrn_reduction_error leaves (wgrn_real_pair ideal) leaf_error tree Room Leaves) as [FS Error].
  unfold tree,wgrn_real_pair in Error;rewrite wgrn_quad_real_channel_sum in Error by exact L;change (Rabs (fp32_word_real sum-policy_sum 64 ideal)<=wgrn_reduction_budget leaves leaf_error tree) in Error.
  destruct wgrn_center_scale_valid as [FV V].
  assert (ScaleValue:fp32_word_real sum*fp32_word_real wgrn_center_scale=fp32_word_real sum/64)
    by (rewrite V;unfold Rdiv;rewrite Rmult_1_l;reflexivity).
  destruct (policy_multiply_error sum wgrn_center_scale FS FV ltac:(rewrite ScaleValue;exact Scale)) as [F [_ Product]].
  rewrite ScaleValue in Product.
  unfold wgrn_mean;fold leaves;rewrite <-wgrn_quad_tree_word;fold tree sum.
  split;[exact F|].
  unfold policy_mean;replace (INR 64) with (64:R) by (cbn;ring).
  change (Rabs (fp32_word_real (policy_multiply sum wgrn_center_scale)-policy_sum 64 ideal/64)<=
    fp32_u*Rabs (fp32_word_real sum/64)+policy_tiny+wgrn_reduction_budget leaves leaf_error tree/64).
  pose proof (wgrn_scaled_reduction_error (fp32_word_real sum) (policy_sum 64 ideal)
    (fp32_word_real (policy_multiply sum wgrn_center_scale)) 0 _
    (fp32_u*Rabs (fp32_word_real sum/64)+policy_tiny) Error) as Bound.
  rewrite !Rplus_0_r in Bound. apply Bound,Product.
Qed.

Lemma wgrn_center_error : forall x mean ideal mean_ideal result local input statistic,
  Rabs (result-(x-mean))<=local -> Rabs (x-ideal)<=input -> Rabs (mean-mean_ideal)<=statistic ->
  Rabs (result-(ideal-mean_ideal))<=local+input+statistic.
Proof.
  intros x mean ideal m r Local Input Stat Round First Avg.
  replace (r-(ideal-m)) with ((r-(x-mean))+((x-ideal)+(-(mean-m)))) by ring.
  pose proof (Rabs_triang (r-(x-mean)) ((x-ideal)+(-(mean-m)))).
  pose proof (Rabs_triang (x-ideal) (-(mean-m))) as Sum;rewrite Rabs_Ropp in Sum;lra.
Qed.

Lemma wgrn_centered_budget : forall words ideal lane column component_error mean_error,
  policy_finite (words column) -> policy_finite (wgrn_mean words lane) ->
  let x:=fp32_word_real (words column) in let mean:=fp32_word_real (wgrn_mean words lane) in
  Rabs (x-mean)<=policy_overflow -> Rabs (x-ideal column)<=component_error ->
  Rabs (mean-policy_mean 64 ideal)<=mean_error ->
  policy_finite (wgrn_centered words lane column) /\
  Rabs (fp32_word_real (wgrn_centered words lane column)-(ideal column-policy_mean 64 ideal))<=
  fp32_u*Rabs (x-mean)+component_error+mean_error.
Proof.
  intros words ideal lane j component_error mean_error W M x mean Room Input Mean.
  destruct (policy_subtract_relative _ _ W M Room) as [F [_ Round]];split;[exact F|].
  exact (wgrn_center_error x mean (ideal j) (policy_mean 64 ideal)
    (fp32_word_real (wgrn_centered words lane j)) _ _ _ Round Input Mean).
Qed.

Definition wgrn_square_pair (words:nat->Z) lane pair :=
  let x:=wgrn_centered words lane (wgrn_local_column lane pair 0) in
  let y:=wgrn_centered words lane (wgrn_local_column lane pair 1) in
  policy_fma y y (policy_multiply x x).
Definition wgrn_ideal_center (values:nat->R) column := values column-policy_mean 64 values.
Definition wgrn_ideal_square (values:nat->R) column := wgrn_ideal_center values column*wgrn_ideal_center values column.

Lemma wgrn_square_perturbation : forall actual exact error,
  Rabs (actual-exact)<=error -> Rabs (actual*actual-exact*exact)<=Rabs (actual+exact)*error.
Proof.
  intros a b e E;replace (a*a-b*b) with ((a+b)*(a-b)) by ring.
  rewrite Rabs_mult;apply Rmult_le_compat_l;[apply Rabs_pos|exact E].
Qed.

Lemma wgrn_square_pair_error : forall x y ideal_x ideal_y error_x error_y,
  policy_finite x -> policy_finite y ->
  let a:=fp32_word_real x in let b:=fp32_word_real y in let xx:=policy_multiply x x in
  Rabs (a*a)<=policy_overflow -> Rabs (b*b+fp32_word_real xx)<=policy_overflow ->
  Rabs (a-ideal_x)<=error_x -> Rabs (b-ideal_y)<=error_y ->
  policy_finite (policy_fma y y xx) /\
  Rabs (fp32_word_real (policy_fma y y xx)-(ideal_x*ideal_x+ideal_y*ideal_y))<=
    fp32_u*Rabs (b*b+fp32_word_real xx)+policy_tiny+
    fp32_u*Rabs (a*a)+policy_tiny+
    Rabs (a+ideal_x)*error_x+Rabs (b+ideal_y)*error_y.
Proof.
  intros x y i j Ex Ey X Y a b xx Room1 Room2 Bound1 Bound2.
  destruct (policy_multiply_error x x X X Room1) as [F [_ E1]].
  destruct (policy_fma_error y y xx Y Y F Room2) as [Out [_ E2]].
  split;[exact Out|].
  fold a xx in E1;fold b in E2.
  set (p:=fp32_word_real xx) in *;set (q:=fp32_word_real (policy_fma y y xx)) in *.
  pose proof (wgrn_square_perturbation a i Ex Bound1) as E3.
  pose proof (wgrn_square_perturbation b j Ey Bound2) as E4.
  replace (q-(i*i+j*j)) with ((q-(b*b+p))+((p-a*a)+((a*a-i*i)+(b*b-j*j)))) by ring.
  pose proof (Rabs_triang (a*a-i*i) (b*b-j*j)).
  pose proof (Rabs_triang (p-a*a) ((a*a-i*i)+(b*b-j*j))).
  pose proof (Rabs_triang (q-(b*b+p)) ((p-a*a)+((a*a-i*i)+(b*b-j*j)))).
  lra.
Qed.

Theorem wgrn_shifted_variance_budget : forall words ideal leaf_error lane,
  (lane<4)%nat ->
  let leaves:=wgrn_square_pair words in let tree:=wgrn_quad_tree lane in
  let sum:=wgrn_reduction_word leaves tree in
  let epsilon:=fp32_word_real wgrn_epsilon in
  wgrn_reduction_room leaves tree ->
  (forall l p,Rabs (fp32_word_real (leaves l p)-wgrn_real_pair (wgrn_ideal_square ideal) l p)<=leaf_error l p) ->
  Rabs (fp32_word_real sum/64+epsilon)<=policy_overflow ->
  policy_finite (wgrn_variance_plus_epsilon words lane) /\
  Rabs (fp32_word_real (wgrn_variance_plus_epsilon words lane)-(policy_variance 64 ideal+epsilon))<=
    fp32_u*Rabs (fp32_word_real sum/64+epsilon)+policy_tiny+wgrn_reduction_budget leaves leaf_error tree/64.
Proof.
  intros words ideal leaf_error lane L leaves tree sum epsilon Room Leaves Headroom.
  destruct (wgrn_reduction_error leaves (wgrn_real_pair (wgrn_ideal_square ideal)) leaf_error tree Room Leaves)
    as [FS Error].
  unfold tree,wgrn_real_pair in Error;rewrite wgrn_quad_real_channel_sum in Error by exact L;change (Rabs (fp32_word_real sum-policy_sum 64 (wgrn_ideal_square ideal))<=wgrn_reduction_budget leaves leaf_error tree) in Error.
  destruct wgrn_center_scale_valid as [Scale SV];destruct wgrn_epsilon_valid as [Eps Positive].
  assert (Factor:fp32_word_real sum*fp32_word_real wgrn_center_scale=fp32_word_real sum/64)
    by (rewrite SV;unfold Rdiv;rewrite Rmult_1_l;reflexivity).
  destruct (policy_fma_error sum wgrn_center_scale wgrn_epsilon FS Scale Eps ltac:(rewrite Factor;exact Headroom))
    as [Finite [_ Round]].
  rewrite Factor in Round;fold epsilon in Round.
  unfold wgrn_variance_plus_epsilon;fold leaves;rewrite <-wgrn_quad_tree_word;fold tree sum.
  split;[exact Finite|].
  assert (Reference:policy_variance 64 ideal=policy_sum 64 (wgrn_ideal_square ideal)/64).
  { unfold policy_variance;replace (INR 64) with (64:R) by (cbn;ring);reflexivity. }
  rewrite Reference.
  change (Rabs (fp32_word_real (policy_fma sum wgrn_center_scale wgrn_epsilon)-
    (policy_sum 64 (wgrn_ideal_square ideal)/64+epsilon))<=
    fp32_u*Rabs (fp32_word_real sum/64+epsilon)+policy_tiny+wgrn_reduction_budget leaves leaf_error tree/64).
  apply (wgrn_scaled_reduction_error _ _ _ _ _ _ Error Round).
Qed.

(** Compose the rounded-reference division envelope with the rounding error
    of that reference. This preserves the two-step device specification. *)
Definition wgrn_division_budget a b result :=
  hopper_div_step_bound result (policy_divide a b)+
  fp32_u*Rabs (fp32_word_real a/fp32_word_real b)+policy_tiny.

Theorem wgrn_division_real_bound : forall ops a b,
  h100_div_fp32_swish_conformance (fun x y result=>wgrn_div ops x y=result) ->
  h100_div_fp32_numerator a -> h100_div_fp32_denominator b ->
  policy_finite a -> policy_finite b -> 0<fp32_word_real b ->
  Rabs (fp32_word_real a/fp32_word_real b)<=policy_overflow ->
  let result:=wgrn_div ops a b in
  policy_finite result /\ Rabs (fp32_word_real result-fp32_word_real a/fp32_word_real b)<=wgrn_division_budget a b result.
Proof.
  intros ops a b Native A B FA FB Positive Room result.
  destruct (hopper_div_device_error (fun x y result=>wgrn_div ops x y=result) a b result Native A B eq_refl)
    as [rn [Rounded [Finite [_ Steps]]]].
  split;[exact Finite|].
  assert (Reference:policy_divide a b=rn) by (unfold policy_divide,policy_binary,h100_div_fp32_rounded in *;rewrite Rounded;reflexivity).
  destruct (policy_divide_error _ _ FA FB ltac:(lra) Room) as [_ [_ Round]].
  unfold wgrn_division_budget;rewrite Reference in *.
  set (v:=fp32_word_real a/fp32_word_real b) in *.
  set (r:=fp32_word_real rn) in *;set (z:=fp32_word_real result) in *.
  replace (z-v) with ((z-r)+(r-v)) by ring.
  pose proof (Rabs_triang (z-r) (r-v));lra.
Qed.

Definition wgrn_mean_budget_value words errors lane :=
  let leaves:=wgrn_pair_sum words in let tree:=wgrn_quad_tree lane in
  let sum:=fp32_word_real (wgrn_reduction_word leaves tree) in
  fp32_u*Rabs (sum/64)+policy_tiny+wgrn_reduction_budget leaves errors tree/64.
Definition wgrn_variance_budget_value words errors lane :=
  let leaves:=wgrn_square_pair words in let tree:=wgrn_quad_tree lane in
  let sum:=fp32_word_real (wgrn_reduction_word leaves tree) in
  fp32_u*Rabs (sum/64+fp32_word_real wgrn_epsilon)+policy_tiny+wgrn_reduction_budget leaves errors tree/64.
Definition wgrn_center_budget_value words errors lane column input_error :=
  fp32_u*Rabs (fp32_word_real (words column)-fp32_word_real (wgrn_mean words lane))+
  input_error+wgrn_mean_budget_value words errors lane.

(** Numerical composition of the executed group, from the prefix and
    square-pair leaf errors through the actual butterfly reduction. *)
Theorem wgrn_composed_group_error : forall ops words ideal lane column gamma beta input_error mean_errors square_errors,
  (lane<4)%nat ->
  let tree:=wgrn_quad_tree lane in
  let mean_leaves:=wgrn_pair_sum words in
  let square_leaves:=wgrn_square_pair words in
  let mean_sum:=fp32_word_real (wgrn_reduction_word mean_leaves tree) in
  let square_sum:=fp32_word_real (wgrn_reduction_word square_leaves tree) in
  let x:=fp32_word_real (words column) in
  let mean:=fp32_word_real (wgrn_mean words lane) in
  let eps:=fp32_word_real wgrn_epsilon in
  let center:=wgrn_centered words lane column in
  let variance:=wgrn_variance_plus_epsilon words lane in
  let inverse:=wgrn_rsqrt ops variance in
  h100_rsqrt_fp32_positive_normal_conformance (fun a b=>wgrn_rsqrt ops a=b) ->
  h100_rsqrt_fp32_normal variance ->
  wgrn_reduction_room mean_leaves tree -> wgrn_reduction_room square_leaves tree ->
  (forall l p,Rabs (fp32_word_real (mean_leaves l p)-wgrn_real_pair ideal l p)<=mean_errors l p) ->
  (forall l p,Rabs (fp32_word_real (square_leaves l p)-wgrn_real_pair (wgrn_ideal_square ideal) l p)<=square_errors l p) ->
  Rabs (mean_sum/64)<=policy_overflow -> Rabs (square_sum/64+eps)<=policy_overflow ->
  policy_finite (words column) -> policy_finite gamma -> policy_finite beta ->
  Rabs (x-mean)<=policy_overflow -> Rabs (x-ideal column)<=input_error ->
  Rabs (fp32_word_real center*fp32_word_real inverse)<=policy_overflow ->
  Rabs (fp32_word_real (policy_multiply center inverse)*fp32_word_real gamma+fp32_word_real beta)<=policy_overflow ->
  let cideal:=wgrn_ideal_center ideal column in
  let videal:=policy_variance 64 ideal+eps in
  policy_finite (wgrn_group_output ops words lane column gamma beta) /\
  Rabs (fp32_word_real (wgrn_group_output ops words lane column gamma beta) -
    (cideal/sqrt videal*fp32_word_real gamma+fp32_word_real beta)) <=
  wgrn_affine_local_budget center inverse gamma beta +
  Rabs (fp32_word_real gamma)*wgrn_normalizer_budget (fp32_word_real center) cideal
    (fp32_word_real variance) videal (wgrn_center_budget_value words mean_errors lane column input_error)
    (wgrn_variance_budget_value words square_errors lane).
Proof.
  intros ops words ideal lane column gamma beta I M S L tree mean_leaves square_leaves
    mean_sum square_sum x mean eps center variance inverse Native Range MeanRoom SquareRoom
    MeanLeaves SquareLeaves MeanScale SquareScale X G B XSub Err Mul Aff cideal videal.
  destruct (wgrn_mean_budget words ideal M lane L MeanRoom MeanLeaves MeanScale) as [MeanFinite MeanError].
  destruct (wgrn_centered_budget words ideal lane column I (wgrn_mean_budget_value words M lane) X MeanFinite
    XSub Err MeanError) as [CenterFinite CenterError].
  destruct (wgrn_shifted_variance_budget words ideal S lane L SquareRoom SquareLeaves SquareScale) as [_ VarError].
  assert (Positive:0<videal).
  { unfold videal,eps;pose proof (proj2 wgrn_epsilon_valid).
    pose proof (policy_variance_nonneg 64 ideal ltac:(lia));lra. }
  exact (wgrn_group_output_error ops words ideal lane column gamma beta
    (wgrn_center_budget_value words M lane column I) (wgrn_variance_budget_value words S lane)
    Native Range CenterFinite G B Positive CenterError VarError Mul Aff).
Qed.
