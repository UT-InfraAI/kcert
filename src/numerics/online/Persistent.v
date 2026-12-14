(** Keep the packet maxima and masses inside one row's launch. The two
    column folds keep the online pass's increasing row and column order. *)
From Stdlib Require Import Arith.PeanoNat Reals.Reals ZArith.ZArith Lia Lra.
From Kcert.Spec.numerics Require Import FloatingApproxRounding FloatingExpInput PolicyOperations PolicySelection PolicyBracket.
From Kcert.Numerics.online Require Import OnlineSoftmax ThreePass RowTail.
From Kcert.Numerics.registry Require Import OnlineSoftmaxRegisteredPass.

Definition persistent_packets steps lanes rows2 width2 input :=
  fun packet=>online_partial lanes (online_columns lanes rows2 width2) input packet steps.

Lemma persistent_maximum_fold_ext : forall (left right:nat->Z) count initial,
  (forall i,left i=right i) ->
  policy_max_fold initial count left=policy_max_fold initial count right.
Proof.
  intros left right count initial Pointwise. induction count as [|i IH];[reflexivity|].
  cbn [policy_max_fold]. now rewrite IH,Pointwise.
Qed.

Definition persistent_row_maximum steps lanes rows2 width2 input :=
  policy_max_fold policy_negative_infinity width2 (fun col=>
    policy_max_fold policy_negative_infinity rows2 (fun row=>
      fst (persistent_packets steps lanes rows2 width2 input (row*width2+col)%nat))).

Lemma persistent_row_maximum_matches : forall steps lanes rows2 width2 input,
  persistent_row_maximum steps lanes rows2 width2 input=online_maximum steps lanes rows2 width2 input.
Proof.
  intros. unfold persistent_row_maximum,online_maximum.
  apply persistent_maximum_fold_ext;intros col;unfold online_q.
  apply persistent_maximum_fold_ext;intros row;reflexivity.
Qed.

Definition persistent_row_total steps lanes rows2 width2 input maximum :=
  policy_fold_add 0%Z width2 (fun col=>
    policy_fold_add 0%Z rows2 (fun row=>
      let part:=persistent_packets steps lanes rows2 width2 input (row*width2+col)%nat in
      policy_multiply (snd part) (policy_exp (policy_subtract (fst part) maximum)))).

Definition persistent_probability steps lanes rows2 width2 input column :=
  let maximum:=persistent_row_maximum steps lanes rows2 width2 input in
  let total:=persistent_row_total steps lanes rows2 width2 input maximum in
  policy_multiply (policy_exp (policy_subtract (input column) maximum)) (policy_divide policy_one total).

Theorem persistent_probability_matches_online : forall steps lanes rows2 width2 input column,
  persistent_probability steps lanes rows2 width2 input column=online_output steps lanes rows2 width2 input column.
Proof.
  intros. unfold persistent_probability.
  rewrite persistent_row_maximum_matches. reflexivity.
Qed.

Definition persistent_biased_input (input bias:nat->Z) column :=
  policy_add (input column) (bias column).
Definition persistent_scaled_word steps lanes rows2 width2 input bias (scale:nat->Z) column :=
  policy_multiply (persistent_probability steps lanes rows2 width2 (persistent_biased_input input bias) column)
    (scale column).

(** The probability comparison is exactly the registered budget on the
    transformed row. The same FP32 multiply publishes each probability. *)
Theorem persistent_scaled_word_uses_registered_budget : forall q t,
  online_softmax_validate q=OnlineAccepted t -> request_kind q=SoftmaxRows ->
  let T:=tree_steps t in let L:=tree_lanes t in let R:=tree_rows2 t in let W2:=tree_width2 t in
  let W:=online_width T L R W2 in let k:=tree_kappa t in
  let E:=online_softmax_exp_word (request_exp q) in
  let eps:=online_softmax_exp_epsilon (request_exp q) in
  let rc:=row_relative policy_exp_relative (online_load T L R W2 k) in
  let ac:=row_absolute policy_exp_relative (online_load T L R W2 k) in
  let rr:=row_relative eps (three_load eps W k) in
  let ar:=row_absolute eps (three_load eps W k) in
  forall input bias (scale:nat->Z) i,
    let x:=persistent_biased_input input bias in
    row_finite W x -> (i<W)%nat ->
    exists candidate reference,
       policy_finite candidate /\ policy_finite reference /\
       persistent_scaled_word T L R W2 input bias scale i=policy_multiply candidate (scale i) /\
       reference=three_output E W x i /\
       (Rabs (fp32_word_real candidate - fp32_word_real reference) <=
        (rc+rr)*row_exact W x i+(ac+ar))%R.
Proof.
  intros q t Valid Kind T L R W2 W k E eps rc ac rr ar input bias scale i x Finite Column.
  destruct (online_softmax_pass_refines q t Valid Kind) as [_ [_ [_ Compare]]].
  destruct (Compare x i Finite Column) as [Candidate [Reference [_ [_ Bound]]]].
  exists (online_output T L R W2 x i),(three_output E W x i).
  split;[exact Candidate|]. split;[exact Reference|]. split.
  - unfold persistent_scaled_word. now rewrite persistent_probability_matches_online.
  - split;[reflexivity|exact Bound].
Qed.

Theorem persistent_scale_preserves_error_budget : forall candidate reference scale delta,
  policy_finite candidate -> policy_finite reference -> policy_finite scale ->
  let c:=fp32_word_real candidate in let r:=fp32_word_real reference in
  let s:=fp32_word_real scale in
  (Rabs (c-r)<=delta)%R ->
  (Rabs (c*s)<=policy_overflow)%R -> (Rabs (r*s)<=policy_overflow)%R ->
  policy_finite (policy_multiply candidate scale) /\
  policy_finite (policy_multiply reference scale) /\
  (Rabs (fp32_word_real (policy_multiply candidate scale)-
         fp32_word_real (policy_multiply reference scale)) <=
   Rabs s*delta+fp32_u*(Rabs (c*s)+Rabs (r*s))+2*policy_tiny)%R.
Proof.
  intros candidate reference scale delta Candidate Reference Scale c r s Distance CProduct RProduct.
  destruct (policy_multiply_error candidate scale Candidate Scale CProduct) as [CFinite [_ CError]].
  destruct (policy_multiply_error reference scale Reference Scale RProduct) as [RFinite [_ RError]].
  split;[exact CFinite|]. split;[exact RFinite|].
  set (scaled_c:=fp32_word_real (policy_multiply candidate scale)) in *.
  set (scaled_r:=fp32_word_real (policy_multiply reference scale)) in *.
  change (Rabs (scaled_c-c*s)<=fp32_u*Rabs (c*s)+policy_tiny)%R in CError.
  change (Rabs (scaled_r-r*s)<=fp32_u*Rabs (r*s)+policy_tiny)%R in RError.
  assert (Scaled:(Rabs ((c-r)*s)<=Rabs s*delta)%R).
  { rewrite Rabs_mult,Rmult_comm. apply Rmult_le_compat_l;[apply Rabs_pos|exact Distance]. }
  replace (scaled_c-scaled_r)%R with ((scaled_c-c*s)+((c-r)*s + -(scaled_r-r*s)))%R by ring.
  pose proof (Rabs_triang (scaled_c-c*s) ((c-r)*s + -(scaled_r-r*s))).
  pose proof (Rabs_triang ((c-r)*s) (-(scaled_r-r*s))).
  rewrite Rabs_Ropp in H0. lra.
Qed.

Theorem persistent_row_publication_address : forall rows width index,
  (index<rows*width)%nat ->
  exists! coordinate:nat*nat,
    (fst coordinate<rows /\ snd coordinate<width /\ index=fst coordinate*width+snd coordinate)%nat.
Proof.
  intros rows width index Active.
  assert (Positive:width<>0%nat) by nia.
  exists ((index/width)%nat,(index mod width)%nat). split.
  - cbn. split;[apply Nat.Div0.div_lt_upper_bound;lia|].
    split;[apply Nat.mod_upper_bound;exact Positive|].
    rewrite Nat.mul_comm. apply Nat.div_mod_eq.
  - intros [row col] [R [C Index]]. cbn in *.
    assert (Order:index=(col+row*width)%nat) by lia. rewrite Order.
    rewrite Nat.div_add by exact Positive. rewrite Nat.Div0.mod_add.
    rewrite (Nat.div_small col width C),(Nat.mod_small col width C). reflexivity.
Qed.
