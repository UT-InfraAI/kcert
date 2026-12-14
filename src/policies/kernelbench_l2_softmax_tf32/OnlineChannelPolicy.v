(** The retained online channel softmax and the original ordered #49 tail. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations PolicySoftmax
  PolicySoftmaxWords PolicyTransport PolicyActivations.
From Kcert.Numerics.online Require Import OnlineSoftmax RowTail Persistent.
From Kcert.Numerics.registry Require Import OnlineSoftmaxRegisteredPass.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_softmax_conv Require Import ChainPolicy.

Local Open Scope R_scope.

Theorem l249_retained_channel_sigmoid_budget : forall request tree input bias maximum channel,
  online_softmax_validate request=OnlineAccepted tree ->
  request_kind request=SoftmaxRows -> request_width request=64%Z ->
  let T := tree_steps tree in let L := tree_lanes tree in
  let R := tree_rows2 tree in let W2 := tree_width2 tree in
  let load := online_load T L R W2 (tree_kappa tree) in
  let words := persistent_biased_input input bias in
  let candidate := persistent_probability T L R W2 words channel in
  let reference := l2c_softmax_word words maximum 64 channel in
  policy_row_max 64 words maximum 64 -> (channel<64)%nat ->
  Rabs (fp32_word_real candidate)<=policy_overflow ->
  Rabs (fp32_word_real reference)<=policy_overflow ->
  policy_finite (l2_sigmoid_word candidate) /\ policy_finite (l2_sigmoid_word reference) /\
  Rabs (fp32_word_real (l2_sigmoid_word candidate)-fp32_word_real (l2_sigmoid_word reference)) <=
  (row_relative policy_exp_relative load * row_exact 64 words channel+
   row_absolute policy_exp_relative load+l2c_own 64 64 words channel)/4+2*l2_sigmoid_own.
Proof.
  intros request tree input bias maximum channel Valid Kind WidthRequest T L R W2 load words
    candidate reference Row Channel CandidateRoom ReferenceRoom.
  destruct (online_softmax_pass_refines request tree Valid Kind) as [Width [_ [_ Online]]].
  assert (WidthNat:online_width T L R W2=64%nat).
  { unfold T,L,R,W2; lia. }
  assert (Finite:row_finite (online_width T L R W2) words).
  { rewrite WidthNat; intros index Range; apply (proj1 (proj2 (proj2 Row) index Range)). }
  assert (Active:(channel<online_width T L R W2)%nat) by (now rewrite WidthNat).
  destruct (Online words channel Finite Active)
    as [Candidate [_ [CandidateError _]]].
  change (policy_finite (online_output T L R W2 words channel)) in Candidate.
  rewrite <-persistent_probability_matches_online in Candidate,CandidateError.
  fold candidate in Candidate,CandidateError.
  fold T L R W2 load in CandidateError.
  rewrite WidthNat in CandidateError.
  destruct (l2c_softmax_own 64 words maximum 64 channel l2c_side64 Row Channel)
    as [Reference ReferenceError].
  change (policy_finite reference) in Reference.
  change (Rabs (fp32_word_real reference-row_exact 64 words channel)<=l2c_own 64 64 words channel)
    in ReferenceError.
  destruct (l2_sigmoid_transport _ _ _ Candidate CandidateRoom CandidateError) as [CF CB].
  destruct (l2_sigmoid_transport _ _ _ Reference ReferenceRoom ReferenceError) as [RF RB].
  split; [exact CF|split; [exact RF|]].
  pose proof (policy_abs_sub_triangle (fp32_word_real (l2_sigmoid_word candidate))
    (policy_sigmoid (row_exact 64 words channel)) (fp32_word_real (l2_sigmoid_word reference))) as Bound.
  replace (policy_sigmoid (row_exact 64 words channel)-fp32_word_real (l2_sigmoid_word reference)) with
    (-(fp32_word_real (l2_sigmoid_word reference)-policy_sigmoid (row_exact 64 words channel))) in Bound by ring.
  rewrite Rabs_Ropp in Bound; lra.
Qed.

Theorem l249_strided_channel_publication : forall batches channels plane index,
  (index<batches*channels*plane)%nat ->
  exists! coordinate:nat*(nat*nat),
    (fst coordinate<batches /\ fst (snd coordinate)<channels /\ snd (snd coordinate)<plane /\
     index=(fst coordinate*channels+fst (snd coordinate))*plane+snd (snd coordinate))%nat.
Proof.
  intros batches channels plane index InRange.
  destruct (persistent_row_publication_address (batches*channels) plane index InRange)
    as [[row pixel] [[Row [Pixel Index]] UniqueIndex]].
  destruct (persistent_row_publication_address batches channels row Row)
    as [[batch channel] [[Batch [Channel RowIndex]] UniqueRow]].
  cbn in Row,Pixel,Index,Batch,Channel,RowIndex.
  exists (batch,(channel,pixel)); split.
  - cbn; repeat split; try assumption; nia.
  - intros [other_batch [other_channel other_pixel]] [OtherBatch [OtherChannel [OtherPixel OtherIndex]]].
    cbn in OtherBatch,OtherChannel,OtherPixel,OtherIndex.
    assert (Pair:(row,pixel)=(other_batch*channels+other_channel,other_pixel)%nat).
    { apply UniqueIndex; cbn; repeat split; try assumption; nia. }
    injection Pair as OtherRow PixelEqual.
    assert (BatchChannel:(batch,channel)=(other_batch,other_channel)).
    { apply UniqueRow; cbn; repeat split; assumption. }
    now injection BatchChannel as -> ->; subst other_pixel.
Qed.
