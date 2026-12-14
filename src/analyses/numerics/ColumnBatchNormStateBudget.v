(** Source-order running-statistic error transport for two training histories. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lia Lra Psatz.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
  PolicyOperations PolicyTransport.
From Kcert.Analyses Require Import ordered_gemm.ColumnBatchNormOrder.

Local Open Scope R_scope.

Definition cbh_scale_pair_roundoff left right scale :=
  fp32_u * (Rabs (fp32_word_real left*fp32_word_real scale) +
    Rabs (fp32_word_real right*fp32_word_real scale)) + 2*policy_tiny.

Lemma cbh_shared_scale_pair : forall left right scale error,
  policy_finite left -> policy_finite right -> policy_finite scale ->
  Rabs (fp32_word_real left-fp32_word_real right)<=error ->
  Rabs (fp32_word_real left*fp32_word_real scale)<=policy_overflow ->
  Rabs (fp32_word_real right*fp32_word_real scale)<=policy_overflow ->
  policy_finite (policy_multiply left scale) /\ policy_finite (policy_multiply right scale) /\
  Rabs (fp32_word_real (policy_multiply left scale)-fp32_word_real (policy_multiply right scale)) <=
  Rabs (fp32_word_real scale)*error+cbh_scale_pair_roundoff left right scale.
Proof.
  intros left right scale error Left Right Scale Input LeftRoom RightRoom.
  destruct (policy_multiply_error _ _ Left Scale LeftRoom) as [LeftFinite [_ LeftError]].
  destruct (policy_multiply_error _ _ Right Scale RightRoom) as [RightFinite [_ RightError]].
  split; [exact LeftFinite|split; [exact RightFinite|]].
  set (a:=fp32_word_real left) in *; set (b:=fp32_word_real right) in *.
  set (s:=fp32_word_real scale) in *.
  set (av:=fp32_word_real (policy_multiply left scale)) in *.
  set (bv:=fp32_word_real (policy_multiply right scale)) in *.
  assert (Ideal:Rabs (a*s-b*s)<=Rabs s*error).
  { replace (a*s-b*s) with (s*(a-b)) by ring; rewrite Rabs_mult.
    apply Rmult_le_compat_l; [apply Rabs_pos|exact Input]. }
  pose proof (policy_abs_sub_triangle av (a*s) bv).
  pose proof (policy_abs_sub_triangle (a*s) (b*s) bv).
  replace (a*s-bv) with (-(bv-a*s)) in * by ring.
  replace (b*s-bv) with (-(bv-b*s)) in * by ring.
  rewrite !Rabs_Ropp in *.
  unfold cbh_scale_pair_roundoff; fold a b s.
  nra.
Qed.

Definition cbh_unbiased_word variance count degrees :=
  policy_divide (policy_multiply variance count) degrees.

Theorem cbh_unbiased_variance_pair : forall variance other count degrees error,
  let left := policy_multiply variance count in
  let right := policy_multiply other count in
  let divisor := fp32_word_real degrees in
  policy_finite variance -> policy_finite other -> policy_finite count -> policy_finite degrees ->
  divisor<>0 ->
  Rabs (fp32_word_real variance-fp32_word_real other)<=error ->
  Rabs (fp32_word_real variance*fp32_word_real count)<=policy_overflow ->
  Rabs (fp32_word_real other*fp32_word_real count)<=policy_overflow ->
  Rabs (fp32_word_real left/divisor)<=policy_overflow ->
  Rabs (fp32_word_real right/divisor)<=policy_overflow ->
  policy_finite (cbh_unbiased_word variance count degrees) /\
  policy_finite (cbh_unbiased_word other count degrees) /\
  Rabs (fp32_word_real (cbh_unbiased_word variance count degrees)-
    fp32_word_real (cbh_unbiased_word other count degrees)) <=
    (Rabs (fp32_word_real count)*error+cbh_scale_pair_roundoff variance other count)/Rabs divisor+
    fp32_u*(Rabs (fp32_word_real left/divisor)+Rabs (fp32_word_real right/divisor))+2*policy_tiny.
Proof.
  intros variance other count degrees error left right divisor Var Other Count Degrees Nonzero
    Input LeftProduct RightProduct LeftQuotient RightQuotient.
  destruct (cbh_shared_scale_pair variance other count error Var Other Count Input LeftProduct RightProduct)
    as [Left [Right ProductError]].
  destruct (policy_transport_divide left degrees (fp32_word_real right) _ Left Degrees Nonzero
    LeftQuotient ProductError) as [L Error].
  destruct (policy_divide_error right degrees Right Degrees Nonzero RightQuotient) as [R [_ ErrorRight]].
  split; [exact L|split; [exact R|]].
  pose proof (policy_abs_sub_triangle (fp32_word_real (policy_divide left degrees))
    (fp32_word_real right/divisor) (fp32_word_real (policy_divide right degrees))) as Total.
  replace (fp32_word_real right/divisor-fp32_word_real (policy_divide right degrees)) with
    (-(fp32_word_real (policy_divide right degrees)-fp32_word_real right/divisor)) in Total by ring.
  rewrite Rabs_Ropp in Total.
  fold divisor in Error,ErrorRight.
  unfold cbh_unbiased_word; fold left right; nra.
Qed.

Definition cbh_update_sum prior batch keep take :=
  fp32_word_real (policy_multiply prior keep)+fp32_word_real (policy_multiply batch take).

Definition cbh_running_update_room prior batch keep take :=
  Rabs (fp32_word_real prior*fp32_word_real keep)<=policy_overflow /\
  Rabs (fp32_word_real batch*fp32_word_real take)<=policy_overflow /\
  Rabs (cbh_update_sum prior batch keep take)<=policy_overflow.

Definition cbh_running_pair_roundoff prior other batch other_batch keep take :=
  cbh_scale_pair_roundoff prior other keep+cbh_scale_pair_roundoff batch other_batch take+
  fp32_u*(Rabs (cbh_update_sum prior batch keep take)+Rabs (cbh_update_sum other other_batch keep take)).

Theorem cbh_running_update_pair : forall prior other batch other_batch keep take prior_error batch_error,
  let updated := cbn_running_update prior batch keep take in
  let other_updated := cbn_running_update other other_batch keep take in
  policy_finite prior -> policy_finite other -> policy_finite batch -> policy_finite other_batch ->
  policy_finite keep -> policy_finite take ->
  cbh_running_update_room prior batch keep take -> cbh_running_update_room other other_batch keep take ->
  Rabs (fp32_word_real prior-fp32_word_real other)<=prior_error ->
  Rabs (fp32_word_real batch-fp32_word_real other_batch)<=batch_error ->
  policy_finite updated /\ policy_finite other_updated /\
  Rabs (fp32_word_real updated-fp32_word_real other_updated) <=
  Rabs (fp32_word_real keep)*prior_error + Rabs (fp32_word_real take)*batch_error +
  cbh_running_pair_roundoff prior other batch other_batch keep take.
Proof.
  intros prior other batch other_batch keep take prior_error batch_error updated other_updated
    Prior Other Batch OtherBatch Keep Take [RoomPrior [RoomBatch RoomSum]]
    [RoomOther [RoomOtherBatch RoomOtherSum]] PriorError BatchError.
  destruct (cbh_shared_scale_pair prior other keep prior_error Prior Other Keep PriorError RoomPrior RoomOther)
    as [WeightedPrior [WeightedOther PriorBound]].
  destruct (cbh_shared_scale_pair batch other_batch take batch_error Batch OtherBatch Take BatchError RoomBatch RoomOtherBatch)
    as [WeightedBatch [WeightedOtherBatch BatchBound]].
  destruct (policy_transport_add _ _ _ _ _ _ WeightedPrior WeightedBatch RoomSum PriorBound BatchBound)
    as [Finite Difference].
  destruct (policy_add_relative _ _ WeightedOther WeightedOtherBatch RoomOtherSum)
    as [OtherFinite [_ OtherError]].
  split; [exact Finite|split; [exact OtherFinite|]].
  change (Rabs (fp32_word_real updated-cbh_update_sum other other_batch keep take)<=
    (Rabs (fp32_word_real keep)*prior_error+cbh_scale_pair_roundoff prior other keep)+
    (Rabs (fp32_word_real take)*batch_error+cbh_scale_pair_roundoff batch other_batch take)+
    fp32_u*Rabs (cbh_update_sum prior batch keep take)) in Difference.
  change (Rabs (fp32_word_real other_updated-cbh_update_sum other other_batch keep take)<=
    fp32_u*Rabs (cbh_update_sum other other_batch keep take)) in OtherError.
  pose proof (policy_abs_sub_triangle (fp32_word_real updated) (cbh_update_sum other other_batch keep take)
    (fp32_word_real other_updated)) as Combined.
  replace (cbh_update_sum other other_batch keep take-fp32_word_real other_updated) with
    (-(fp32_word_real other_updated-cbh_update_sum other other_batch keep take)) in Combined by ring.
  rewrite Rabs_Ropp in Combined.
  unfold cbh_running_pair_roundoff.
  lra.
Qed.

Fixpoint cbh_training_state keep take initial (batch:nat->Z) steps :=
  match steps with
  | O => initial
  | S n => cbn_running_update (cbh_training_state keep take initial batch n) (batch n) keep take
  end.

Fixpoint cbh_history_envelope gain initial (local:nat->R) steps :=
  match steps with
  | O => initial
  | S n => gain*cbh_history_envelope gain initial local n+local n
  end.

Theorem cbh_running_history_budget : forall keep take initial other (batch other_batch:nat->Z)
    initial_error (batch_error local_roundoff:nat->R) steps,
  let source := cbh_training_state keep take initial batch in
  let candidate := cbh_training_state keep take other other_batch in
  let gain := Rabs (fp32_word_real keep) in
  let update := fun n=>Rabs (fp32_word_real take)*batch_error n+local_roundoff n in
  policy_finite initial -> policy_finite other -> policy_finite keep -> policy_finite take ->
  Rabs (fp32_word_real initial-fp32_word_real other)<=initial_error ->
  (forall n,(n<steps)%nat ->
    policy_finite (batch n) /\ policy_finite (other_batch n) /\
    cbh_running_update_room (source n) (batch n) keep take /\
    cbh_running_update_room (candidate n) (other_batch n) keep take /\
    Rabs (fp32_word_real (batch n)-fp32_word_real (other_batch n))<=batch_error n /\
    cbh_running_pair_roundoff (source n) (candidate n) (batch n) (other_batch n) keep take<=local_roundoff n) ->
  policy_finite (source steps) /\ policy_finite (candidate steps) /\
  Rabs (fp32_word_real (source steps)-fp32_word_real (candidate steps)) <=
  cbh_history_envelope gain initial_error update steps.
Proof.
  intros keep take initial other batch other_batch initial_error batch_error local_roundoff steps
    source candidate gain update Initial Other Keep Take InitialError Ready.
  revert Ready; induction steps as [|steps IH]; intro Ready.
  - exact (conj Initial (conj Other InitialError)).
  - destruct (IH (fun n H=>Ready n ltac:(lia))) as [Source [Candidate Error]].
    destruct (Ready steps ltac:(lia)) as [Batch [OtherBatch [Room [OtherRoom [BatchError Local]]]]].
    destruct (cbh_running_update_pair _ _ _ _ keep take _ _ Source Candidate Batch OtherBatch Keep Take
      Room OtherRoom Error BatchError) as [Finite [OtherFinite Bound]].
    split; [exact Finite|split; [exact OtherFinite|]].
    change (Rabs (fp32_word_real (cbn_running_update (source steps) (batch steps) keep take) -
      fp32_word_real (cbn_running_update (candidate steps) (other_batch steps) keep take)) <=
      gain*cbh_history_envelope gain initial_error update steps+update steps).
    eapply Rle_trans; [exact Bound|].
    unfold gain,update; lra.
Qed.
