(** The real softmax denominator is invariant under the virtual packet
    order. Only the real sum is permuted. The FP32 sum has the endpoint
    defined in PhaseTailFold. *)
From Stdlib Require Import Reals.Reals Lists.List Sorting.Permutation Lia Lra.
From Kcert.Spec.numerics Require Import PolicySums PolicySoftmax.
From Kcert.Analyses.numerics Require Import PhaseTailLayout PhaseTailFold.
Open Scope nat_scope.

Definition pt_order s lanes := pt_packet_term 8 lanes (pt_logical s).
Definition pt_inverse s lanes i :=
  let u:=pt_local_of s i in
  (u/lanes)*(8*lanes) + (pt_plane_of s i*lanes + u mod lanes).

Lemma pt_double_volume : forall s, pt_volume (pt_double s)=8*pt_volume s.
Proof. intros [d h w]. unfold pt_volume,pt_double,pt_pair; cbn; ring. Qed.

Theorem pt_inverse_site : forall s lanes steps i,
  pt_volume s=steps*lanes -> i<pt_volume (pt_double s) ->
  pt_inverse s lanes i<(8*lanes)*steps /\ pt_order s lanes (pt_inverse s lanes i)=i.
Proof.
  intros s lanes steps i Shape I.
  destruct (pt_logical_to_phase s i I) as [P [U Back]].
  set (p:=pt_plane_of s i) in *. set (u:=pt_local_of s i) in *.
  rewrite Shape in U. assert (L:0<lanes) by nia.
  pose proof (Nat.mod_upper_bound u lanes ltac:(lia)) as R.
  assert (Slot:p*lanes+u mod lanes<8*lanes) by (apply pt_digit_bound;assumption).
  assert (K:u/lanes<steps) by (apply Nat.Div0.div_lt_upper_bound;nia).
  unfold pt_order,pt_packet_term,pt_inverse; fold u p.
  split.
  - rewrite (Nat.mul_comm (8*lanes) steps). apply pt_digit_bound; assumption.
  - destruct (pt_divmod (u/lanes) (8*lanes) _ Slot) as [Q M].
    destruct (pt_divmod p lanes (u mod lanes) R) as [Phase Lane].
    rewrite Q,M,Phase,Lane. rewrite (Nat.mul_comm (u/lanes)), <-Nat.div_mod_eq. exact Back.
Qed.

Lemma pt_order_perm : forall s lanes steps, pt_volume s=steps*lanes ->
  let n:=pt_volume (pt_double s) in
  Permutation (map (pt_order s lanes) (seq 0 n)) (seq 0 n).
Proof.
  intros s lanes steps Shape n. symmetry. apply NoDup_Permutation_bis.
  - apply seq_NoDup.
  - rewrite length_map. lia.
  - intros i I. apply in_seq in I. apply in_map_iff.
    exists (pt_inverse s lanes i).
    destruct (pt_inverse_site s lanes steps i Shape (proj2 I)) as [B Back].
    split; [exact Back|]. apply in_seq. unfold n. rewrite pt_double_volume,Shape. nia.
Qed.

Lemma pt_order_bound : forall s lanes steps i, pt_volume s=steps*lanes ->
  i<pt_volume (pt_double s) -> pt_order s lanes i<pt_volume (pt_double s).
Proof.
  intros s lanes steps i Shape I. set (n:=pt_volume (pt_double s)) in *.
  assert (InOrder:In (pt_order s lanes i) (map (pt_order s lanes) (seq 0 n))).
  { apply in_map, in_seq. lia. }
  apply (Permutation_in _ (pt_order_perm _ _ _ Shape)) in InOrder.
  apply in_seq in InOrder. lia.
Qed.

Lemma pt_order_real_sum : forall s lanes steps f, pt_volume s=steps*lanes ->
  let n:=pt_volume (pt_double s) in
  policy_sum n (fun i=>f (pt_order s lanes i))=policy_sum n f.
Proof.
  intros s lanes steps f Shape n.
  assert (Sum:forall m g, policy_sum m g=fold_right Rplus 0%R (map g (seq 0 m))).
  { intros m g. induction m as [|m IH]; [reflexivity|].
    rewrite seq_S,map_app,fold_right_app. cbn [policy_sum map fold_right].
    rewrite Nat.add_0_l, IH.
    generalize (map g (seq 0 m)). induction l; cbn; lra. }
  rewrite !Sum, <-map_map. pose proof (Permutation_map f (pt_order_perm s lanes steps Shape)) as Perm.
  fold n in Perm. induction Perm; cbn; lra.
Qed.

Theorem pt_order_softmax : forall s lanes steps logits i, pt_volume s=steps*lanes ->
  let n:=pt_volume (pt_double s) in
  policy_softmax n (fun j=>logits (pt_order s lanes j)) i =
  policy_softmax n logits (pt_order s lanes i).
Proof.
  intros s lanes steps logits i Shape n. unfold n,policy_softmax,policy_exp_sum.
  rewrite (pt_order_real_sum s lanes steps (fun j=>exp (logits j)) Shape). reflexivity.
Qed.
