(** The sixteen-lane tree of the strict FP32 route. Leaf error budgets
    use the same Swish, centered-square and affine operations as the
    four-lane WGMMA epilogue. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Sorting.Permutation ZArith.ZArith Reals.Reals Lia Lra.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicySums PolicyOperations.
From Kcert.Analyses.numerics Require Import WgmmaRnaGroupNormArithmetic.
Import ListNotations.
Open Scope R_scope.

Definition hvg_pair_column lane pair word := (4*lane+2*pair+word)%nat.
Definition hvg_lane_pair_tree lane := WgrnJoin (WgrnPair lane 0) (WgrnPair lane 1).
Fixpoint hvg_butterfly_tree depth lane :=
  match depth with
  | O=>hvg_lane_pair_tree lane
  | S prev=>WgrnJoin (hvg_butterfly_tree prev lane)
      (hvg_butterfly_tree prev (Nat.lxor lane (2^(3-prev))%nat)) end.
Fixpoint hvg_butterfly_lanes depth lane :=
  match depth with
  | O=>[lane]
  | S prev=>hvg_butterfly_lanes prev lane++
      hvg_butterfly_lanes prev (Nat.lxor lane (2^(3-prev))%nat) end.

Lemma hvg_butterfly_length : forall depth lane,
  length (hvg_butterfly_lanes depth lane)=(2^depth)%nat.
Proof. induction depth;intros;cbn;[reflexivity|rewrite length_app,!IHdepth;lia]. Qed.
Lemma hvg_butterfly_members : forall lane,(lane<16)%nat ->
  Permutation (hvg_butterfly_lanes 4 lane) (seq 0 16).
Proof.
  intros lane L.
  assert (Test:forallb (fun l=>forallb (fun k=>existsb (Nat.eqb k) (hvg_butterfly_lanes 4 l))
    (seq 0 16)) (seq 0 16)=true) by (vm_compute;reflexivity).
  rewrite forallb_forall in Test.
  specialize (Test lane ltac:(apply in_seq;lia)).
  symmetry;apply NoDup_Permutation_bis;[apply seq_NoDup|rewrite length_seq,hvg_butterfly_length;reflexivity|].
  intros k K;apply (proj1 (forallb_forall _ _) Test) in K.
  apply existsb_exists in K as [x [Member Eq]].
  apply Nat.eqb_eq in Eq;now subst.
Qed.

Definition hvg_real_pair (values:nat->R) lane pair :=
  values (hvg_pair_column lane pair 0)+values (hvg_pair_column lane pair 1).
Lemma hvg_group_exact_real_sum : forall values lane,
  (lane<16)%nat ->
  wgrn_reduction_real (hvg_real_pair values) (hvg_butterfly_tree 4 lane)=policy_sum 64 values.
Proof.
  intros values lane L.
  set (f:=fun l=>hvg_real_pair values l 0+hvg_real_pair values l 1).
  assert (Append:forall a b,fold_right (fun l v=>f l+v) 0 (a++b)=
      fold_right (fun l v=>f l+v) 0 a+fold_right (fun l v=>f l+v) 0 b).
  { induction a as [|i a IH];intros b;cbn [app fold_right];[ring|rewrite IH;ring]. }
  assert (Real:forall depth l,wgrn_reduction_real (hvg_real_pair values) (hvg_butterfly_tree depth l)=
      fold_right (fun j v=>f j+v) 0 (hvg_butterfly_lanes depth l)).
  { induction depth as [|depth IH];intros.
    - cbn [hvg_butterfly_tree hvg_lane_pair_tree wgrn_reduction_real hvg_butterfly_lanes fold_right];unfold f;ring.
    - cbn [hvg_butterfly_tree wgrn_reduction_real hvg_butterfly_lanes];rewrite Append,!IH;reflexivity. }
  assert (Permute:forall a b,Permutation a b ->
    fold_right (fun j v=>f j+v) 0 a=fold_right (fun j v=>f j+v) 0 b).
  { intros a b P;induction P;cbn [fold_right];[reflexivity|now rewrite IHP|ring|etransitivity;eassumption]. }
  assert (FromSeq:forall n,fold_right (fun j v=>f j+v) 0 (seq 0 n)=policy_sum n f).
  { induction n as [|n IH];[reflexivity|].
    rewrite seq_S,Append,IH;cbn [fold_right policy_sum];rewrite Nat.add_0_l;ring. }
  rewrite Real,(Permute _ _ (hvg_butterfly_members lane L)),FromSeq.
  change 64%nat with (16*4)%nat;rewrite policy_sum_split.
  apply policy_sum_ext;intros l _.
  unfold f,hvg_real_pair,hvg_pair_column;cbn [policy_sum].
  replace (l*4+0)%nat with (4*l+2*0+0)%nat by lia.
  replace (l*4+1)%nat with (4*l+2*0+1)%nat by lia.
  replace (l*4+2)%nat with (4*l+2*1+0)%nat by lia.
  replace (l*4+3)%nat with (4*l+2*1+1)%nat by lia;ring.
Qed.

Theorem hvg_group_reduction_error : forall words ideal errors lane,
  (lane<16)%nat ->
  let tree:=hvg_butterfly_tree 4 lane in
  wgrn_reduction_room words tree ->
  (forall l p,Rabs (fp32_word_real (words l p)-hvg_real_pair ideal l p)<=errors l p) ->
  policy_finite (wgrn_reduction_word words tree) /\
  Rabs (fp32_word_real (wgrn_reduction_word words tree)-policy_sum 64 ideal)<=
    wgrn_reduction_budget words errors tree.
Proof.
  intros words ideal errors lane L tree Room Leaves.
  destruct (wgrn_reduction_error words (hvg_real_pair ideal) errors tree Room Leaves) as [F E].
  rewrite <-hvg_group_exact_real_sum with (lane:=lane) by exact L;auto.
Qed.
