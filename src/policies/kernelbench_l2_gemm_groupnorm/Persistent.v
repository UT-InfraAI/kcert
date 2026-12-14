(** The retained shifted-moment tail preserves the staged FP32 fold and
    publication order for each contiguous group. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingConversions.
From Kcert.Spec.numerics Require Import PolicyBracket PolicyMoments PolicyOperations PolicySelection.

Definition retained_group_delta (input:nat->Z) column :=
  policy_subtract (input column) (input 0%nat).
Definition retained_group_square (input:nat->Z) column :=
  let delta:=retained_group_delta input column in policy_multiply delta delta.

Fixpoint retained_group_fold (input:nat->Z) width : Z*Z :=
  match width with
  | O=>(0%Z,0%Z)
  | S column=>let '(first,second):=retained_group_fold input column in
    (policy_add first (retained_group_delta input column),
     policy_add second (retained_group_square input column))
  end.

Theorem retained_group_fold_matches_staged : forall input width,
  retained_group_fold input width =
    (policy_fold_add 0%Z width (retained_group_delta input),
     policy_fold_add 0%Z width (retained_group_square input)).
Proof.
  intros input width. induction width as [|column IH];[reflexivity|].
  cbn [retained_group_fold policy_fold_add]. now rewrite IH.
Qed.

Definition retained_group_publish input count epsilon first second column :=
  let m1:=policy_divide first count in
  let raw:=policy_subtract (policy_divide second count) (policy_multiply m1 m1) in
  let variance:=if policy_compare FloatOrderedLessEqual raw 0%Z then 0%Z else raw in
  let denominator:=policy_sqrt (policy_add variance epsilon) in
  let mean:=policy_add (input 0%nat) m1 in
  policy_divide (policy_subtract (input column) mean) denominator.

Definition retained_group_output width count epsilon (pre:nat->Z) (post:nat->Z->Z) column :=
  let '(first,second):=retained_group_fold pre width in
  post column (retained_group_publish pre count epsilon first second column).

Theorem retained_group_output_matches_staged : forall width count epsilon pre post column,
  let first:=policy_fold_add 0%Z width (retained_group_delta pre) in
  let second:=policy_fold_add 0%Z width (retained_group_square pre) in
  retained_group_output width count epsilon pre post column =
    post column (retained_group_publish pre count epsilon first second column).
Proof. intros. unfold retained_group_output. now rewrite retained_group_fold_matches_staged. Qed.

Theorem retained_group_complete_rows : forall capacity columns groups width active group column,
  (columns=groups*width)%nat -> (active<=capacity)%nat ->
  (group<active*groups)%nat -> (column<width)%nat ->
  (group*width+column<active*columns /\ group*width+column<capacity*columns)%nat.
Proof.
  intros capacity columns groups width active group column Columns Active Group Column.
  assert (Prefix:(S group*width<=active*columns)%nat).
  { rewrite Columns,Nat.mul_assoc. apply Nat.mul_le_mono_r;lia. }
  assert (Capacity:(active*columns<=capacity*columns)%nat) by now apply Nat.mul_le_mono_r.
  cbn [Nat.mul] in Prefix. lia.
Qed.

Theorem retained_group_unique_word : forall width group column group' column',
  (column<width)%nat -> (column'<width)%nat ->
  (group*width+column=group'*width+column')%nat -> group=group' /\ column=column'.
Proof.
  intros width group column group' column' Column Column' Address.
  assert (Positive:width<>0%nat) by lia.
  assert (Group:group=group').
  { rewrite (Nat.add_comm (group*width) column),
      (Nat.add_comm (group'*width) column') in Address.
    pose proof (f_equal (fun offset=>Nat.div offset width) Address) as Quotients.
    cbn beta in Quotients. rewrite !Nat.div_add in Quotients by exact Positive.
    rewrite (Nat.div_small column width Column),(Nat.div_small column' width Column') in Quotients.
    lia. }
  subst group';split;lia.
Qed.
