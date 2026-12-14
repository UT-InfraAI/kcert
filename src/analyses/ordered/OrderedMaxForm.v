(** * Recognize the exact first-tie, last-NaN ordered maximum suffix. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR FloatingOps FloatingCompute FloatingConversions.
From Kcert.Analyses Require Import execution.StructuredEquality ordered.OrderedMaxRuntime.
Import ListNotations.

Record max_tail := {max_acc:nat;max_x:nat;max_aord:nat;max_keep:nat;
  max_picked:nat;max_retain:nat;max_xord:nat;max_next:nat}.
Definition max_common tail := [
  FloatingInstruction (max_aord tail) (FloatCompare Binary32 FloatOrderedLessEqual) [max_acc tail;max_acc tail];
  FloatingInstruction (max_keep tail) (FloatCompare Binary32 FloatOrderedLessEqual) [max_x tail;max_acc tail]].
Definition max_source_last tail := [
  FloatingInstruction (max_picked tail) (FloatSelect Binary32) [max_keep tail;max_acc tail;max_x tail];
  FloatingInstruction (max_retain tail) (FloatSelect Binary32) [max_aord tail;max_picked tail;max_acc tail];
  FloatingInstruction (max_xord tail) (FloatCompare Binary32 FloatOrderedLessEqual) [max_x tail;max_x tail];
  FloatingInstruction (max_next tail) (FloatSelect Binary32) [max_xord tail;max_retain tail;max_x tail]].
Definition max_compact_last tail := [
  FloatingInstruction (max_picked tail) (FloatCompare Binary32 FloatOrderedGreater) [max_x tail;max_acc tail];
  FloatingInstruction (max_retain tail) (FloatCompare Binary32 FloatUnordered) [max_x tail;max_x tail];
  ScalarInstruction (max_xord tail) max_choose_operation [max_retain tail;max_retain tail;max_picked tail];
  FloatingInstruction (max_next tail) (FloatSelect Binary32) [max_xord tail;max_x tail;max_acc tail]].
Definition max_end tail := RegionEnd YieldExit [max_next tail].
Definition max_source_tail tail := fold_right RegionDo (max_end tail) (max_common tail++max_source_last tail).
Definition max_compact_tail tail := fold_right RegionDo (max_end tail) (max_common tail++max_compact_last tail).
Definition max_outputs tail := [max_aord tail;max_keep tail;max_picked tail;max_retain tail;max_xord tail;max_next tail].
Fixpoint max_unique_ids ids := match ids with []=>true | id::rest=>
  negb (existsb (Nat.eqb id) rest) && max_unique_ids rest end.
Lemma max_unique_ids_spec : forall ids,max_unique_ids ids=true <-> NoDup ids.
Proof.
  induction ids as [|id rest IH];cbn;[split;constructor|].
  rewrite Bool.andb_true_iff,Bool.negb_true_iff,IH.
  assert (E:existsb (Nat.eqb id) rest=false <-> ~In id rest).
  { rewrite <-Bool.not_true_iff_false,existsb_exists;split.
    - intros H Hin;apply H;exists id;split;[exact Hin|apply Nat.eqb_refl].
    - intros H [other [Hin He]];apply Nat.eqb_eq in He;subst;contradiction. }
  rewrite E;split;[intros [H N];constructor;assumption|intros H;inversion H;auto].
Qed.

Definition max_separatedb tail := forallb (fun id=>negb (existsb (Nat.eqb id) [max_acc tail;max_x tail])) (max_outputs tail).
Definition max_tail_check tail := max_unique_ids (max_outputs tail) && max_separatedb tail.
Lemma max_tail_check_spec : forall tail,max_tail_check tail=true ->
  NoDup (max_outputs tail) /\ forall result input,In result (max_outputs tail) ->
    In input [max_acc tail;max_x tail] -> result<>input.
Proof.
  intros tail H;apply Bool.andb_true_iff in H as [Unique Separate];split.
  - apply max_unique_ids_spec;exact Unique.
  - intros result input Hr Hi Equal;subst input;unfold max_separatedb in Separate.
    apply forallb_forall with (x:=result) in Separate;[|exact Hr].
    apply Bool.negb_true_iff in Separate.
    assert (E:existsb (Nat.eqb result) [max_acc tail;max_x tail]=true).
    { apply existsb_exists;exists result;split;[exact Hi|apply Nat.eqb_refl]. }
    congruence.
Qed.

Definition max_ordered_pairs tail := [
  (max_aord tail,max_keep tail);(max_aord tail,max_picked tail);(max_aord tail,max_retain tail);
  (max_aord tail,max_xord tail);(max_aord tail,max_next tail);
  (max_keep tail,max_picked tail);(max_keep tail,max_retain tail);(max_keep tail,max_xord tail);(max_keep tail,max_next tail);
  (max_picked tail,max_retain tail);(max_picked tail,max_xord tail);(max_picked tail,max_next tail);
  (max_retain tail,max_xord tail);(max_retain tail,max_next tail);(max_xord tail,max_next tail)].
Lemma max_pair_distinct : forall tail left right,max_tail_check tail=true ->
  In (left,right) (max_ordered_pairs tail) -> left<>right.
Proof.
  intros tail left right Check Pair;destruct (max_tail_check_spec _ Check) as [Unique _].
  unfold max_outputs in Unique;repeat match goal with H:NoDup (_::_) |- _=>inversion H;clear H;subst end.
  unfold max_ordered_pairs in Pair;cbn in Pair.
  repeat destruct Pair as [Pair|Pair];try contradiction;inversion Pair;subst;cbn in *;intuition.
Qed.

Definition parse_max_tail acc body := match body with
  | RegionDo (FloatingInstruction aord _ _)
    (RegionDo (FloatingInstruction keep _ [x;_])
    (RegionDo (FloatingInstruction picked _ _)
    (RegionDo (FloatingInstruction retain _ _)
    (RegionDo (FloatingInstruction xord _ _)
    (RegionDo (FloatingInstruction next _ _) (RegionEnd _ _))))))=>
      Some {|max_acc:=acc;max_x:=x;max_aord:=aord;max_keep:=keep;max_picked:=picked;
        max_retain:=retain;max_xord:=xord;max_next:=next|}
  | _=>None end.
Definition describe_max_tail acc body := match parse_max_tail acc body with
  | Some tail=>if structured_region_equalb body (max_source_tail tail) && max_tail_check tail
      then Some tail else None | None=>None end.
Theorem describe_max_tail_checked : forall acc body tail,describe_max_tail acc body=Some tail ->
  body=max_source_tail tail /\ max_tail_check tail=true /\ max_acc tail=acc.
Proof.
  intros acc body tail H;unfold describe_max_tail in H.
  destruct (parse_max_tail acc body) as [candidate|] eqn:Parse;[|discriminate].
  destruct (structured_region_equalb body (max_source_tail candidate) && max_tail_check candidate) eqn:Check;[|discriminate].
  inversion H;subst;apply Bool.andb_true_iff in Check as [Body Tail].
  split;[apply structured_region_equalb_spec;exact Body|];split;[exact Tail|].
  unfold parse_max_tail in Parse;repeat match type of Parse with context [match ?x with _=>_ end]=>destruct x end;
    try discriminate;inversion Parse;reflexivity.
Qed.
Record max_form := {max_prefix:list structured_instruction;max_suffix:max_tail}.
Definition max_source_form form := fold_right RegionDo (max_source_tail (max_suffix form)) (max_prefix form).
Definition max_compact_form form := fold_right RegionDo (max_compact_tail (max_suffix form)) (max_prefix form).
Fixpoint describe_max_body acc body := match describe_max_tail acc body with
  | Some tail=>Some {|max_prefix:=[];max_suffix:=tail|}
  | None=>match body with RegionDo instruction following=>match describe_max_body acc following with
      | Some form=>Some {|max_prefix:=instruction::max_prefix form;max_suffix:=max_suffix form|}
      | None=>None end | _=>None end end.
Theorem describe_max_body_checked : forall body acc form,describe_max_body acc body=Some form ->
  body=max_source_form form /\ max_tail_check (max_suffix form)=true /\ max_acc (max_suffix form)=acc.
Proof.
  induction body as [kind ids|instruction following IH];intros acc form H;
    cbn [describe_max_body] in H;destruct (describe_max_tail acc _) as [tail|] eqn:Tail.
  all:try (inversion H;subst;destruct (describe_max_tail_checked _ _ _ Tail) as [Body [Check Carry]];
    cbn [max_source_form max_prefix max_suffix fold_right];auto).
  destruct (describe_max_body acc following) as [rest|] eqn:Rest;[|discriminate].
  inversion H;subst;destruct (IH _ _ Rest) as [Body [Check Carry]].
  cbn [max_source_form max_prefix max_suffix fold_right];unfold max_source_form in Body;rewrite Body;auto.
Qed.
