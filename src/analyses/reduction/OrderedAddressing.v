(** Native prefix reads stay inside the source-derived published workspace. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup.
Import ListNotations.
Open Scope nat_scope.
Fixpoint ordered_tree_addressesb groups tree:=match tree with
 |OrderedWordLeaf row lane=>Nat.ltb row groups&&Nat.ltb lane 32&&Nat.ltb(lane*groups+row)(32*groups)
 |OrderedWordNode first second=>ordered_tree_addressesb groups first&&ordered_tree_addressesb groups second end.
Definition ordered_prefix_addresses_check:=forallb(fun layout=>forallb(fun physical=>
 ordered_tree_addressesb(ordered_output_groups layout)(ordered_native_tree layout 0 physical))subgroup_members)ordered_layouts.
Lemma ordered_prefix_addresses_checked:ordered_prefix_addresses_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordered_native_prefix_addresses : forall layout physical,
 In layout ordered_layouts ->physical<32 ->
 ordered_tree_addressesb(ordered_output_groups layout)(ordered_native_tree layout 0 physical)=true.
Proof.
 intros layout physical Layout Lane;pose proof ordered_prefix_addresses_checked as Checked.
 unfold ordered_prefix_addresses_check in Checked;apply forallb_forall with(x:=layout)in Checked;[|exact Layout].
 apply forallb_forall with(x:=physical)in Checked;[exact Checked|unfold subgroup_members;apply in_seq;lia].
Qed.
Inductive ordered_tree_contains row lane:ordered_word_tree->Prop:=
 |OrderedContainsLeaf:ordered_tree_contains row lane(OrderedWordLeaf row lane)
 |OrderedContainsFirst:forall first second,ordered_tree_contains row lane first ->ordered_tree_contains row lane(OrderedWordNode first second)
 |OrderedContainsSecond:forall first second,ordered_tree_contains row lane second ->ordered_tree_contains row lane(OrderedWordNode first second).
Theorem ordered_checked_address_bound : forall tree groups row lane,
 ordered_tree_addressesb groups tree=true ->ordered_tree_contains row lane tree ->
 row<groups /\lane<32 /\lane*groups+row<32*groups.
Proof.
 intros tree groups row lane Checked Contains;induction Contains;cbn[ordered_tree_addressesb]in Checked.
 - repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[Row Lane]Address].
   apply Nat.ltb_lt in Row,Lane,Address;auto.
 - apply Bool.andb_true_iff in Checked as[First _];apply IHContains;exact First.
 - apply Bool.andb_true_iff in Checked as[_ Second];apply IHContains;exact Second.
Qed.
Theorem ordered_native_read_in_bounds : forall layout physical row lane,
 In layout ordered_layouts ->physical<32 ->ordered_tree_contains row lane(ordered_native_tree layout 0 physical) ->
 row<ordered_output_groups layout /\lane<32 /\lane*ordered_output_groups layout+row<32*ordered_output_groups layout.
Proof. intros;eapply ordered_checked_address_bound;[eapply ordered_native_prefix_addresses;eassumption|eassumption]. Qed.
Print Assumptions ordered_native_read_in_bounds.

(** Every leaf a warp-zero lane reads in a wide join names a source tree lane
    below 64 of its own tree group. *)
Fixpoint ordered_wide_tree_addressesb groups tree:=match tree with
 |OrderedWordLeaf row lane=>Nat.ltb row groups&&Nat.ltb lane 64
 |OrderedWordNode first second=>ordered_wide_tree_addressesb groups first&&ordered_wide_tree_addressesb groups second end.
Definition ordered_wide_prefix_addresses_check:=forallb(fun layout=>forallb(fun physical=>
 ordered_wide_tree_addressesb(ordered_output_groups layout)(ordered_wide_native_tree layout 0 physical))subgroup_members)ordered_wide_layouts.
Lemma ordered_wide_prefix_addresses_checked:ordered_wide_prefix_addresses_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordered_wide_checked_lane_bound : forall tree groups row lane,
 ordered_wide_tree_addressesb groups tree=true ->ordered_tree_contains row lane tree ->row<groups /\lane<64.
Proof.
 intros tree groups row lane Checked Contains;induction Contains;cbn[ordered_wide_tree_addressesb]in Checked.
 - apply Bool.andb_true_iff in Checked as[Row Bound];apply Nat.ltb_lt in Row,Bound;auto.
 - apply Bool.andb_true_iff in Checked as[First _];apply IHContains;exact First.
 - apply Bool.andb_true_iff in Checked as[_ Second];apply IHContains;exact Second.
Qed.
Theorem ordered_wide_native_read_lanes : forall layout physical row lane,
 In layout ordered_wide_layouts ->physical<32 ->ordered_tree_contains row lane(ordered_wide_native_tree layout 0 physical) ->
 row<ordered_output_groups layout /\lane<64.
Proof.
 intros layout physical row lane Layout Lane Contains;pose proof ordered_wide_prefix_addresses_checked as Checked.
 unfold ordered_wide_prefix_addresses_check in Checked;apply forallb_forall with(x:=layout)in Checked;[|exact Layout].
 apply forallb_forall with(x:=physical)in Checked;[|unfold subgroup_members;apply in_seq;lia].
 exact(ordered_wide_checked_lane_bound _ _ _ _ Checked Contains).
Qed.
Print Assumptions ordered_wide_native_read_lanes.
