(** Exact structural tree equality covers every binary operation, including
    noncommutative operations and bit-exact floating additions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup.
Import ListNotations.
Lemma ordered_word_tree_eqb_exact:forall a b,ordered_word_tree_eqb a b=true <-> a=b.
Proof. intros;unfold ordered_word_tree_eqb;destruct(ordered_word_tree_eq_dec a b);split;congruence. Qed.
Lemma ordered_trees_checked:ordered_trees_check=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ordered_rows_checked:ordered_rows_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordered_native_leader_tree : forall layout row,
 In layout ordered_layouts -> row<ordered_output_groups layout ->
 ordered_native_tree layout (ordered_shuffle_levels layout) row=ordered_source_tree 5 row 0.
Proof.
 intros layout row Layout Row;pose proof ordered_trees_checked as Checked.
 unfold ordered_trees_check in Checked.
 apply forallb_forall with(x:=layout)in Checked;[|exact Layout].
 apply forallb_forall with(x:=row)in Checked;[apply ordered_word_tree_eqb_exact;exact Checked|].
 apply in_seq;lia.
Qed.
Theorem ordered_native_preserves_every_operation : forall A (operation:A->A->A) input layout row,
 In layout ordered_layouts -> row<ordered_output_groups layout ->
 ordered_word_tree_eval operation input (ordered_native_tree layout (ordered_shuffle_levels layout) row)=
 ordered_word_tree_eval operation input (ordered_source_tree 5 row 0).
Proof. intros;rewrite ordered_native_leader_tree by assumption;reflexivity. Qed.
Theorem ordered_exchange_keeps_output_row : forall layout stage physical,
 In layout ordered_layouts -> stage<ordered_shuffle_levels layout -> physical<32 ->
 subgroup_peer stage physical mod ordered_output_groups layout=physical mod ordered_output_groups layout.
Proof.
 intros layout stage physical Layout Stage Physical;pose proof ordered_rows_checked as Checked.
 unfold ordered_rows_check in Checked.
 apply forallb_forall with(x:=layout)in Checked;[|exact Layout].
 apply forallb_forall with(x:=stage)in Checked;[|apply in_seq;lia].
 apply forallb_forall with(x:=physical)in Checked;[apply Nat.eqb_eq;exact Checked|].
 unfold subgroup_members;apply in_seq;lia.
Qed.
Print Assumptions ordered_native_preserves_every_operation.

(** Wide 64-word joins: the same structural equality and row preservation. *)
Lemma ordered_wide_trees_checked:ordered_wide_trees_check=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ordered_wide_rows_checked:ordered_wide_rows_check=true.
Proof. vm_compute;reflexivity. Qed.
Theorem ordered_wide_native_leader_tree : forall layout row,
 In layout ordered_wide_layouts -> row<ordered_output_groups layout ->
 ordered_wide_native_tree layout (ordered_shuffle_levels layout) row=ordered_wide_source_tree 6 row 0.
Proof.
 intros layout row Layout Row;pose proof ordered_wide_trees_checked as Checked.
 unfold ordered_wide_trees_check in Checked.
 apply forallb_forall with(x:=layout)in Checked;[|exact Layout].
 apply forallb_forall with(x:=row)in Checked;[apply ordered_word_tree_eqb_exact;exact Checked|].
 apply in_seq;lia.
Qed.
Theorem ordered_wide_native_preserves_every_operation : forall A (operation:A->A->A) input layout row,
 In layout ordered_wide_layouts -> row<ordered_output_groups layout ->
 ordered_word_tree_eval operation input (ordered_wide_native_tree layout (ordered_shuffle_levels layout) row)=
 ordered_word_tree_eval operation input (ordered_wide_source_tree 6 row 0).
Proof. intros;rewrite ordered_wide_native_leader_tree by assumption;reflexivity. Qed.
Theorem ordered_wide_exchange_keeps_output_row : forall layout stage physical,
 In layout ordered_wide_layouts -> stage<ordered_shuffle_levels layout -> physical<32 ->
 subgroup_peer stage physical mod ordered_output_groups layout=physical mod ordered_output_groups layout.
Proof.
 intros layout stage physical Layout Stage Physical;pose proof ordered_wide_rows_checked as Checked.
 unfold ordered_wide_rows_check in Checked.
 apply forallb_forall with(x:=layout)in Checked;[|exact Layout].
 apply forallb_forall with(x:=stage)in Checked;[|apply in_seq;lia].
 apply forallb_forall with(x:=physical)in Checked;[apply Nat.eqb_eq;exact Checked|].
 unfold subgroup_members;apply in_seq;lia.
Qed.
Print Assumptions ordered_wide_native_preserves_every_operation.
Print Assumptions ordered_wide_exchange_keeps_output_row.
