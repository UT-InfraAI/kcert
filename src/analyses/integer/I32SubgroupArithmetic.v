(** Exact modular values of the full-warp XOR shuffle tree. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import I32Subgroup.
Import ListNotations.
Open Scope Z_scope.
Lemma subgroup_fold_sum:forall terms initial,
 subgroup_i32_fold terms initial=(initial+fold_right Z.add 0 terms) mod subgroup_i32_modulus.
Proof.
 induction terms;intros;cbn;[rewrite Z.add_0_r;reflexivity|].
 rewrite IHterms;unfold subgroup_i32_add,subgroup_i32_modulus;rewrite Z.add_mod_idemp_l by lia;f_equal;lia.
Qed.
Lemma subgroup_fold_range:forall terms initial,0<=subgroup_i32_fold terms initial<subgroup_i32_modulus.
Proof. intros;rewrite subgroup_fold_sum;apply Z.mod_pos_bound;unfold subgroup_i32_modulus;lia. Qed.
Lemma subgroup_fold_canonical:forall terms initial,
 subgroup_i32_fold terms initial mod subgroup_i32_modulus=subgroup_i32_fold terms initial.
Proof. intros;apply Z.mod_small;apply subgroup_fold_range. Qed.
Lemma subgroup_sum_append:forall first second,
 fold_right Z.add 0(first++second)=fold_right Z.add 0 first+fold_right Z.add 0 second.
Proof. induction first;intros;cbn;[lia|rewrite IHfirst;lia]. Qed.
Lemma subgroup_add_folds:forall first second,
 subgroup_i32_add(subgroup_i32_fold first 0)(subgroup_i32_fold second 0)=subgroup_i32_fold(first++second)0.
Proof.
 intros;rewrite !subgroup_fold_sum,subgroup_sum_append;unfold subgroup_i32_add.
 rewrite !Z.add_0_l,<-Z.add_mod by (unfold subgroup_i32_modulus;lia);reflexivity.
Qed.
Lemma subgroup_fold_snoc:forall terms term,
 subgroup_i32_fold(terms++[term])0=subgroup_i32_add(subgroup_i32_fold terms 0)term.
Proof.
 intros;rewrite !subgroup_fold_sum,subgroup_sum_append;cbn [fold_right].
 unfold subgroup_i32_add;rewrite !Z.add_0_l,Z.add_0_r,Z.add_mod_idemp_l by(unfold subgroup_i32_modulus;lia);reflexivity.
Qed.
Lemma subgroup_fold_permutation:forall first second initial,
 Permutation first second ->subgroup_i32_fold first initial=subgroup_i32_fold second initial.
Proof.
 intros first second initial Perm;rewrite !subgroup_fold_sum;f_equal;f_equal.
 induction Perm;cbn;lia.
Qed.
Lemma subgroup_values_labels:forall stage partials lane,
 subgroup_values partials stage lane=subgroup_i32_fold(map partials(subgroup_labels stage lane))0.
Proof.
 induction stage;intros;cbn [subgroup_values subgroup_labels map].
 - change(partials lane mod subgroup_i32_modulus=(partials lane mod subgroup_i32_modulus)mod subgroup_i32_modulus).
   rewrite Z.mod_mod by (unfold subgroup_i32_modulus;lia);reflexivity.
 -
 rewrite !IHstage,map_app,subgroup_add_folds;reflexivity.
Qed.
Lemma subgroup_root_labels_complete:Permutation(subgroup_labels 5 0)(seq 0 32).
Proof.
 apply NoDup_Permutation.
 - vm_compute;repeat constructor;simpl;intuition discriminate.
 - apply seq_NoDup.
 - intros index;change(In index [0%nat;16%nat;8%nat;24%nat;4%nat;20%nat;12%nat;28%nat;2%nat;18%nat;10%nat;26%nat;6%nat;22%nat;14%nat;30%nat;1%nat;17%nat;9%nat;25%nat;5%nat;21%nat;13%nat;29%nat;3%nat;19%nat;11%nat;27%nat;7%nat;23%nat;15%nat;31%nat] <->In index(seq 0 32)).
   rewrite in_seq;cbn [In];lia.
Qed.
Theorem subgroup_tree_exact:forall partials,
 subgroup_values partials 5 0=subgroup_i32_fold(map partials subgroup_members)0.
Proof.
 intros;rewrite subgroup_values_labels;apply subgroup_fold_permutation;apply Permutation_map;apply subgroup_root_labels_complete.
Qed.

