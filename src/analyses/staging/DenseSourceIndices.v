(** * Dense matrix index roles checked against source-derived affine facts.
    A and B use different pairs of logical axes. This reuses the two-axis
    provenance law without treating arbitrary inner-K values as constants. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import memory.IndexProvenance mapping.RectangularAccessPlan.
Open Scope Z_scope.
Record dense_source_indices := {
 dense_a_index:nat;dense_b_index:nat;dense_c_index:nat;
 dense_k_pitch:Z;dense_n_pitch:Z
}.
Definition dense_affine_index_check facts id pitch:=match affine_lookup facts id with
 |Some expression=>affine_index_eqb expression(row_major_affine pitch)|None=>false end.
Definition dense_source_indices_check a_facts b_facts c_facts indices:=
 (0<?dense_k_pitch indices)&&(0<?dense_n_pitch indices)&&
 dense_affine_index_check a_facts(dense_a_index indices)(dense_k_pitch indices)&&
 dense_affine_index_check b_facts(dense_b_index indices)(dense_n_pitch indices)&&
 dense_affine_index_check c_facts(dense_c_index indices)(dense_n_pitch indices).
Lemma dense_affine_index_check_sound : forall facts id pitch,
 dense_affine_index_check facts id pitch=true->affine_lookup facts id=Some(row_major_affine pitch).
Proof.
 intros facts id pitch Checked;unfold dense_affine_index_check in Checked.
 destruct(affine_lookup facts id)as[expression|]eqn:Expression;[|discriminate].
 apply affine_index_eqb_sound in Checked;subst;reflexivity.
Qed.
Lemma dense_affine_index_binding : forall iw facts id pitch row column env,
 dense_affine_index_check facts id pitch=true->affine_environment_models iw row column facts env->
 env id=Some(ScalarBinding(make_bits iw Index(row*pitch+column))).
Proof.
 intros iw facts id pitch row column env Checked Models.
 pose proof(dense_affine_index_check_sound _ _ _ Checked)as Lookup.
 pose proof(Models _ _(affine_lookup_member _ _ _ Lookup))as Value.
 rewrite row_major_affine_value in Value;exact Value.
Qed.
Theorem dense_source_indices_bindings : forall iw a_facts b_facts c_facts indices row column inner a_env b_env c_env,
 dense_source_indices_check a_facts b_facts c_facts indices=true->
 affine_environment_models iw row inner a_facts a_env->
 affine_environment_models iw inner column b_facts b_env->
 affine_environment_models iw row column c_facts c_env->
 a_env(dense_a_index indices)=Some(ScalarBinding(make_bits iw Index(row*dense_k_pitch indices+inner))) /\
 b_env(dense_b_index indices)=Some(ScalarBinding(make_bits iw Index(inner*dense_n_pitch indices+column))) /\
 c_env(dense_c_index indices)=Some(ScalarBinding(make_bits iw Index(row*dense_n_pitch indices+column))).
Proof.
 intros iw a_facts b_facts c_facts indices row column inner a_env b_env c_env Checked A B C.
 unfold dense_source_indices_check in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[K N]AIndex]BIndex]CIndex].
 split;[eapply dense_affine_index_binding;[exact AIndex|exact A]|].
 split;eapply dense_affine_index_binding;eassumption.
Qed.
Lemma dense_source_linear_bound : forall rows pitch row column,
 0<rows->0<pitch->0<=row<rows->0<=column<pitch->0<=row*pitch+column<rows*pitch.
Proof. intros;nia. Qed.
