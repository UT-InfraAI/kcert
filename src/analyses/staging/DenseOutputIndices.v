(** * Matrix pitches recovered from actual output/reduction index SSA.
    The A, B and C tables interpret the two axes independently. No candidate
    parameter or witness supplies a pitch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Analyses Require Import memory.IndexProvenance mapping.SerialRectangularForm
 staging.DenseDotSourceBody staging.DenseSourceIndices staging.DenseOutputSource.
Import ListNotations.
Open Scope Z_scope.
Definition dense_output_root_facts description:=
 affine_prefix_facts [](rectangular_prefix(dense_output_grid description)).
Definition dense_output_row_facts description:=
 let grid:=dense_output_grid description in
 affine_prefix_facts((rectangular_row_induction grid,affine_row_index)::dense_output_root_facts description)
  (rectangular_setup(rectangular_row grid)).
Definition dense_output_a_facts description:=
 let inner:=dense_output_inner description in
 affine_prefix_facts((dense_inner_induction inner,affine_column_index)::dense_output_row_facts description)
  (dot_source_prefix(dense_inner_dot inner)).
Definition dense_output_b_facts description:=
 let grid:=dense_output_grid description in let inner:=dense_output_inner description in
 affine_prefix_facts((dense_inner_induction inner,affine_row_index)::
  (rectangular_column_induction(rectangular_row grid),affine_column_index)::dense_output_root_facts description)
  (dot_source_prefix(dense_inner_dot inner)).
Definition dense_output_c_facts description:=
 let grid:=dense_output_grid description in let inner:=dense_output_inner description in
 affine_prefix_facts((rectangular_column_induction(rectangular_row grid),affine_column_index)::dense_output_row_facts description)
  (dense_store_prefix(dense_inner_store inner)).
Definition derive_dense_output_indices description:option dense_source_indices:=
 let dot:=dense_inner_dot(dense_output_inner description)in
 let stored:=dense_inner_store(dense_output_inner description)in
 match affine_lookup(dense_output_a_facts description)(dot_source_a_index dot),
       affine_lookup(dense_output_b_facts description)(dot_source_b_index dot)with
 |Some a,Some b=>
  let indices:={|dense_a_index:=dot_source_a_index dot;dense_b_index:=dot_source_b_index dot;
   dense_c_index:=dense_store_index stored;dense_k_pitch:=affine_row a;dense_n_pitch:=affine_row b|}in
  if dense_source_indices_check(dense_output_a_facts description)(dense_output_b_facts description)
    (dense_output_c_facts description)indices then Some indices else None
 |_,_=>None end.
Theorem derive_dense_output_indices_checked : forall description indices,
 derive_dense_output_indices description=Some indices->
 dense_source_indices_check(dense_output_a_facts description)(dense_output_b_facts description)
  (dense_output_c_facts description)indices=true.
Proof.
 intros description indices Derived;unfold derive_dense_output_indices in Derived.
 destruct(affine_lookup(dense_output_a_facts description)(dot_source_a_index(dense_inner_dot(dense_output_inner description))));[|discriminate].
 destruct(affine_lookup(dense_output_b_facts description)(dot_source_b_index(dense_inner_dot(dense_output_inner description))));[|discriminate].
 destruct(dense_source_indices_check _ _ _ _)eqn:Checked;[|discriminate].
 injection Derived as <-;exact Checked.
Qed.
Theorem derive_dense_output_indices_bindings : forall description indices iw row column inner a_env b_env c_env,
 derive_dense_output_indices description=Some indices->
 affine_environment_models iw row inner(dense_output_a_facts description)a_env->
 affine_environment_models iw inner column(dense_output_b_facts description)b_env->
 affine_environment_models iw row column(dense_output_c_facts description)c_env->
 a_env(dense_a_index indices)=Some(Kcert.Spec.ir.RuntimeBinding.ScalarBinding
  (Kcert.Spec.ir.Scalar.make_bits iw Kcert.Spec.ir.Scalar.Index(row*dense_k_pitch indices+inner)))/\
 b_env(dense_b_index indices)=Some(Kcert.Spec.ir.RuntimeBinding.ScalarBinding
  (Kcert.Spec.ir.Scalar.make_bits iw Kcert.Spec.ir.Scalar.Index(inner*dense_n_pitch indices+column)))/\
 c_env(dense_c_index indices)=Some(Kcert.Spec.ir.RuntimeBinding.ScalarBinding
  (Kcert.Spec.ir.Scalar.make_bits iw Kcert.Spec.ir.Scalar.Index(row*dense_n_pitch indices+column))).
Proof.
 intros description indices iw row column inner a_env b_env c_env Derived A B C.
 eapply dense_source_indices_bindings;[eapply derive_dense_output_indices_checked;exact Derived|exact A|exact B|exact C].
Qed.
