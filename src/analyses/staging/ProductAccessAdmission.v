(** Shared direct read allocation and one-output publication obligations,
    checked against the generated source and immutable caller separation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticTypes.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref AccessEvents.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import affine.AffineAccessFootprints execution.IterationFootprints
 execution.StructuredInputReadEvents memory.DirectParameterReadFraming mapping.RectangularAccessPlan
 staging.DenseDotSourceBody staging.DenseOutputSource staging.RegisterProductRegion.
From Kcert.Analyses.staging Require Import ProductPublicationAdmission ProductPublicationShape.
Import ListNotations.
Open Scope Z_scope.
Definition product_input_instructions description:=
 let dot:=dense_inner_dot(dense_output_inner description)in
 [LoadInstruction(dot_source_a_value dot)(dot_source_a_view dot)[dot_source_a_index dot];
  LoadInstruction(dot_source_b_value dot)(dot_source_b_view dot)[dot_source_b_index dot]].
Definition product_output_footprint_check position footprint:=
 Nat.eqb(iteration_argument footprint)position&&storage_eqb(iteration_width footprint)Store32&&
 (match iteration_mode footprint with WriteAccess=>true|_=>false end)&&iteration_indexed footprint.
Lemma product_output_footprint_checked : forall position footprint,
 product_output_footprint_check position footprint=true->
 iteration_argument footprint=position/\iteration_width footprint=Store32/\iteration_mode footprint=WriteAccess/\iteration_indexed footprint=true.
Proof.
 intros position footprint Checked;unfold product_output_footprint_check in Checked.
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[Argument Width]Mode]Indexed].
 apply Nat.eqb_eq in Argument;apply storage_eqb_spec in Width.
 destruct(iteration_mode footprint);[discriminate|];auto.
Qed.
Lemma product_publication_plan_name_independent : forall iw parameters base geometry description member other,
 check_rectangular_access_plan iw parameters(product_publication_ids base geometry description member)
  (product_publication_prefix base geometry description)(product_publication_setup description)(product_publication_leaf description)=
 check_rectangular_access_plan iw parameters(product_publication_ids base geometry description other)
  (product_publication_prefix base geometry description)(product_publication_setup description)(product_publication_leaf description).
Proof. reflexivity. Qed.
Record checked_product_access_source iw cfg shape schema parameters base geometry description:={
 access_publication:checked_product_publication_source iw cfg shape schema parameters base geometry description;
 access_output_position:nat;access_output_extent:Z;
 access_output_parameter:find_iteration_view parameters(dense_store_view(dense_inner_store(dense_output_inner description)))=
  Some(access_output_position,Store32,access_output_extent);
 access_shared_publication:checked_product_publication_member iw parameters
  (publication_parameter_facts _ _ _ _ _ _ _ _ access_publication)base geometry description 0;
 access_output_footprints_checked:forallb(product_output_footprint_check access_output_position)
  (map affine_access_slot(rectangular_plan_element_accesses(publication_access_plan _ _ _ _ _ _ _ access_shared_publication)))=true;
 access_inputs_separated:direct_parameter_reads_separatedb parameters schema access_output_position(product_input_instructions description)=true;
 access_input_scope:original_input_scopeb(register_product_source_region base geometry description)(product_input_instructions description)=true
}.
Definition certify_product_access_source iw cfg shape schema parameters base geometry description:
 option(checked_product_access_source iw cfg shape schema parameters base geometry description).
Proof.
 destruct(certify_product_publication_source iw cfg shape schema parameters base geometry description)as[publication|];[|exact None].
 destruct(find_iteration_view parameters(dense_store_view(dense_inner_store(dense_output_inner description))))as[[[position width]extent]|]eqn:Output;[|exact None].
 destruct width;[exact None|exact None| |exact None].
 destruct(certify_product_publication_member iw parameters(publication_parameter_facts _ _ _ _ _ _ _ _ publication)base geometry description 0)
  as[member|];[|exact None].
 destruct(forallb(product_output_footprint_check position)(map affine_access_slot(rectangular_plan_element_accesses(publication_access_plan _ _ _ _ _ _ _ member))))eqn:Footprints;[|exact None].
 destruct(direct_parameter_reads_separatedb parameters schema position(product_input_instructions description))eqn:Separate;[|exact None].
 destruct(original_input_scopeb(register_product_source_region base geometry description)(product_input_instructions description))eqn:Scope;[|exact None].
 exact(Some{|access_publication:=publication;access_output_position:=position;access_output_extent:=extent;access_output_parameter:=Output;
 access_shared_publication:=member;access_output_footprints_checked:=Footprints;access_inputs_separated:=Separate;access_input_scope:=Scope|}).
Defined.
