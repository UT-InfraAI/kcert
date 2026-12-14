(** Source-derived public Store plans and caller capacity for each actual
    generated private publication. Local completion stays independent. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.ArgumentAdmission contextual.ContextualAdmission
 prefix.PurePrefix readonly.ReadonlyRegion memory.IndexProvenance mapping.NestedOwnership mapping.NestedIndexOwnership
 mapping.SerialRectangularForm mapping.RectangularAccessPlan staging.ScopedMemberProduct staging.DenseOutputSource staging.DenseLaneSource staging.RegisterProductRegion
 staging.DenseMemberBounds staging.CanonicalProductCompletion.
From Kcert.Analyses.staging Require Import ProductPublicationShape NamedDenseLaneSource.
Import ListNotations.
Open Scope Z_scope.
Record checked_product_publication_member iw parameters facts base geometry description member:={
 publication_access_plan:rectangular_access_plan;
 publication_access_plan_checked:check_rectangular_access_plan iw parameters
  (product_publication_ids base geometry description member)(product_publication_prefix base geometry description)
  (product_publication_setup description)(product_publication_leaf description)=Some publication_access_plan;
 publication_column_free:affine_column_freeb(nested_row_affine(product_publication_ids base geometry description member)
  (product_publication_prefix base geometry description)(product_publication_setup description))=true;
 publication_index_capacity:rectangular_index_capacity_check iw facts(rectangular_rows(dense_output_grid description))publication_access_plan=true;
 publication_pitch_maximum:(rectangular_plan_pitch publication_access_plan<=?product_maximum_columns geometry)=true
}.
Definition certify_product_publication_member iw parameters facts base geometry description member:
 option(checked_product_publication_member iw parameters facts base geometry description member).
Proof.
 destruct(check_rectangular_access_plan iw parameters(product_publication_ids base geometry description member)
  (product_publication_prefix base geometry description)(product_publication_setup description)(product_publication_leaf description))as[plan|]eqn:Plan;[|exact None].
 destruct(affine_column_freeb(nested_row_affine(product_publication_ids base geometry description member)
  (product_publication_prefix base geometry description)(product_publication_setup description)))eqn:Free;[|exact None].
 destruct(rectangular_index_capacity_check iw facts(rectangular_rows(dense_output_grid description))plan)eqn:Capacity;[|exact None].
 destruct(rectangular_plan_pitch plan<=?product_maximum_columns geometry)eqn:Pitch;[|exact None].
 exact(Some{|publication_access_plan:=plan;publication_access_plan_checked:=Plan;publication_column_free:=Free;
 publication_index_capacity:=Capacity;publication_pitch_maximum:=Pitch|}).
Defined.
Inductive checked_product_publications iw parameters facts base geometry description:list nat->Type:=
 | ProductPublicationNil:checked_product_publications iw parameters facts base geometry description[]
 | ProductPublicationCons:forall member remaining,
   checked_product_publication_member iw parameters facts base geometry description member->
   checked_product_publications iw parameters facts base geometry description remaining->
   checked_product_publications iw parameters facts base geometry description(member::remaining).
Fixpoint certify_product_publications iw parameters facts base geometry description members:
 option(checked_product_publications iw parameters facts base geometry description members).
Proof.
 destruct members as[|member remaining];[exact(Some(ProductPublicationNil _ _ _ _ _ _))|].
 destruct(certify_product_publication_member iw parameters facts base geometry description member)as[head|];[|exact None].
 destruct(certify_product_publications iw parameters facts base geometry description remaining)as[tail|];[|exact None].
 exact(Some(ProductPublicationCons _ _ _ _ _ _ _ _ head tail)).
Defined.
Record checked_product_publication_source iw cfg shape schema parameters base geometry description:={
 publication_canonical:checked_canonical_product_ssa iw cfg shape schema parameters base geometry description;
 publication_lane:checked_named_dense_lane_source iw description shape;
 publication_parameter_facts:admission_facts;
 publication_parameters_derived:derive_parameter_facts iw cfg schema 0 parameters=Some publication_parameter_facts;
 publication_geometry:register_product_geometry_check geometry=true;
 publication_prefix_pure:forallb pure_prefix_instruction(product_publication_prefix base geometry description)=true;
 publication_setup_pure:forallb pure_prefix_instruction(product_publication_setup description)=true;
 publication_setup_leaf:forallb nested_leaf_instructionb(product_publication_setup description)=true;
 publication_leaf_checked:nested_leaf_regionb(product_publication_leaf description)=true;
 publication_common_readonly:readonly_regionb(scoped_product_region(base+2)%nat(product_member_applications base geometry description))=true;
 publication_coordinate_capacity:private_member_capacity_check iw
  (staging.DenseMemberAdmission.product_prefix_facts _ _ _ _ _ _ _ _
   (staging.DenseMemberAdmission.dense_members_prefix _ _ _ _ _ _ _ _ (canonical_dense_members _ _ _ _ _ _ _ _ publication_canonical)))
  description(named_source_lane_geometry _ _ _ publication_lane)geometry=true;
 publication_rows_capacity:private_axis_capacity_check iw publication_parameter_facts(rectangular_rows(dense_output_grid description))
  (product_member_rows geometry)
  (dense_lane_groups(named_source_lane_geometry _ _ _ publication_lane)*dense_lane_rows(named_source_lane_geometry _ _ _ publication_lane))
  (product_maximum_rows geometry)=true;
 publication_members_checked:checked_product_publications iw parameters publication_parameter_facts base geometry description(seq 0(product_member_count geometry))
}.
Definition certify_product_publication_source iw cfg shape schema parameters base geometry description:
 option(checked_product_publication_source iw cfg shape schema parameters base geometry description).
Proof.
 destruct(certify_canonical_product_ssa iw cfg shape schema parameters base geometry description)as[canonical|];[|exact None].
 destruct(certify_named_dense_lane_source iw description shape)as[lane|];[|exact None].
 destruct(derive_parameter_facts iw cfg schema 0 parameters)as[facts|]eqn:Facts;[|exact None].
 destruct(register_product_geometry_check geometry)eqn:Geometry;[|exact None].
 destruct(forallb pure_prefix_instruction(product_publication_prefix base geometry description))eqn:Prefix;[|exact None].
 destruct(forallb pure_prefix_instruction(product_publication_setup description))eqn:Setup;[|exact None].
 destruct(forallb nested_leaf_instructionb(product_publication_setup description))eqn:SetupLeaf;[|exact None].
 destruct(nested_leaf_regionb(product_publication_leaf description))eqn:Leaf;[|exact None].
 destruct(readonly_regionb(scoped_product_region(base+2)%nat(product_member_applications base geometry description)))eqn:Readonly;[|exact None].
 destruct(private_member_capacity_check iw
  (staging.DenseMemberAdmission.product_prefix_facts _ _ _ _ _ _ _ _
   (staging.DenseMemberAdmission.dense_members_prefix _ _ _ _ _ _ _ _ (canonical_dense_members _ _ _ _ _ _ _ _ canonical)))
  description(named_source_lane_geometry _ _ _ lane)geometry)eqn:Coordinates;[|exact None].
 destruct(private_axis_capacity_check iw facts(rectangular_rows(dense_output_grid description))(product_member_rows geometry)
  (dense_lane_groups(named_source_lane_geometry _ _ _ lane)*dense_lane_rows(named_source_lane_geometry _ _ _ lane))(product_maximum_rows geometry))eqn:Rows;[|exact None].
 destruct(certify_product_publications iw parameters facts base geometry description(seq 0(product_member_count geometry)))as[members|];[|exact None].
 exact(Some{|publication_canonical:=canonical;publication_lane:=lane;publication_parameter_facts:=facts;
 publication_parameters_derived:=Facts;publication_geometry:=Geometry;publication_prefix_pure:=Prefix;publication_setup_pure:=Setup;publication_setup_leaf:=SetupLeaf;
 publication_leaf_checked:=Leaf;publication_common_readonly:=Readonly;publication_coordinate_capacity:=Coordinates;publication_rows_capacity:=Rows;publication_members_checked:=members|}).
Defined.

Theorem checked_product_publications_member : forall iw parameters facts base geometry description members
 (checked:checked_product_publications iw parameters facts base geometry description members)member,
 In member members->exists evidence:checked_product_publication_member iw parameters facts base geometry description member,True.
Proof.
 intros iw parameters facts base geometry description members checked;induction checked;intros selected Member;[contradiction|].
 destruct Member as[<-|Member];[exists c;exact I|apply IHchecked;exact Member].
Qed.
