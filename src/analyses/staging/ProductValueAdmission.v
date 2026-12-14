(** Source-decoded checks for exact value and publication coupling.
    Every fact is executable and independent of a kernel name or witness. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR.
From Kcert.Analyses Require Import scheduling.ScopedIdentityAgreement execution.StructuredBodyCorrespondence
 execution.InferredReadWriteFrames readonly.ReadonlySetup readonly.ReadonlyRegion readonly.ReadonlyFixedViews readonly.ReadonlyViewInference
 staging.DenseOutputSource staging.DenseDotSourceBody staging.DensePointEvaluation staging.DensePointEnvironment
 staging.CapturedPointStore staging.DenseLaneSource staging.NamedDenseLaneSource staging.RegisterProductRegion staging.ProductPublicationAdmission mapping.SerialRectangularForm.
From Kcert.Analyses.staging Require Import SourceScopeAndGeneratedFrame.
Import ListNotations.
Definition product_value_read_views description:=
 let dot:=dense_inner_dot(dense_output_inner description)in[dot_source_a_view dot;dot_source_b_view dot].
Definition product_value_store_view description:=dense_store_view(dense_inner_store(dense_output_inner description)).
Record checked_product_value_source iw cfg shape schema parameters base geometry description:={
 value_publication:checked_product_publication_source iw cfg shape schema parameters base geometry description;
 value_upper_scope:forallb(fun id=>Nat.ltb id base)
  [rectangular_rows(dense_output_grid description);rectangular_columns(rectangular_row(dense_output_grid description))]=true;
 value_source_update_capacity:
  let lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ value_publication)in
  Z.leb(product_maximum_rows geometry+dense_lane_groups lane*dense_lane_rows lane)(scalar_half iw Index)&&
  Z.leb(product_maximum_columns geometry+dense_lane_tiles lane*dense_lane_columns lane)(scalar_half iw Index)=true;
 value_dot_setup_scope:checked_source_setup_scope base
  [dense_inner_induction(dense_output_inner description);dense_inner_argument(dense_output_inner description)]
  (rectangular_setup(rectangular_row(dense_output_grid description)))=true;
 value_store_setup_scope:checked_source_setup_scope base[dense_inner_result(dense_output_inner description)]
  (rectangular_setup(rectangular_row(dense_output_grid description)))=true;
 value_store_binding_scope:forallb(checked_source_identity_scope base[dense_inner_result(dense_output_inner description)])
  [rectangular_row_induction(dense_output_grid description);rectangular_column_induction(rectangular_row(dense_output_grid description))]=true;
 value_result_bounded:Nat.ltb(dense_inner_result(dense_output_inner description))base=true;
 value_setup_readonly:forallb readonly_setup_instructionb(rectangular_setup(rectangular_row(dense_output_grid description)))=true;
 value_dot_bounded:bounded_structured_regionb base(described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description)))=true;
 value_dot_readonly:readonly_regionb(described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description)))=true;
 value_store_bounded:bounded_structured_regionb base(described_dense_output_store(dense_inner_result(dense_output_inner description))(dense_inner_store(dense_output_inner description)))=true;
 value_original_read_views:fixed_views_instructionb(product_value_read_views description)(dense_source_dot_instruction(dense_output_inner description))=true;
 value_direct_parameters:direct_read_view_parametersb parameters(product_value_read_views description++[product_value_store_view description])=true;
 value_caller_separation:inferred_read_write_separationb parameters schema(product_value_read_views description)[product_value_store_view description]=true;
 value_store_prefix_readonly:forallb readonly_setup_instructionb(dense_store_prefix(dense_inner_store(dense_output_inner description)))=true
}.
Definition certify_product_value_source iw cfg shape schema parameters base geometry description:
 option(checked_product_value_source iw cfg shape schema parameters base geometry description).
Proof.
 destruct(certify_product_publication_source iw cfg shape schema parameters base geometry description)as[publication|];[|exact None].
 destruct(forallb(fun id=>Nat.ltb id base)[rectangular_rows(dense_output_grid description);rectangular_columns(rectangular_row(dense_output_grid description))])eqn:Uppers;[|exact None].
 destruct(let lane:=named_source_lane_geometry _ _ _(publication_lane _ _ _ _ _ _ _ _ publication)in
  Z.leb(product_maximum_rows geometry+dense_lane_groups lane*dense_lane_rows lane)(scalar_half iw Index)&&
  Z.leb(product_maximum_columns geometry+dense_lane_tiles lane*dense_lane_columns lane)(scalar_half iw Index))eqn:Updates;[|exact None].
 destruct(checked_source_setup_scope base[dense_inner_induction(dense_output_inner description);dense_inner_argument(dense_output_inner description)]
  (rectangular_setup(rectangular_row(dense_output_grid description))))eqn:DotSetup;[|exact None].
 destruct(checked_source_setup_scope base[dense_inner_result(dense_output_inner description)]
  (rectangular_setup(rectangular_row(dense_output_grid description))))eqn:StoreSetup;[|exact None].
 destruct(forallb(checked_source_identity_scope base[dense_inner_result(dense_output_inner description)])
  [rectangular_row_induction(dense_output_grid description);rectangular_column_induction(rectangular_row(dense_output_grid description))])eqn:Bindings;[|exact None].
 destruct(Nat.ltb(dense_inner_result(dense_output_inner description))base)eqn:Result;[|exact None].
 destruct(forallb readonly_setup_instructionb(rectangular_setup(rectangular_row(dense_output_grid description))))eqn:SetupReadonly;[|exact None].
 destruct(bounded_structured_regionb base(described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description))))eqn:DotBound;[|exact None].
 destruct(readonly_regionb(described_dense_dot_body(dense_inner_argument(dense_output_inner description))(dense_inner_dot(dense_output_inner description))))eqn:DotReadonly;[|exact None].
 destruct(bounded_structured_regionb base(described_dense_output_store(dense_inner_result(dense_output_inner description))(dense_inner_store(dense_output_inner description))))eqn:StoreBound;[|exact None].
 destruct(fixed_views_instructionb(product_value_read_views description)(dense_source_dot_instruction(dense_output_inner description)))eqn:Views;[|exact None].
 destruct(direct_read_view_parametersb parameters(product_value_read_views description++[product_value_store_view description]))eqn:Parameters;[|exact None].
 destruct(inferred_read_write_separationb parameters schema(product_value_read_views description)[product_value_store_view description])eqn:Separation;[|exact None].
 destruct(forallb readonly_setup_instructionb(dense_store_prefix(dense_inner_store(dense_output_inner description))))eqn:PrefixReadonly;[|exact None].
 exact(Some{|value_publication:=publication;value_upper_scope:=Uppers;value_source_update_capacity:=Updates;value_dot_setup_scope:=DotSetup;value_store_setup_scope:=StoreSetup;value_store_binding_scope:=Bindings;
  value_result_bounded:=Result;value_setup_readonly:=SetupReadonly;value_dot_bounded:=DotBound;value_dot_readonly:=DotReadonly;
  value_store_bounded:=StoreBound;value_original_read_views:=Views;value_direct_parameters:=Parameters;
  value_caller_separation:=Separation;value_store_prefix_readonly:=PrefixReadonly|}).
Defined.

Lemma checked_value_store_ids : forall iw cfg shape schema parameters base geometry description
 (checked:checked_product_value_source iw cfg shape schema parameters base geometry description),
 identities_in_scope(point_capture_scope base(dense_inner_result(dense_output_inner description)))
  [rectangular_row_induction(dense_output_grid description);rectangular_column_induction(rectangular_row(dense_output_grid description))].
Proof.
 intros;apply Forall_forall;intros id Member;apply checked_source_identity_scope_sound.
 eapply forallb_forall;[exact(value_store_binding_scope _ _ _ _ _ _ _ _ checked)|exact Member].
Qed.
Lemma checked_value_store_setup : forall iw cfg shape schema parameters base geometry description
 (checked:checked_product_value_source iw cfg shape schema parameters base geometry description),
 Forall(scoped_structured_instruction(point_capture_scope base(dense_inner_result(dense_output_inner description))))
  (rectangular_setup(rectangular_row(dense_output_grid description))).
Proof. intros;apply checked_source_setup_scope_sound;exact(value_store_setup_scope _ _ _ _ _ _ _ _ checked). Qed.
