(** Independent local/physical admission and source-bound value checks for the
    same actual ordinary source and generated register product. *)
From Stdlib Require Import Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR.
From Kcert.Spec.machine Require Import FixedViews.
From Kcert.Analyses Require Import contextual.ContextualValueSourceAdmission
 staging.DenseOutputSource staging.RegisterProductRegion staging.ProductPhaseAdmission mapping.SerialRectangularForm.
From Kcert.Analyses.staging Require Import ProductValueAdmission.
Record checked_product_exact_source iw cfg shape schema parameters base geometry description:={
 exact_phase:checked_product_phase_source iw cfg shape schema parameters base geometry description;
 exact_values:checked_product_value_source iw cfg shape schema parameters base geometry description;
 exact_original_admission:checked_contextual_mapped_value_tree iw cfg schema parameters
  (described_rectangular_region(dense_output_grid description))shape;
 exact_original_fixed:fixed_views_region(described_rectangular_region(dense_output_grid description))=true
}.
Definition certify_product_exact_source iw cfg shape schema parameters base geometry description:
 option(checked_product_exact_source iw cfg shape schema parameters base geometry description).
Proof.
 destruct(certify_product_phase_source iw cfg shape schema parameters base geometry description)as[phase|];[|exact None].
 destruct(certify_product_value_source iw cfg shape schema parameters base geometry description)as[values|];[|exact None].
 destruct(certify_contextual_mapped_value_execution iw cfg schema parameters(described_rectangular_region(dense_output_grid description))shape)
  as[original|];[|exact None].
 destruct(fixed_views_region(described_rectangular_region(dense_output_grid description)))eqn:Fixed;[|exact None].
 exact(Some{|exact_phase:=phase;exact_values:=values;exact_original_admission:=original;exact_original_fixed:=Fixed|}).
Defined.
