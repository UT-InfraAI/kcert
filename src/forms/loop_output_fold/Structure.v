(** * Preparation supplies the structure used by shared nested invariants. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixFreshness prefix.PurePrefixCorrespondence readonly.ReadonlySetup mapping.NestedOwnership mapping.NestedIndexOwnership memory.IndexProvenance affine.AffineDimensionFrame execution.FoldControlOwnership mapping.SerialRectangularForm mapping.SerialOutputFoldForm mapping.RectangularPrefixBindings.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Forms.loop_output_fold Require Import Preparation Decoded.
Import ListNotations.
Definition prepared_output_fold_description target source selector schema checked parameters
  (prepared:output_fold_preparation target source selector schema checked parameters) :=
  serial_output_fold_data _ _ (output_fold_original_form _ _ _ _ (output_fold_decoded_checked _ _ _ _ _ _ prepared)).
Definition prepared_output_fold_ids target source selector schema checked parameters
  (prepared:output_fold_preparation target source selector schema checked parameters) :=
  output_fold_mapping_ids (output_fold_decoded_base _ _ _ _ _ _ prepared) (prepared_output_fold_description _ _ _ _ _ _ prepared).
Definition prepared_output_fold_prefix target source selector schema checked parameters
  (prepared:output_fold_preparation target source selector schema checked parameters) :=
  output_fold_mapping_prefix (output_fold_decoded_base _ _ _ _ _ _ prepared) (prepared_output_fold_description _ _ _ _ _ _ prepared).
Definition prepared_output_fold_setup target source selector schema checked parameters
  (prepared:output_fold_preparation target source selector schema checked parameters) :=
  rectangular_setup (rectangular_row (prepared_output_fold_description _ _ _ _ _ _ prepared)).
Definition prepared_output_fold_body target source selector schema checked parameters
  (prepared:output_fold_preparation target source selector schema checked parameters) :=
  rectangular_body (rectangular_row (prepared_output_fold_description _ _ _ _ _ _ prepared)).
Lemma readonly_setup_leaf : forall instruction,readonly_setup_instructionb instruction=true -> nested_leaf_instructionb instruction=true.
Proof. destruct instruction;cbn;intros;try discriminate;reflexivity. Qed.
Theorem prepared_output_fold_candidate_shape : forall target source selector schema checked parameters
  (prepared:output_fold_preparation target source selector schema checked parameters),
  decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (output_fold_next_contract _ _ _ _ _ _ prepared)))=
    nested_top_region (prepared_output_fold_ids _ _ _ _ _ _ prepared) (prepared_output_fold_prefix _ _ _ _ _ _ prepared)
      (prepared_output_fold_setup _ _ _ _ _ _ prepared) (prepared_output_fold_body _ _ _ _ _ _ prepared).
Proof.
  intros;rewrite (output_fold_candidate_shape _ _ _ _ (output_fold_decoded_checked _ _ _ _ _ _ prepared));apply output_fold_mapping_nested_shape.
Qed.
Theorem prepared_output_fold_invariant_structure : forall target source selector schema checked parameters
  (prepared:output_fold_preparation target source selector schema checked parameters),
  forallb pure_prefix_instruction (prepared_output_fold_prefix _ _ _ _ _ _ prepared)=true /\
  forallb nested_leaf_instructionb (prepared_output_fold_setup _ _ _ _ _ _ prepared)=true /\
  output_iteration_regionb (prepared_output_fold_body _ _ _ _ _ _ prepared)=true /\
  affine_column_freeb (nested_row_affine (prepared_output_fold_ids _ _ _ _ _ _ prepared)
    (prepared_output_fold_prefix _ _ _ _ _ _ prepared) (prepared_output_fold_setup _ _ _ _ _ _ prepared))=true.
Proof.
  intros target source selector schema checked parameters prepared.
  destruct (checked_serial_output_fold_components _ _ (output_fold_original_form _ _ _ _ (output_fold_decoded_checked _ _ _ _ _ _ prepared)))
    as [Hprefix [_ [_ [_ [_ [Hsetup Hrest]]]]]].
  destruct Hrest as [_ [_ [_ [_ [Hbody Hrest]]]]].
  split.
  - unfold prepared_output_fold_prefix,output_fold_mapping_prefix,prepared_output_fold_description;rewrite forallb_app,(bounded_scalar_prefix_pure _ _ Hprefix).
    rewrite rectangular_generated_pure;reflexivity.
  - split.
    + apply forallb_forall;intros instruction Hin;apply readonly_setup_leaf.
      apply forallb_forall with (x:=instruction) in Hsetup;[exact Hsetup|exact Hin].
    + split;[exact (serial_output_fold_body_checked _ _ (output_fold_original_form _ _ _ _ (output_fold_decoded_checked _ _ _ _ _ _ prepared)))|apply nested_row_affine_column_free].
Qed.
