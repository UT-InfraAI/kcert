(** * Actual decoded source structure supplies shared nested invariants. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence readonly.ReadonlySetup
 mapping.NestedOwnership mapping.NestedIndexOwnership memory.IndexProvenance affine.AffineDimensionFrame execution.FoldControlOwnership
 mapping.SerialRectangularForm mapping.SerialOutputFoldForm mapping.LaneGroupPrefix.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Forms.loop_output_fold_lanes Require Import Preparation Decoded.
Import ListNotations.
Definition prepared_lane_description target source selector schema checked parameters(prepared:lane_output_preparation target source selector schema checked parameters):=
 serial_output_fold_data _ _(lane_original_form _ _ _ _ _ _ _ _(lane_decoded_checked _ _ _ _ _ _ prepared)).
Definition prepared_lane_ids target source selector schema checked parameters(prepared:lane_output_preparation target source selector schema checked parameters):=
 lane_mapping_ids(lane_base _ _ _ _ _ _ prepared)(prepared_lane_description _ _ _ _ _ _ prepared).
Definition prepared_lane_prefix target source selector schema checked parameters(prepared:lane_output_preparation target source selector schema checked parameters):=
 lane_mapping_prefix(lane_base _ _ _ _ _ _ prepared)(lane_groups_count _ _ _ _ _ _ prepared)(lane_tiles_count _ _ _ _ _ _ prepared)
  (lane_rows_count _ _ _ _ _ _ prepared)(lane_columns_count _ _ _ _ _ _ prepared)(prepared_lane_description _ _ _ _ _ _ prepared).
Definition prepared_lane_setup target source selector schema checked parameters(prepared:lane_output_preparation target source selector schema checked parameters):=
 rectangular_setup(rectangular_row(prepared_lane_description _ _ _ _ _ _ prepared)).
Definition prepared_lane_body target source selector schema checked parameters(prepared:lane_output_preparation target source selector schema checked parameters):=
 rectangular_body(rectangular_row(prepared_lane_description _ _ _ _ _ _ prepared)).
Theorem prepared_lane_candidate_shape : forall target source selector schema checked parameters(prepared:lane_output_preparation target source selector schema checked parameters),
 decoded_body(decoded_function_region(contract_decoded_kernel _ _ _ _(lane_next_contract _ _ _ _ _ _ prepared)))=
 nested_top_region(prepared_lane_ids _ _ _ _ _ _ prepared)(prepared_lane_prefix _ _ _ _ _ _ prepared)
  (prepared_lane_setup _ _ _ _ _ _ prepared)(prepared_lane_body _ _ _ _ _ _ prepared).
Proof.
 intros;rewrite(lane_candidate_shape _ _ _ _ _ _ _ _(lane_decoded_checked _ _ _ _ _ _ prepared));apply lane_mapping_nested_shape.
Qed.
Lemma lane_readonly_setup_leaf : forall instruction,readonly_setup_instructionb instruction=true->nested_leaf_instructionb instruction=true.
Proof. destruct instruction;cbn;intros;try discriminate;reflexivity. Qed.
Theorem prepared_lane_invariant_structure : forall target source selector schema checked parameters(prepared:lane_output_preparation target source selector schema checked parameters),
 forallb pure_prefix_instruction(prepared_lane_prefix _ _ _ _ _ _ prepared)=true /\
 forallb nested_leaf_instructionb(prepared_lane_setup _ _ _ _ _ _ prepared)=true /\
 output_iteration_regionb(prepared_lane_body _ _ _ _ _ _ prepared)=true /\
 affine_column_freeb(nested_row_affine(prepared_lane_ids _ _ _ _ _ _ prepared)
  (prepared_lane_prefix _ _ _ _ _ _ prepared)(prepared_lane_setup _ _ _ _ _ _ prepared))=true.
Proof.
 intros target source selector schema checked parameters prepared.
 destruct(checked_serial_output_fold_components _ _(lane_original_form _ _ _ _ _ _ _ _(lane_decoded_checked _ _ _ _ _ _ prepared)))
  as[Prefix[_[_[_[_[Setup Rest]]]]]].
 split.
 - unfold prepared_lane_prefix,lane_mapping_prefix,prepared_lane_description.
   rewrite forallb_app,(bounded_scalar_prefix_pure _ _ Prefix),lane_generated_prefix_pure;reflexivity.
 - split.
   + apply forallb_forall;intros instruction Member;apply lane_readonly_setup_leaf.
     apply forallb_forall with(x:=instruction)in Setup;assumption.
   + split;[exact(serial_output_fold_body_checked _ _(lane_original_form _ _ _ _ _ _ _ _(lane_decoded_checked _ _ _ _ _ _ prepared)))|].
     apply nested_row_affine_column_free.
Qed.
