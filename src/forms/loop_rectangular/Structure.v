(** * Preparation supplies the structure used by shared nested invariants. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixFreshness prefix.PurePrefixCorrespondence readonly.ReadonlySetup mapping.NestedOwnership mapping.NestedIndexOwnership memory.IndexProvenance affine.AffineDimensionFrame mapping.SerialRectangularForm mapping.RectangularPrefixBindings.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Forms.loop_rectangular Require Import Preparation Decoded.
Import ListNotations.
Definition prepared_rectangular_description target source selector schema checked parameters
  (prepared:rectangular_preparation target source selector schema checked parameters) :=
  serial_rectangular_data _ _ (rectangular_original_form _ _ _ _ (rectangular_decoded_checked _ _ _ _ _ _ prepared)).
Definition prepared_rectangular_ids target source selector schema checked parameters
  (prepared:rectangular_preparation target source selector schema checked parameters) :=
  rectangular_mapping_ids (rectangular_decoded_base _ _ _ _ _ _ prepared) (prepared_rectangular_description _ _ _ _ _ _ prepared).
Definition prepared_rectangular_prefix target source selector schema checked parameters
  (prepared:rectangular_preparation target source selector schema checked parameters) :=
  rectangular_mapping_prefix (rectangular_decoded_base _ _ _ _ _ _ prepared) (prepared_rectangular_description _ _ _ _ _ _ prepared).
Definition prepared_rectangular_setup target source selector schema checked parameters
  (prepared:rectangular_preparation target source selector schema checked parameters) :=
  rectangular_setup (rectangular_row (prepared_rectangular_description _ _ _ _ _ _ prepared)).
Definition prepared_rectangular_body target source selector schema checked parameters
  (prepared:rectangular_preparation target source selector schema checked parameters) :=
  rectangular_body (rectangular_row (prepared_rectangular_description _ _ _ _ _ _ prepared)).
Lemma readonly_setup_leaf : forall instruction,readonly_setup_instructionb instruction=true -> nested_leaf_instructionb instruction=true.
Proof. destruct instruction;cbn;intros;try discriminate;reflexivity. Qed.
Lemma bounded_elementwise_leaf : forall bound instruction,
  bounded_elementwise_instruction bound instruction -> nested_leaf_instructionb instruction=true.
Proof. intros bound instruction [ids [E Hids]];destruct instruction;cbn in E|-*;try discriminate;reflexivity. Qed.
Theorem bounded_elementwise_region_leaf : forall region bound,
  bounded_elementwise_region bound region -> nested_leaf_regionb region=true.
Proof.
  induction region as [kind ids|instruction following IH];intros bound H.
  - destruct kind,ids;cbn in H|-*;try contradiction;reflexivity.
  - cbn in H;destruct H as [Hfirst Hrest];cbn;rewrite (bounded_elementwise_leaf _ _ Hfirst),(IH _ Hrest);reflexivity.
Qed.
Theorem prepared_rectangular_candidate_shape : forall target source selector schema checked parameters
  (prepared:rectangular_preparation target source selector schema checked parameters),
  decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (rectangular_next_contract _ _ _ _ _ _ prepared)))=
    nested_top_region (prepared_rectangular_ids _ _ _ _ _ _ prepared) (prepared_rectangular_prefix _ _ _ _ _ _ prepared)
      (prepared_rectangular_setup _ _ _ _ _ _ prepared) (prepared_rectangular_body _ _ _ _ _ _ prepared).
Proof.
  intros;rewrite (rectangular_candidate_shape _ _ _ _ (rectangular_decoded_checked _ _ _ _ _ _ prepared));apply rectangular_mapping_nested_shape.
Qed.
Theorem prepared_rectangular_invariant_structure : forall target source selector schema checked parameters
  (prepared:rectangular_preparation target source selector schema checked parameters),
  forallb pure_prefix_instruction (prepared_rectangular_prefix _ _ _ _ _ _ prepared)=true /\
  forallb nested_leaf_instructionb (prepared_rectangular_setup _ _ _ _ _ _ prepared)=true /\
  nested_leaf_regionb (prepared_rectangular_body _ _ _ _ _ _ prepared)=true /\
  affine_column_freeb (nested_row_affine (prepared_rectangular_ids _ _ _ _ _ _ prepared)
    (prepared_rectangular_prefix _ _ _ _ _ _ prepared) (prepared_rectangular_setup _ _ _ _ _ _ prepared))=true.
Proof.
  intros target source selector schema checked parameters prepared.
  destruct (checked_serial_rectangular_components _ _ (rectangular_original_form _ _ _ _ (rectangular_decoded_checked _ _ _ _ _ _ prepared)))
    as [Hprefix [_ [_ [_ [_ [Hsetup Hrest]]]]]].
  destruct Hrest as [_ [_ [_ [_ [Hbody Hrest]]]]].
  split.
  - unfold prepared_rectangular_prefix,rectangular_mapping_prefix,prepared_rectangular_description;rewrite forallb_app,(bounded_scalar_prefix_pure _ _ Hprefix).
    rewrite rectangular_generated_pure;reflexivity.
  - split.
    + apply forallb_forall;intros instruction Hin;apply readonly_setup_leaf.
      apply forallb_forall with (x:=instruction) in Hsetup;[exact Hsetup|exact Hin].
    + split;[eapply bounded_elementwise_region_leaf;exact Hbody|apply nested_row_affine_column_free].
Qed.
