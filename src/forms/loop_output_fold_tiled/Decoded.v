(** * Bind a rewrite to its actual decoded source and candidate bodies.
    The checked source form supplies all retained code. Exact structural
    equality ties the decoded candidate to the shared refinement theorem. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import mapping.SerialRectangularForm mapping.SerialOutputFoldForm execution.StructuredEquality.
From Kcert.Forms.loop_output_fold_tiled Require Import TiledOutputFoldMapping.
Import ListNotations.
Definition tiled_output_fold_decoded_mapping base grid block tiles static description :=
  let row:=rectangular_row description in
  tiled_output_fold_mapped_region (rectangular_prefix description) base grid block tiles static (rectangular_rows description) (rectangular_row_induction description)
    (rectangular_setup row) (rectangular_columns row) (rectangular_column_induction row) (rectangular_body row).
Record checked_tiled_output_fold_decoded_mapping base site grid block tiles static original candidate := {
  tiled_output_fold_original_form:checked_serial_output_fold_form base original;
  tiled_output_fold_original_site:site=List.length (rectangular_prefix (serial_output_fold_data _ _ tiled_output_fold_original_form));
  tiled_output_fold_candidate_shape:candidate=tiled_output_fold_decoded_mapping base grid block tiles static (serial_output_fold_data _ _ tiled_output_fold_original_form);
}.
Definition certify_tiled_output_fold_decoded_mapping base site grid block tiles static original candidate : option (checked_tiled_output_fold_decoded_mapping base site grid block tiles static original candidate).
Proof.
  destruct (certify_serial_output_fold_form base original) as [form|];[|exact None].
  destruct (Nat.eqb site (List.length (rectangular_prefix (serial_output_fold_data _ _ form)))) eqn:Esite;[|exact None].
  destruct (structured_region_equalb candidate (tiled_output_fold_decoded_mapping base grid block tiles static (serial_output_fold_data _ _ form))) eqn:Eshape;[|exact None].
  exact (Some {|tiled_output_fold_original_form:=form;tiled_output_fold_original_site:=proj1 (Nat.eqb_eq _ _) Esite;
    tiled_output_fold_candidate_shape:=proj1 (structured_region_equalb_spec _ _) Eshape|}).
Defined.
Theorem checked_tiled_output_fold_mapping_retains_source : forall base site grid block tiles static original candidate
  (checked:checked_tiled_output_fold_decoded_mapping base site grid block tiles static original candidate),
  let description:=serial_output_fold_data _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ checked) in let row:=rectangular_row description in
  original=described_rectangular_region description /\
  candidate=tiled_output_fold_mapped_region (rectangular_prefix description) base grid block tiles static (rectangular_rows description) (rectangular_row_induction description)
    (rectangular_setup row) (rectangular_columns row) (rectangular_column_induction row) (rectangular_body row).
Proof.
  intros base site grid block tiles static original candidate checked;split.
  - exact (serial_output_fold_shape _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ checked)).
  - exact (tiled_output_fold_candidate_shape _ _ _ _ _ _ _ _ checked).
Qed.
