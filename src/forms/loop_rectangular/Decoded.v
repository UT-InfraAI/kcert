(** * Bind a rewrite to its actual decoded source and candidate bodies.
    The checked source form supplies all retained code. Exact structural
    equality ties the decoded candidate to the shared refinement theorem. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import mapping.SerialRectangularForm execution.StructuredEquality mapping.RectangularMappingRefinement.
Import ListNotations.
Definition rectangular_decoded_mapping base description :=
  let row:=rectangular_row description in
  rectangular_mapped_region (rectangular_prefix description) base (rectangular_rows description) (rectangular_row_induction description)
    (rectangular_setup row) (rectangular_columns row) (rectangular_column_induction row) (rectangular_body row).
Record checked_rectangular_decoded_mapping base site original candidate := {
  rectangular_original_form:checked_serial_rectangular_form base original;
  rectangular_original_site:site=List.length (rectangular_prefix (serial_rectangular_data _ _ rectangular_original_form));
  rectangular_candidate_shape:candidate=rectangular_decoded_mapping base (serial_rectangular_data _ _ rectangular_original_form);
}.
Definition certify_rectangular_decoded_mapping base site original candidate : option (checked_rectangular_decoded_mapping base site original candidate).
Proof.
  destruct (certify_serial_rectangular_form base original) as [form|];[|exact None].
  destruct (Nat.eqb site (List.length (rectangular_prefix (serial_rectangular_data _ _ form)))) eqn:Esite;[|exact None].
  destruct (structured_region_equalb candidate (rectangular_decoded_mapping base (serial_rectangular_data _ _ form))) eqn:Eshape;[|exact None].
  exact (Some {|rectangular_original_form:=form;rectangular_original_site:=proj1 (Nat.eqb_eq _ _) Esite;
    rectangular_candidate_shape:=proj1 (structured_region_equalb_spec _ _) Eshape|}).
Defined.
Theorem checked_rectangular_mapping_retains_source : forall base site original candidate
  (checked:checked_rectangular_decoded_mapping base site original candidate),
  let description:=serial_rectangular_data _ _ (rectangular_original_form _ _ _ _ checked) in let row:=rectangular_row description in
  original=described_rectangular_region description /\
  candidate=rectangular_mapped_region (rectangular_prefix description) base (rectangular_rows description) (rectangular_row_induction description)
    (rectangular_setup row) (rectangular_columns row) (rectangular_column_induction row) (rectangular_body row).
Proof.
  intros base site original candidate checked;split.
  - exact (serial_rectangular_shape _ _ (rectangular_original_form _ _ _ _ checked)).
  - exact (rectangular_candidate_shape _ _ _ _ checked).
Qed.
