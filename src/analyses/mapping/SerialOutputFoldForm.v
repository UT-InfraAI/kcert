(** * A serial rectangular source with readonly folds in its output body.
    The rectangular skeleton retains the shared bound and SSA checks.
    Independent structural queries check the retained output body. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence prefix.PurePrefixCorrespondence prefix.ConstantPrefixBindings prefix.PurePrefixFreshness readonly.ReadonlySetup mapping.SerialRectangularForm execution.StructuredBodyCorrespondence execution.FoldControlOwnership mapping.NestedRowExecution execution.IterationControl.
Import ListNotations.
Open Scope Z_scope.

Definition output_fold_skeleton_description description : serial_rectangular_description :=
  let row:=rectangular_row description in
  {|rectangular_prefix:=rectangular_prefix description;rectangular_lower:=rectangular_lower description;
    rectangular_rows:=rectangular_rows description;rectangular_step:=rectangular_step description;
    rectangular_row_induction:=rectangular_row_induction description;
    rectangular_row:={|rectangular_setup:=rectangular_setup row;rectangular_inner_lower:=rectangular_inner_lower row;
      rectangular_columns:=rectangular_columns row;rectangular_inner_step:=rectangular_inner_step row;
      rectangular_column_induction:=rectangular_column_induction row;rectangular_body:=RegionEnd YieldExit []|}|}.
Record checked_serial_output_fold_form bound region := {
  serial_output_fold_data:serial_rectangular_description;
  serial_output_fold_shape:region=described_rectangular_region serial_output_fold_data;
  serial_output_fold_skeleton_checked:serial_rectangular_description_check bound (output_fold_skeleton_description serial_output_fold_data)=true;
  serial_output_fold_body_bounded:bounded_structured_regionb bound (rectangular_body (rectangular_row serial_output_fold_data))=true;
  serial_output_fold_body_checked:output_iteration_regionb (rectangular_body (rectangular_row serial_output_fold_data))=true;
}.
Definition output_fold_skeleton bound region (checked:checked_serial_output_fold_form bound region) :
  checked_serial_rectangular_form bound (described_rectangular_region (output_fold_skeleton_description (serial_output_fold_data _ _ checked))) :=
  {|serial_rectangular_data:=output_fold_skeleton_description (serial_output_fold_data _ _ checked);
    serial_rectangular_shape:=eq_refl;serial_rectangular_checked:=serial_output_fold_skeleton_checked _ _ checked|}.
Definition certify_serial_output_fold_form bound region : option (checked_serial_output_fold_form bound region).
Proof.
  destruct (describe_serial_rectangular region) as [description|] eqn:E;[|exact None].
  destruct (serial_rectangular_description_check bound (output_fold_skeleton_description description)) eqn:Hshape;[|exact None].
  destruct (bounded_structured_regionb bound (rectangular_body (rectangular_row description))) eqn:Hbounded;[|exact None].
  destruct (output_iteration_regionb (rectangular_body (rectangular_row description))) eqn:Hbody;[|exact None].
  exact (Some {|serial_output_fold_data:=description;serial_output_fold_shape:=describe_serial_rectangular_sound _ _ E;
    serial_output_fold_skeleton_checked:=Hshape;serial_output_fold_body_bounded:=Hbounded;serial_output_fold_body_checked:=Hbody|}).
Defined.
Theorem checked_serial_output_fold_canonical_shape : forall bound region (checked:checked_serial_output_fold_form bound region),
  let description:=serial_output_fold_data _ _ checked in let row:=rectangular_row description in
  region=iteration_prefix_region (rectangular_prefix description) (rectangular_lower description) (rectangular_rows description)
    (rectangular_step description) (rectangular_row_induction description)
    (readonly_row_region (rectangular_setup row) (rectangular_lower description) (rectangular_columns row)
      (rectangular_step description) (rectangular_column_induction row) (rectangular_body row)).
Proof.
  intros bound region checked.
  destruct (checked_serial_rectangular_components _ _ (output_fold_skeleton _ _ checked)) as [Hp [Hi [Hl [Hs Hrest]]]].
  cbn in Hl,Hs.
  transitivity (described_rectangular_region (serial_output_fold_data _ _ checked));[exact (serial_output_fold_shape _ _ checked)|].
  unfold described_rectangular_region,described_rectangular_row;rewrite Hl,Hs;reflexivity.
Qed.
Theorem checked_serial_output_fold_body_context_independent : forall bound region (checked:checked_serial_output_fold_form bound region),
  context_independent_body bound (rectangular_body (rectangular_row (serial_output_fold_data _ _ checked))).
Proof. intros;apply bounded_structured_body_context_independent;exact (serial_output_fold_body_bounded _ _ checked). Qed.

Theorem checked_serial_output_fold_components : forall bound region (checked:checked_serial_output_fold_form bound region),
  let description:=serial_output_fold_data _ _ checked in let row:=rectangular_row description in
  forallb (PurePrefixCorrespondence.bounded_scalar_prefix_instructionb bound) (rectangular_prefix description)=true /\
  BoundedEnvironment.identities_below bound [rectangular_lower description;rectangular_rows description;rectangular_step description;
    rectangular_row_induction description;rectangular_columns row;rectangular_column_induction row] /\
  rectangular_inner_lower row=rectangular_lower description /\ rectangular_inner_step row=rectangular_step description /\
  rectangular_row_induction description<>rectangular_column_induction row /\
  forallb ReadonlySetup.readonly_setup_instructionb (rectangular_setup row)=true /\
  forallb (BodyCorrespondence.bounded_elementwise_instructionb bound) (rectangular_setup row)=true /\
  forallb (ReadonlySetup.readonly_setup_frames_id (rectangular_column_induction row)) (rectangular_setup row)=true /\
  Forall (fun instruction=>PurePrefixCorrespondence.pure_instruction_result instruction<>Some (rectangular_row_induction description)) (rectangular_prefix description) /\
  Forall (fun instruction=>PurePrefixCorrespondence.pure_instruction_result instruction<>Some (rectangular_column_induction row)) (rectangular_prefix description) /\
  context_independent_body bound (rectangular_body row) /\
  prefix_has_index_constant (rectangular_prefix description) (rectangular_lower description) 0=true /\
  prefix_has_index_constant (rectangular_prefix description) (rectangular_step description) 1=true.
Proof.
  intros bound region checked.
  destruct (checked_serial_rectangular_components _ _ (output_fold_skeleton _ _ checked))
    as [Hp [Hi [Hl [Hs [Hd [Hr [Hb [Hf [Hpr [Hpc [Hempty [Hz Ho]]]]]]]]]]]].
  cbn in Hp,Hi,Hl,Hs,Hd,Hr,Hb,Hf,Hpr,Hpc,Hz,Ho.
  split;[exact Hp|];split;[exact Hi|];split;[exact Hl|];split;[exact Hs|];split;[exact Hd|];split;[exact Hr|];split;[exact Hb|];
    split;[exact Hf|];split;[exact Hpr|];split;[exact Hpc|];split;[apply checked_serial_output_fold_body_context_independent|auto].
Qed.

Theorem checked_serial_output_fold_prefix_fresh : forall bound region (checked:checked_serial_output_fold_form bound region) iw context first second,
  first (rectangular_row_induction (serial_output_fold_data _ _ checked))=None ->
  first (rectangular_column_induction (rectangular_row (serial_output_fold_data _ _ checked)))=None ->
  PurePrefix.eval_pure_prefix iw context (rectangular_prefix (serial_output_fold_data _ _ checked)) first=Returned second ->
  second (rectangular_row_induction (serial_output_fold_data _ _ checked))=None /\
  second (rectangular_column_induction (rectangular_row (serial_output_fold_data _ _ checked)))=None.
Proof.
  intros bound region checked iw context first second Hr Hc E.
  exact (checked_serial_rectangular_prefix_fresh _ _ (output_fold_skeleton _ _ checked) iw context first second Hr Hc E).
Qed.
