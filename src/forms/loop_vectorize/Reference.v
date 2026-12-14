(** * Reconstruct a sequential reference from the current mapped source AST.
    Original common constants select zero-based unit-step execution.
    The same checked caller facts certify the reference body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import prefix.ConstantPrefixBindings execution.IterationControl mapping.SerialElementwiseForm admission.SourceAdmission execution.StructuredEquality.
From Kcert.Forms.loop_vectorize Require Import Description.
Import ListNotations.
Open Scope Z_scope.

Definition vector_find_common_constant description value:=
  match find (fun pair=>Z.eqb (snd pair) value) (index_prefix_constants (vector_common_prefix description)) with
  | Some selected=>Some (fst selected) | None=>None end.
Theorem vector_find_common_constant_present : forall description value id,
  vector_find_common_constant description value=Some id ->
  prefix_has_index_constant (vector_common_prefix description) id value=true.
Proof.
  intros description value id E;unfold vector_find_common_constant in E.
  destruct (find _ _) as [[other bits]|] eqn:Efind;[|discriminate];inversion E;subst id.
  destruct (find_some _ _ Efind) as [Hin Evalue];cbn in Evalue;apply Z.eqb_eq in Evalue;subst bits.
  unfold prefix_has_index_constant;apply existsb_exists;exists (other,value);split;[exact Hin|cbn;rewrite Nat.eqb_refl,Z.eqb_refl;reflexivity].
Qed.
Definition vector_serial_reference_region description lower step:=iteration_prefix_region (vector_common_prefix description)
  lower (vector_original_upper description) step (vector_original_induction description) (vector_original_body description).
Definition vector_serial_reference_description description lower step :=
  {|elementwise_prefix:=vector_common_prefix description;elementwise_lower:=lower;
    elementwise_upper:=vector_original_upper description;elementwise_step:=step;
    elementwise_induction:=vector_original_induction description;elementwise_body:=vector_original_body description|}.
Definition vector_reference_description_check (actual expected:serial_elementwise_description) :=
  vector_instruction_list_equalb (elementwise_prefix actual) (elementwise_prefix expected) &&
  Nat.eqb (elementwise_lower actual) (elementwise_lower expected) &&
  Nat.eqb (elementwise_upper actual) (elementwise_upper expected) &&
  Nat.eqb (elementwise_step actual) (elementwise_step expected) &&
  Nat.eqb (elementwise_induction actual) (elementwise_induction expected) &&
  structured_region_equalb (elementwise_body actual) (elementwise_body expected).
Theorem vector_reference_description_exact : forall actual expected,
  vector_reference_description_check actual expected=true -> actual=expected.
Proof.
  intros [prefix lower upper step induction body] [eprefix elower eupper estep einduction ebody] E.
  unfold vector_reference_description_check in E;cbn in E.
  repeat rewrite Bool.andb_true_iff in E.
  destruct E as [[[[[Eprefix Elower] Eupper] Estep] Einduction] Ebody].
  apply vector_instruction_list_equalb_spec in Eprefix;apply Nat.eqb_eq in Elower,Eupper,Estep,Einduction;
    apply structured_region_equalb_spec in Ebody;subst;reflexivity.
Qed.
Record checked_vector_reference iw cfg schema parameters description := {
  vector_reference_lower:nat;
  vector_reference_step:nat;
  vector_reference_zero:vector_find_common_constant description 0=Some vector_reference_lower;
  vector_reference_one:vector_find_common_constant description 1=Some vector_reference_step;
  vector_reference_form:checked_serial_elementwise_form (vector_mapping_base description)
    (vector_serial_reference_region description vector_reference_lower vector_reference_step);
  vector_reference_data:serial_elementwise_data _ _ vector_reference_form=
    vector_serial_reference_description description vector_reference_lower vector_reference_step;
  vector_reference_execution:checked_source_execution iw cfg schema parameters
    (vector_serial_reference_region description vector_reference_lower vector_reference_step)
}.
Definition certify_vector_reference iw cfg schema parameters description : option (checked_vector_reference iw cfg schema parameters description).
Proof.
  destruct (vector_find_common_constant description 0) as [lower|] eqn:Ezero;[|exact None].
  destruct (vector_find_common_constant description 1) as [step|] eqn:Eone;[|exact None].
  destruct (certify_serial_elementwise_form (vector_mapping_base description) (vector_serial_reference_region description lower step))
    as [form|];[|exact None].
  destruct (vector_reference_description_check (serial_elementwise_data _ _ form)
    (vector_serial_reference_description description lower step)) eqn:Eform;[|exact None].
  destruct (certify_source_execution iw cfg schema parameters (vector_serial_reference_region description lower step))
    as [execution|];[|exact None].
  exact (Some {|vector_reference_lower:=lower;vector_reference_step:=step;vector_reference_zero:=Ezero;vector_reference_one:=Eone;
    vector_reference_form:=form;vector_reference_data:=vector_reference_description_exact _ _ Eform;vector_reference_execution:=execution|}).
Defined.
