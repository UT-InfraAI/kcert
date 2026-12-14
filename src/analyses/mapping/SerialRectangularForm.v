(** * Checked source structure for rectangular nested-loop mapping.
    The source supplies a scalar prefix, readonly row setup, and a straight
    element body. Both loops use the same zero and unit-step bindings. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.PurePrefixFreshness prefix.ConstantPrefixBindings execution.IterationControl readonly.ReadonlySetup mapping.NestedRowExecution mapping.SerialElementwiseForm.
Import ListNotations.
Open Scope Z_scope.
Record rectangular_row_description := {
  rectangular_setup:list structured_instruction;
  rectangular_inner_lower:nat;
  rectangular_columns:nat;
  rectangular_inner_step:nat;
  rectangular_column_induction:nat;
  rectangular_body:structured_region;
}.
Definition prepend_rectangular_setup instruction row :=
  {|rectangular_setup:=instruction::rectangular_setup row;rectangular_inner_lower:=rectangular_inner_lower row;
    rectangular_columns:=rectangular_columns row;rectangular_inner_step:=rectangular_inner_step row;
    rectangular_column_induction:=rectangular_column_induction row;rectangular_body:=rectangular_body row|}.
Fixpoint describe_rectangular_row region := match region with
  | RegionEnd _ _=>None
  | RegionDo instruction following=>if readonly_setup_instructionb instruction then
      match describe_rectangular_row following with Some row=>Some (prepend_rectangular_setup instruction row) | None=>None end
    else match instruction,following with
      | ForInstruction lower upper step induction [] [] [] [] body,RegionEnd YieldExit []=>
          Some {|rectangular_setup:=[];rectangular_inner_lower:=lower;rectangular_columns:=upper;rectangular_inner_step:=step;
            rectangular_column_induction:=induction;rectangular_body:=body|}
      | _,_=>None end end.
Definition described_rectangular_row row := readonly_row_region (rectangular_setup row) (rectangular_inner_lower row)
  (rectangular_columns row) (rectangular_inner_step row) (rectangular_column_induction row) (rectangular_body row).
Theorem describe_rectangular_row_sound : forall region row,
  describe_rectangular_row region=Some row -> region=described_rectangular_row row.
Proof.
  induction region as [kind ids|instruction following IH];intros row E;[discriminate|].
  cbn [describe_rectangular_row] in E;destruct (readonly_setup_instructionb instruction) eqn:Ep.
  - destruct (describe_rectangular_row following) as [tail|] eqn:Et;[|discriminate].
    inversion E;subst row;unfold described_rectangular_row,prepend_rectangular_setup,readonly_row_region;
      cbn [rectangular_setup rectangular_inner_lower rectangular_columns rectangular_inner_step rectangular_column_induction rectangular_body fold_right].
    rewrite (IH _ eq_refl);reflexivity.
  - destruct instruction;try discriminate.
    destruct arguments,initial,results,types;try discriminate;destruct following as [kind ids|next following];try discriminate.
    destruct kind,ids;try discriminate;inversion E;subst;reflexivity.
Qed.
Record serial_rectangular_description := {
  rectangular_prefix:list structured_instruction;
  rectangular_lower:nat;
  rectangular_rows:nat;
  rectangular_step:nat;
  rectangular_row_induction:nat;
  rectangular_row:rectangular_row_description;
}.
Definition prepend_rectangular_prefix instruction description :=
  {|rectangular_prefix:=instruction::rectangular_prefix description;rectangular_lower:=rectangular_lower description;
    rectangular_rows:=rectangular_rows description;rectangular_step:=rectangular_step description;
    rectangular_row_induction:=rectangular_row_induction description;rectangular_row:=rectangular_row description|}.
Fixpoint describe_serial_rectangular region := match region with
  | RegionEnd _ _=>None
  | RegionDo instruction following=>if scalar_prefix_instructionb instruction then
      match describe_serial_rectangular following with Some description=>Some (prepend_rectangular_prefix instruction description) | None=>None end
    else match instruction,following with
      | ForInstruction lower upper step induction [] [] [] [] body,RegionEnd ReturnExit []=>
          match describe_rectangular_row body with
          | Some row=>Some {|rectangular_prefix:=[];rectangular_lower:=lower;rectangular_rows:=upper;rectangular_step:=step;
              rectangular_row_induction:=induction;rectangular_row:=row|}
          | None=>None end
      | _,_=>None end end.
Definition described_rectangular_region description := iteration_prefix_region (rectangular_prefix description)
  (rectangular_lower description) (rectangular_rows description) (rectangular_step description) (rectangular_row_induction description)
  (described_rectangular_row (rectangular_row description)).
Theorem describe_serial_rectangular_sound : forall region description,
  describe_serial_rectangular region=Some description -> region=described_rectangular_region description.
Proof.
  induction region as [kind ids|instruction following IH];intros description E;[discriminate|].
  cbn [describe_serial_rectangular] in E;destruct (scalar_prefix_instructionb instruction) eqn:Ep.
  - destruct (describe_serial_rectangular following) as [tail|] eqn:Et;[|discriminate].
    inversion E;subst description;unfold described_rectangular_region,prepend_rectangular_prefix,iteration_prefix_region;
      cbn [rectangular_prefix rectangular_lower rectangular_rows rectangular_step rectangular_row_induction rectangular_row fold_right].
    rewrite (IH _ eq_refl);reflexivity.
  - destruct instruction;try discriminate.
    destruct arguments,initial,results,types;try discriminate;destruct following as [kind ids|next following];try discriminate.
    destruct kind,ids;try discriminate.
    destruct (describe_rectangular_row body) as [row|] eqn:Er;[|discriminate].
    inversion E;subst description;cbn [described_rectangular_region iteration_prefix_region fold_right];
      rewrite (describe_rectangular_row_sound _ _ Er);reflexivity.
Qed.
Definition prefix_identity_frameb id instruction := match pure_instruction_result instruction with
  | Some result=>negb (Nat.eqb result id) | None=>false end.
Lemma prefix_identity_frameb_sound : forall id prefix,
  forallb (prefix_identity_frameb id) prefix=true -> Forall (fun instruction=>pure_instruction_result instruction<>Some id) prefix.
Proof.
  intros id prefix H;apply Forall_forall;intros instruction Hin.
  apply forallb_forall with (x:=instruction) in H;[|exact Hin].
  unfold prefix_identity_frameb in H;destruct (pure_instruction_result instruction) as [result|] eqn:Er;[|discriminate].
  apply Bool.negb_true_iff in H;apply Nat.eqb_neq in H;congruence.
Qed.
Definition serial_rectangular_description_check bound description :=
  let row:=rectangular_row description in
  forallb (bounded_scalar_prefix_instructionb bound) (rectangular_prefix description) &&
  forallb (fun id=>Nat.ltb id bound) [rectangular_lower description;rectangular_rows description;rectangular_step description;
    rectangular_row_induction description;rectangular_columns row;rectangular_column_induction row] &&
  Nat.eqb (rectangular_inner_lower row) (rectangular_lower description) && Nat.eqb (rectangular_inner_step row) (rectangular_step description) &&
  negb (Nat.eqb (rectangular_row_induction description) (rectangular_column_induction row)) &&
  forallb readonly_setup_instructionb (rectangular_setup row) && forallb (bounded_elementwise_instructionb bound) (rectangular_setup row) &&
  forallb (readonly_setup_frames_id (rectangular_column_induction row)) (rectangular_setup row) &&
  forallb (prefix_identity_frameb (rectangular_row_induction description)) (rectangular_prefix description) &&
  forallb (prefix_identity_frameb (rectangular_column_induction row)) (rectangular_prefix description) &&
  bounded_elementwise_regionb bound (rectangular_body row) &&
  prefix_has_index_constant (rectangular_prefix description) (rectangular_lower description) 0 &&
  prefix_has_index_constant (rectangular_prefix description) (rectangular_step description) 1.
Record checked_serial_rectangular_form bound region := {
  serial_rectangular_data:serial_rectangular_description;
  serial_rectangular_shape:region=described_rectangular_region serial_rectangular_data;
  serial_rectangular_checked:serial_rectangular_description_check bound serial_rectangular_data=true;
}.
Definition certify_serial_rectangular_form bound region : option (checked_serial_rectangular_form bound region).
Proof.
  destruct (describe_serial_rectangular region) as [description|] eqn:E;[|exact None].
  destruct (serial_rectangular_description_check bound description) eqn:H;[|exact None].
  exact (Some {|serial_rectangular_data:=description;serial_rectangular_shape:=describe_serial_rectangular_sound _ _ E;
    serial_rectangular_checked:=H|}).
Defined.
Theorem checked_serial_rectangular_components : forall bound region (checked:checked_serial_rectangular_form bound region),
  let description:=serial_rectangular_data _ _ checked in let row:=rectangular_row description in
  forallb (bounded_scalar_prefix_instructionb bound) (rectangular_prefix description)=true /\
  identities_below bound [rectangular_lower description;rectangular_rows description;rectangular_step description;
    rectangular_row_induction description;rectangular_columns row;rectangular_column_induction row] /\
  rectangular_inner_lower row=rectangular_lower description /\ rectangular_inner_step row=rectangular_step description /\
  rectangular_row_induction description<>rectangular_column_induction row /\
  forallb readonly_setup_instructionb (rectangular_setup row)=true /\
  forallb (bounded_elementwise_instructionb bound) (rectangular_setup row)=true /\
  forallb (readonly_setup_frames_id (rectangular_column_induction row)) (rectangular_setup row)=true /\
  Forall (fun instruction=>pure_instruction_result instruction<>Some (rectangular_row_induction description)) (rectangular_prefix description) /\
  Forall (fun instruction=>pure_instruction_result instruction<>Some (rectangular_column_induction row)) (rectangular_prefix description) /\
  bounded_elementwise_region bound (rectangular_body row) /\
  prefix_has_index_constant (rectangular_prefix description) (rectangular_lower description) 0=true /\
  prefix_has_index_constant (rectangular_prefix description) (rectangular_step description) 1=true.
Proof.
  intros bound region checked;pose proof (serial_rectangular_checked _ _ checked) as H;unfold serial_rectangular_description_check in H.
  repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[[[[[[[[[[[Hp Hi] Hl] Hs] Hd] Hr] Hb] Hf] Hpr] Hpc] Hbody] Hz] Ho].
  apply Nat.eqb_eq in Hl,Hs;apply Bool.negb_true_iff in Hd;apply Nat.eqb_neq in Hd.
  split;[exact Hp|];split.
  - apply Forall_forall;intros id Hin;apply forallb_forall with (x:=id) in Hi;[apply Nat.ltb_lt;exact Hi|exact Hin].
  - split;[exact Hl|];split;[exact Hs|];split;[exact Hd|];split;[exact Hr|];split;[exact Hb|];split;[exact Hf|];split.
    + apply prefix_identity_frameb_sound;exact Hpr.
    + split;[apply prefix_identity_frameb_sound;exact Hpc|];split;[apply bounded_elementwise_regionb_sound;exact Hbody|auto].
Qed.
Theorem checked_serial_rectangular_canonical_shape : forall bound region (checked:checked_serial_rectangular_form bound region),
  let description:=serial_rectangular_data _ _ checked in let row:=rectangular_row description in
  region=iteration_prefix_region (rectangular_prefix description) (rectangular_lower description) (rectangular_rows description)
    (rectangular_step description) (rectangular_row_induction description)
    (readonly_row_region (rectangular_setup row) (rectangular_lower description) (rectangular_columns row)
      (rectangular_step description) (rectangular_column_induction row) (rectangular_body row)).
Proof.
  intros bound region checked.
  destruct (checked_serial_rectangular_components _ _ checked) as [Hp [Hi [Hl [Hs Hrest]]]].
  transitivity (described_rectangular_region (serial_rectangular_data _ _ checked));[exact (serial_rectangular_shape _ _ checked)|].
  unfold described_rectangular_region,described_rectangular_row;rewrite Hl,Hs;reflexivity.
Qed.
Theorem checked_serial_rectangular_prefix_fresh : forall bound region (checked:checked_serial_rectangular_form bound region) iw context first second,
  first (rectangular_row_induction (serial_rectangular_data _ _ checked))=None ->
  first (rectangular_column_induction (rectangular_row (serial_rectangular_data _ _ checked)))=None ->
  eval_pure_prefix iw context (rectangular_prefix (serial_rectangular_data _ _ checked)) first=Returned second ->
  second (rectangular_row_induction (serial_rectangular_data _ _ checked))=None /\
  second (rectangular_column_induction (rectangular_row (serial_rectangular_data _ _ checked)))=None.
Proof.
  intros bound region checked iw context first second Hr Hc E.
  destruct (checked_serial_rectangular_components _ _ checked) as [_ [_ [_ [_ [_ [_ [_ [_ [Hrow [Hcolumn Hrest]]]]]]]]]].
  split.
  - rewrite (pure_prefix_frames_identity _ _ _ _ _ _ Hrow E);exact Hr.
  - rewrite (pure_prefix_frames_identity _ _ _ _ _ _ Hcolumn E);exact Hc.
Qed.
