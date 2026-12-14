(** * Checked serial elementwise structure and exact original identity bounds. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence prefix.PurePrefixCorrespondence prefix.ConstantPrefixBindings execution.IterationControl.
Import ListNotations.
Open Scope Z_scope.

Record serial_elementwise_description := {
  elementwise_prefix:list structured_instruction;
  elementwise_lower:nat;
  elementwise_upper:nat;
  elementwise_step:nat;
  elementwise_induction:nat;
  elementwise_body:structured_region;
}.
Definition scalar_prefix_instructionb instruction := match instruction with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _=>true | _=>false end.
Definition prepend_elementwise_description instruction description :=
  {|elementwise_prefix:=instruction::elementwise_prefix description;
    elementwise_lower:=elementwise_lower description;elementwise_upper:=elementwise_upper description;
    elementwise_step:=elementwise_step description;elementwise_induction:=elementwise_induction description;
    elementwise_body:=elementwise_body description|}.
Fixpoint describe_serial_elementwise region := match region with
  | RegionEnd _ _=>None
  | RegionDo instruction following=>if scalar_prefix_instructionb instruction then
      match describe_serial_elementwise following with Some description=>Some (prepend_elementwise_description instruction description) | None=>None end
    else match instruction,following with
      | ForInstruction lower upper step induction [] [] [] [] body,RegionEnd ReturnExit []=>
          Some {|elementwise_prefix:=[];elementwise_lower:=lower;elementwise_upper:=upper;elementwise_step:=step;
            elementwise_induction:=induction;elementwise_body:=body|}
      | _,_=>None end end.
Definition described_elementwise_region description := iteration_prefix_region (elementwise_prefix description)
  (elementwise_lower description) (elementwise_upper description) (elementwise_step description)
  (elementwise_induction description) (elementwise_body description).
Theorem describe_serial_elementwise_sound : forall region description,
  describe_serial_elementwise region=Some description -> region=described_elementwise_region description.
Proof.
  induction region as [kind ids|instruction following IH];intros description E;[discriminate|].
  cbn [describe_serial_elementwise] in E;destruct (scalar_prefix_instructionb instruction) eqn:Ep.
  - destruct (describe_serial_elementwise following) as [tail|] eqn:Et;[|discriminate].
    inversion E;subst description;unfold described_elementwise_region,prepend_elementwise_description,iteration_prefix_region;
      cbn [elementwise_prefix elementwise_lower elementwise_upper elementwise_step elementwise_induction elementwise_body fold_right].
    rewrite (IH _ eq_refl);reflexivity.
  - destruct instruction;try discriminate.
    destruct arguments,initial,results,types;try discriminate;destruct following as [kind ids|next following];try discriminate.
    destruct kind,ids;try discriminate;inversion E;subst;reflexivity.
Qed.
Definition serial_elementwise_description_check bound description :=
  forallb (bounded_scalar_prefix_instructionb bound) (elementwise_prefix description) &&
  forallb (fun id=>Nat.ltb id bound)
    [elementwise_lower description;elementwise_upper description;elementwise_step description;elementwise_induction description] &&
  bounded_elementwise_regionb bound (elementwise_body description) &&
  prefix_has_index_constant (elementwise_prefix description) (elementwise_lower description) 0 &&
  prefix_has_index_constant (elementwise_prefix description) (elementwise_step description) 1.
Record checked_serial_elementwise_form bound region := {
  serial_elementwise_data:serial_elementwise_description;
  serial_elementwise_shape:region=described_elementwise_region serial_elementwise_data;
  serial_elementwise_checked:serial_elementwise_description_check bound serial_elementwise_data=true;
}.
Definition certify_serial_elementwise_form bound region : option (checked_serial_elementwise_form bound region).
Proof.
  destruct (describe_serial_elementwise region) as [description|] eqn:E;[|exact None].
  destruct (serial_elementwise_description_check bound description) eqn:H;[|exact None].
  exact (Some {|serial_elementwise_data:=description;serial_elementwise_shape:=describe_serial_elementwise_sound _ _ E;
    serial_elementwise_checked:=H|}).
Defined.
Theorem checked_serial_elementwise_bounds : forall bound region (checked:checked_serial_elementwise_form bound region),
  forallb (bounded_scalar_prefix_instructionb bound) (elementwise_prefix (serial_elementwise_data _ _ checked))=true /\
  identities_below bound [elementwise_lower (serial_elementwise_data _ _ checked);elementwise_upper (serial_elementwise_data _ _ checked);
    elementwise_step (serial_elementwise_data _ _ checked);elementwise_induction (serial_elementwise_data _ _ checked)] /\
  bounded_elementwise_region bound (elementwise_body (serial_elementwise_data _ _ checked)) /\
  prefix_has_index_constant (elementwise_prefix (serial_elementwise_data _ _ checked)) (elementwise_lower (serial_elementwise_data _ _ checked)) 0=true /\
  prefix_has_index_constant (elementwise_prefix (serial_elementwise_data _ _ checked)) (elementwise_step (serial_elementwise_data _ _ checked)) 1=true.
Proof.
  intros bound region checked;pose proof (serial_elementwise_checked _ _ checked) as H;unfold serial_elementwise_description_check in H.
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[[[Hprefix Hids] Hbody] Hzero] Hone].
  split;[exact Hprefix|];split.
  - apply Forall_forall;intros id Hin;apply forallb_forall with (x:=id) in Hids;[apply Nat.ltb_lt;exact Hids|exact Hin].
  - split;[apply bounded_elementwise_regionb_sound;exact Hbody|auto].
Qed.
