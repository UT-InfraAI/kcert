(** * Recompute mapped-loop structure from the current decoded source.
    The description recognizes one-dimensional owner and stride arithmetic.
    It retains the original common prefix and scalar source body. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence execution.StructuredEquality mapping.SerialElementwiseForm.
From Kcert.Forms.loop_parallelize Require Import Decoded.
Import ListNotations.

Record vector_mapped_description := {
  vector_common_prefix:list structured_instruction;
  vector_mapping_base:nat;
  vector_original_upper:nat;
  vector_original_induction:nat;
  vector_original_body:structured_region
}.
Definition vector_described_mapped_region description :=
  parallel_prepend (vector_common_prefix description)
    (parallel_decoded_mapping (vector_mapping_base description) (vector_original_upper description)
      (vector_original_induction description) (vector_original_body description) (RegionEnd ReturnExit [])).
Fixpoint vector_take_instructions count region := match count with
  | O=>Some ([],region)
  | S remaining=>match region with
    | RegionDo instruction following=>match vector_take_instructions remaining following with
      | Some (prefix,last)=>Some (instruction::prefix,last) | None=>None end
    | _=>None end end.
Theorem vector_take_instructions_sound : forall count region prefix following,
  vector_take_instructions count region=Some (prefix,following) ->
  region=parallel_prepend prefix following /\ List.length prefix=count.
Proof.
  induction count as [|count IH];intros region prefix following E.
  - cbn [vector_take_instructions] in E;inversion E;subst;auto.
  - destruct region as [kind ids|instruction rest];[discriminate|].
    cbn [vector_take_instructions] in E;destruct (vector_take_instructions count rest) as [[tail last]|] eqn:Etail;[|discriminate].
    inversion E;subst prefix last;destruct (IH rest tail following Etail) as [Erest Hlength].
    split;[cbn [parallel_prepend fold_right];rewrite Erest;reflexivity|cbn;rewrite Hlength;reflexivity].
Qed.
Definition vector_instruction_equalb first second := if structured_instruction_eq_dec first second then true else false.
Theorem vector_instruction_equalb_spec : forall first second,vector_instruction_equalb first second=true <-> first=second.
Proof. intros;unfold vector_instruction_equalb;destruct (structured_instruction_eq_dec first second);intuition discriminate. Qed.
Fixpoint vector_instruction_list_equalb first second := match first,second with
  | [],[]=>true
  | head::tail,other::rest=>vector_instruction_equalb head other && vector_instruction_list_equalb tail rest
  | _,_=>false end.
Theorem vector_instruction_list_equalb_spec : forall first second,vector_instruction_list_equalb first second=true <-> first=second.
Proof.
  induction first as [|head tail IH];intros [|other rest];cbn;try (split;congruence).
  rewrite Bool.andb_true_iff,vector_instruction_equalb_spec,IH;split;[intros [-> ->];reflexivity|intros E;inversion E;auto].
Qed.
Definition vector_describe_mapping region := match region with
  | RegionDo (GpuIdentityInstruction base _ _) _=>match vector_take_instructions 7 region with
    | Some (prefix,RegionDo (ForInstruction lower upper stride induction [] [] [] [] body) (RegionEnd ReturnExit []))=>
        if vector_instruction_list_equalb prefix (parallel_decoded_generated base) &&
          Nat.eqb lower (base+5)%nat && Nat.eqb stride (base+6)%nat then
          Some {|vector_common_prefix:=[];vector_mapping_base:=base;vector_original_upper:=upper;
            vector_original_induction:=induction;vector_original_body:=body|} else None
    | _=>None end
  | _=>None end.
Definition vector_prepend_description instruction description :=
  {|vector_common_prefix:=instruction::vector_common_prefix description;vector_mapping_base:=vector_mapping_base description;
    vector_original_upper:=vector_original_upper description;vector_original_induction:=vector_original_induction description;
    vector_original_body:=vector_original_body description|}.
Fixpoint vector_describe_mapped region := match region with
  | RegionDo instruction following=>if scalar_prefix_instructionb instruction then
      match vector_describe_mapped following with Some description=>Some (vector_prepend_description instruction description) | None=>None end
    else vector_describe_mapping region
  | _=>None end.

Theorem vector_describe_mapping_sound : forall region description,
  vector_describe_mapping region=Some description -> region=vector_described_mapped_region description.
Proof.
  intros [kind ids|instruction following] description E;[discriminate|].
  destruct instruction;try discriminate.
  unfold vector_describe_mapping in E.
  destruct (vector_take_instructions 7 (RegionDo (GpuIdentityInstruction result operation operands) following))
    as [[prefix rest]|] eqn:Eprefix;[|discriminate].
  destruct rest as [kind ids|head tail];[discriminate|];destruct head;try discriminate.
  destruct arguments,initial,results,types;try discriminate;destruct tail as [kind ids|next tail];try discriminate.
  destruct kind,ids;try discriminate.
  destruct (vector_instruction_list_equalb prefix (parallel_decoded_generated result) &&
    Nat.eqb lower (result+5)%nat && Nat.eqb step (result+6)%nat) eqn:Echeck;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Echeck;destruct Echeck as [[Egenerated Elower] Estride].
  apply vector_instruction_list_equalb_spec in Egenerated;apply Nat.eqb_eq in Elower,Estride.
  inversion E;subst description lower step;destruct (vector_take_instructions_sound _ _ _ _ Eprefix) as [Eregion Hlength].
  rewrite Egenerated in Eregion;exact Eregion.
Qed.
Theorem vector_describe_mapped_sound : forall region description,
  vector_describe_mapped region=Some description -> region=vector_described_mapped_region description.
Proof.
  induction region as [kind ids|instruction following IH];intros description E;[discriminate|].
  cbn [vector_describe_mapped] in E;destruct (scalar_prefix_instructionb instruction) eqn:Ep.
  - destruct (vector_describe_mapped following) as [tail|] eqn:Etail;[|discriminate].
    inversion E;subst description;unfold vector_described_mapped_region,vector_prepend_description;
      cbn [vector_common_prefix vector_mapping_base vector_original_upper vector_original_induction vector_original_body parallel_prepend fold_right].
    rewrite (IH tail eq_refl);reflexivity.
  - apply vector_describe_mapping_sound;exact E.
Qed.
Definition vector_mapped_description_check description :=
  forallb (bounded_scalar_prefix_instructionb (vector_mapping_base description)) (vector_common_prefix description) &&
  Nat.ltb (vector_original_upper description) (vector_mapping_base description) &&
  Nat.ltb (vector_original_induction description) (vector_mapping_base description) &&
  bounded_elementwise_regionb (vector_mapping_base description) (vector_original_body description).
Record checked_vector_mapped_form region := {
  vector_mapped_data:vector_mapped_description;
  vector_mapped_shape:region=vector_described_mapped_region vector_mapped_data;
  vector_mapped_checked:vector_mapped_description_check vector_mapped_data=true
}.
Definition certify_vector_mapped_form region : option (checked_vector_mapped_form region).
Proof.
  destruct (vector_describe_mapped region) as [description|] eqn:E;[|exact None].
  destruct (vector_mapped_description_check description) eqn:Echeck;[|exact None].
  exact (Some {|vector_mapped_data:=description;vector_mapped_shape:=vector_describe_mapped_sound _ _ E;
    vector_mapped_checked:=Echeck|}).
Defined.
