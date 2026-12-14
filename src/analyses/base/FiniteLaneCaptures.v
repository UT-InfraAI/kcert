(** Lane-varying integer captures come from the actual source root literals.
    A finite family check binds every source identity to its lane formula. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.execution Require Import IterationFootprints.
Import ListNotations.
Open Scope Z_scope.

Definition scalar_literal_binding instruction:=match instruction with
 |ScalarInstruction id operation[]=>match scalar_instruction operation with
   |Constant value=>Some(id,scalar_result operation,value)|_=>None end
 |_=>None end.
Fixpoint scalar_prefix_literals prefix:=match prefix with
 |[]=>[]|instruction::following=>match scalar_literal_binding instruction with
   |Some binding=>binding::scalar_prefix_literals following|None=>scalar_prefix_literals following end end.
Lemma scalar_literal_binding_runtime:forall iw context instruction first second id ty value,
 scalar_literal_binding instruction=Some(id,ty,value)->eval_pure_instruction iw context instruction first=Returned second->
 second id=Some(ScalarBinding(make_bits iw ty value)).
Proof.
 intros iw context instruction first second id ty value Literal Run.
 destruct instruction;try discriminate;destruct operands;[|discriminate].
 unfold scalar_literal_binding in Literal.
 destruct(scalar_instruction operation)eqn:Code;try discriminate.
 injection Literal as <- <- <-.
 unfold eval_pure_instruction in Run.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution lookup_scalars]in Run;try discriminate.
 unfold eval_scalar in Run.
 destruct(validate_scalar_operation iw operation);[|discriminate].
 destruct(scalar_arguments_check iw(scalar_operands operation)[]);[|discriminate].
 unfold eval_scalar_payload in Run;rewrite Code in Run;cbn[bind_execution pack_scalar]in Run.
 eapply bind_fresh_lookup;exact Run.
Qed.
Theorem scalar_prefix_literal_runtime:forall prefix iw context first second id ty value,
 In(id,ty,value)(scalar_prefix_literals prefix)->eval_pure_prefix iw context prefix first=Returned second->
 second id=Some(ScalarBinding(make_bits iw ty value)).
Proof.
 induction prefix as[|instruction following IH];intros iw context first second id ty value Inside Run;[contradiction|].
 cbn[eval_pure_prefix]in Run.
 destruct(eval_pure_instruction iw context instruction first)as[local|reason| |reason|reason]eqn:Head;
 cbn[bind_execution]in Run;try discriminate.
 cbn[scalar_prefix_literals]in Inside;destruct(scalar_literal_binding instruction)as[[[result result_type]bits]|]eqn:Literal.
 - destruct Inside as[Same|Inside].
   + injection Same as <- <- <-.
     eapply pure_prefix_preserves_existing;[exact Run|eapply scalar_literal_binding_runtime;[exact Literal|exact Head]].
   + eapply IH;[exact Inside|exact Run].
 - eapply IH;[exact Inside|exact Run].
Qed.
Record lane_capture_formula:={capture_scale:Z;capture_divisor:Z;capture_offset:Z}.
Definition lane_capture_value formula lane:=capture_scale formula*(Z.of_nat lane/capture_divisor formula)+capture_offset formula.
Definition source_lane_literalb root ty id value:=existsb(fun binding=>
 Nat.eqb id(fst(fst binding))&&scalar_type_eqb ty(snd(fst binding))&&Z.eqb value(snd binding))(scalar_prefix_literals root).
Lemma source_lane_literalb_sound:forall root ty id value,
 source_lane_literalb root ty id value=true->In(id,ty,value)(scalar_prefix_literals root).
Proof.
 intros root ty id value Checked;unfold source_lane_literalb in Checked.
 apply existsb_exists in Checked as[[[other other_ty]other_value][Inside Same]].
 cbn in Same;repeat rewrite Bool.andb_true_iff in Same;destruct Same as[[Identity TySame]Value].
 apply Nat.eqb_eq in Identity;apply scalar_type_eqb_spec in TySame;apply Z.eqb_eq in Value;subst;exact Inside.
Qed.
Definition lane_literal_familyb iw root ty ids formula count:=
 (0<?capture_divisor formula)&&(0<=?capture_scale formula)&&(0<=?capture_offset formula)&&
 Nat.eqb(length ids)count&&
 forallb(fun lane=>match nth_error ids lane with
   |Some id=>source_lane_literalb root ty id(lane_capture_value formula lane)&&
     value_wfb iw(Bits ty(lane_capture_value formula lane))
   |None=>false end)(seq 0 count).
Record checked_lane_literal_family iw root ty ids formula count:={
 lane_literal_family_checked:lane_literal_familyb iw root ty ids formula count=true
}.
Definition certify_lane_literal_family iw root ty ids formula count:
 option(checked_lane_literal_family iw root ty ids formula count).
Proof.
 destruct(lane_literal_familyb iw root ty ids formula count)eqn:Checked;
 [exact(Some{|lane_literal_family_checked:=Checked|})|exact None].
Defined.
Theorem checked_lane_literal_actual_source:forall iw root ty ids formula count
 (checked:checked_lane_literal_family iw root ty ids formula count)context first second lane id,
 (lane<count)%nat->nth_error ids lane=Some id->eval_pure_prefix iw context root first=Returned second->
 second id=Some(ScalarBinding(Bits ty(lane_capture_value formula lane))).
Proof.
 intros iw root ty ids formula count checked context first second lane id Lane Identity Run.
 pose proof(lane_literal_family_checked _ _ _ _ _ _ checked)as Checked.
 unfold lane_literal_familyb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[Divisor Scale]Offset]Length]Lanes].
 apply forallb_forall with(x:=lane)in Lanes;[|apply in_seq;lia].
 rewrite Identity in Lanes;apply Bool.andb_true_iff in Lanes as[Literal Bits].
 pose proof(scalar_prefix_literal_runtime root iw context first second id ty(lane_capture_value formula lane)
   (source_lane_literalb_sound _ _ _ _ Literal)Run)as Value.
 unfold make_bits in Value;rewrite normalize_bits_small in Value;[exact Value|exact(proj1(value_wfb_spec iw(Scalar.Bits ty(lane_capture_value formula lane)))Bits)].
Qed.
