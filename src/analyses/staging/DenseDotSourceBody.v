(** * Actual FP32 dot bodies retained by the dense staging fragment.
    This is a structural source checker. Its result copies the source operations
    and operand order; it does not equate FMA and separate multiplication/addition. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingCompute FloatingOps StructuredIR.
From Kcert.Analyses Require Import execution.StructuredEquality.
Import ListNotations.
Inductive dense_dot_arithmetic :=
 |DenseDotFMA(result:nat)(mode:floating_rounding)
 |DenseDotMulAdd(product result:nat)(multiply_mode add_mode:floating_rounding).
Definition dense_dot_arithmetic_region carry a b form:=match form with
 |DenseDotFMA result mode=>RegionDo(FloatingInstruction result(FloatFMA Binary32 mode)[a;b;carry])
   (RegionEnd YieldExit[result])
 |DenseDotMulAdd product result multiply_mode add_mode=>
   RegionDo(FloatingInstruction product(FloatBinary Binary32 multiply_mode ComputeMultiply)[a;b])
    (RegionDo(FloatingInstruction result(FloatBinary Binary32 add_mode ComputeAdd)[carry;product])
     (RegionEnd YieldExit[result]))end.
Definition dense_dot_arithmetic_candidate suffix:=match suffix with
 |RegionDo(FloatingInstruction result(FloatFMA Binary32 mode)_)_=>Some(DenseDotFMA result mode)
 |RegionDo(FloatingInstruction product(FloatBinary Binary32 multiply_mode ComputeMultiply)_)
   (RegionDo(FloatingInstruction result(FloatBinary Binary32 add_mode ComputeAdd)_)_)=>
    Some(DenseDotMulAdd product result multiply_mode add_mode)
 |_=>None end.
Definition derive_dense_dot_arithmetic carry a b suffix:=match dense_dot_arithmetic_candidate suffix with
 |Some form=>if structured_region_equalb suffix(dense_dot_arithmetic_region carry a b form)then Some form else None
 |None=>None end.
Lemma derive_dense_dot_arithmetic_shape : forall carry a b suffix form,
 derive_dense_dot_arithmetic carry a b suffix=Some form->suffix=dense_dot_arithmetic_region carry a b form.
Proof.
 intros carry a b suffix form Derived;unfold derive_dense_dot_arithmetic in Derived.
 destruct(dense_dot_arithmetic_candidate suffix)as[candidate|];[|discriminate].
 destruct(structured_region_equalb suffix(dense_dot_arithmetic_region carry a b candidate))eqn:Shape;[|discriminate].
 injection Derived as <-;apply structured_region_equalb_spec;exact Shape.
Qed.
Record dense_dot_source_body := {
 dot_source_prefix:list structured_instruction;
 dot_source_a_value:nat;dot_source_a_view:nat;dot_source_a_index:nat;
 dot_source_b_value:nat;dot_source_b_view:nat;dot_source_b_index:nat;
 dot_source_arithmetic:dense_dot_arithmetic
}.
Definition described_dense_dot_body carry description:=
 fold_right RegionDo
  (RegionDo(LoadInstruction(dot_source_a_value description)(dot_source_a_view description)[dot_source_a_index description])
   (RegionDo(LoadInstruction(dot_source_b_value description)(dot_source_b_view description)[dot_source_b_index description])
    (dense_dot_arithmetic_region carry(dot_source_a_value description)(dot_source_b_value description)(dot_source_arithmetic description))))
  (dot_source_prefix description).
Definition prepend_dense_dot_source instruction description:=
 {|dot_source_prefix:=instruction::dot_source_prefix description;
 dot_source_a_value:=dot_source_a_value description;dot_source_a_view:=dot_source_a_view description;dot_source_a_index:=dot_source_a_index description;
 dot_source_b_value:=dot_source_b_value description;dot_source_b_view:=dot_source_b_view description;dot_source_b_index:=dot_source_b_index description;
 dot_source_arithmetic:=dot_source_arithmetic description|}.
Fixpoint derive_dense_dot_source_body carry body:option dense_dot_source_body:=match body with
 |RegionDo(ScalarInstruction result operation operands)following=>
  if scalar_type_eqb(scalar_result operation)Index then
   match derive_dense_dot_source_body carry following with
   |Some description=>Some(prepend_dense_dot_source(ScalarInstruction result operation operands)description)|None=>None end
  else None
 |RegionDo(LoadInstruction a_value a_view[a_index])
   (RegionDo(LoadInstruction b_value b_view[b_index])suffix)=>
  match derive_dense_dot_arithmetic carry a_value b_value suffix with
  |Some arithmetic=>Some{|dot_source_prefix:=[];dot_source_a_value:=a_value;dot_source_a_view:=a_view;dot_source_a_index:=a_index;
   dot_source_b_value:=b_value;dot_source_b_view:=b_view;dot_source_b_index:=b_index;dot_source_arithmetic:=arithmetic|}
  |None=>None end
 |_=>None end.
Theorem derive_dense_dot_source_body_shape : forall body carry description,
 derive_dense_dot_source_body carry body=Some description->body=described_dense_dot_body carry description.
Proof.
 fix IH 1;intros body carry description Derived.
 destruct body as[kind ids|instruction following];[discriminate|].
 destruct instruction as[result operation operands|a_value a_view indices|view value indices|result view dimension|result source ty|
 result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
 lower upper step induction arguments initial results types loopbody|result operation operands|name];try discriminate.
 - cbn[derive_dense_dot_source_body]in Derived.
   destruct(scalar_type_eqb(scalar_result operation)Index);[|discriminate].
   destruct(derive_dense_dot_source_body carry following)as[nested|]eqn:Nested;[|discriminate].
   injection Derived as <-;cbn[described_dense_dot_body prepend_dense_dot_source dot_source_prefix dot_source_a_value dot_source_a_view dot_source_a_index dot_source_b_value dot_source_b_view dot_source_b_index dot_source_arithmetic fold_right].
   f_equal;eapply IH;exact Nested.
 - destruct indices as[|a_index[|extra rest]];try discriminate.
   destruct following as[kind ids|instruction suffix];[discriminate|].
   destruct instruction as[result operation operands|b_value b_view indices|view value indices|result view dimension|result source ty|
    result source offsets sizes steps ty|result operation operands|operation operands|condition results types yes no|
    lower upper step induction arguments initial results types loopbody|result operation operands|name];try discriminate.
   destruct indices as[|b_index[|extra rest]];try discriminate.
   cbn[derive_dense_dot_source_body]in Derived.
   destruct(derive_dense_dot_arithmetic carry a_value b_value suffix)as[arithmetic|]eqn:Arithmetic;[|discriminate].
   injection Derived as <-;cbn[described_dense_dot_body dot_source_prefix dot_source_a_value dot_source_a_view dot_source_a_index dot_source_b_value dot_source_b_view dot_source_b_index dot_source_arithmetic fold_right].
   f_equal;f_equal;eapply derive_dense_dot_arithmetic_shape;exact Arithmetic.
Qed.
