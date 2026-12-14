(** Exact row values computed by the generated tile counter prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import admission.LaunchAdmission prefix.PurePrefix prefix.PurePrefixCorrespondence base.BoundedEnvironment.
Import ListNotations.
Open Scope Z_scope.
Definition tile_affine_controls product base offset_product lane group offset stride span :=
 [ScalarInstruction product(index_arithmetic_operation IndexProduct)[group;span];
  ScalarInstruction base(index_arithmetic_operation IndexSum)[lane;product];
  ScalarInstruction offset_product(index_arithmetic_operation IndexProduct)[offset;stride]].
Definition tile_affine_row_instruction induction base offset_product:=
 ScalarInstruction induction(index_arithmetic_operation IndexSum)[base;offset_product].
Definition tile_affine_prefix product base offset_product induction lane group offset stride span:=
 tile_affine_controls product base offset_product lane group offset stride span++[tile_affine_row_instruction induction base offset_product].
Lemma index_arithmetic_pure_binding : forall iw context kind result lhs rhs first second env after,
 check_execution_context iw context=Returned tt->env lhs=Some(ScalarBinding(Bits Index first))->env rhs=Some(ScalarBinding(Bits Index second))->
 value_well_formed iw(Bits Index first)->value_well_formed iw(Bits Index second)->
 value_well_formed iw(Bits Index(index_arithmetic_value kind first second))->
 eval_pure_instruction iw context(ScalarInstruction result(index_arithmetic_operation kind)[lhs;rhs])env=Returned after->
 bind_fresh env result(ScalarBinding(Bits Index(index_arithmetic_value kind first second)))=Returned after.
Proof.
 intros iw context kind result lhs rhs first second env after Context Left Right First Second Value Run.
 unfold eval_pure_instruction in Run;rewrite Context in Run;cbn[bind_execution]in Run.
 cbn[lookup_scalars]in Run;rewrite Left,Right in Run;cbn[bind_execution]in Run.
 rewrite(index_arithmetic_eval iw kind first second First Second)in Run.
 unfold make_bits in Run;rewrite(normalize_bits_small _ _ _ Value)in Run;exact Run.
Qed.
Theorem tile_affine_prefix_value_and_frame : forall iw context bound product base offset_product induction lane_id group_id offset_id stride_id span_id
 lane group offset stride span env after,
 check_execution_context iw context=Returned tt->
 (bound<=product)%nat->(bound<=base)%nat->(bound<=offset_product)%nat->
 env lane_id=Some(ScalarBinding(Bits Index lane))->env group_id=Some(ScalarBinding(Bits Index group))->
 env offset_id=Some(ScalarBinding(Bits Index offset))->env stride_id=Some(ScalarBinding(Bits Index stride))->
 env span_id=Some(ScalarBinding(Bits Index span))->
 (forall z,In z[lane;group;offset;stride;span;group*span;lane+group*span;offset*stride;lane+group*span+offset*stride]->value_well_formed iw(Bits Index z))->
 eval_pure_prefix iw context(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id)env=Returned after->
 exists before_index,
 eval_pure_prefix iw context(tile_affine_controls product base offset_product lane_id group_id offset_id stride_id span_id)env=Returned before_index /\
 environments_agree_below bound env before_index /\
 bind_fresh before_index induction(ScalarBinding(Bits Index(lane+group*span+offset*stride)))=Returned after.
Proof.
 intros iw context bound product base offset_product induction lane_id group_id offset_id stride_id span_id
 lane group offset stride span env after Context ProductFresh BaseFresh OffsetFresh Lane Group Offset Stride Span Values Run.
 unfold tile_affine_prefix,tile_affine_controls,tile_affine_row_instruction in Run;cbn[app eval_pure_prefix]in Run.
 destruct(eval_pure_instruction iw context(ScalarInstruction product(index_arithmetic_operation IndexProduct)[group_id;span_id])env)
 as[one|reason| |reason|reason]eqn:Product;cbn[bind_execution]in Run;try discriminate.
 destruct(eval_pure_instruction iw context(ScalarInstruction base(index_arithmetic_operation IndexSum)[lane_id;product])one)
 as[two|reason| |reason|reason]eqn:Base;cbn[bind_execution]in Run;try discriminate.
 destruct(eval_pure_instruction iw context(ScalarInstruction offset_product(index_arithmetic_operation IndexProduct)[offset_id;stride_id])two)
 as[three|reason| |reason|reason]eqn:OffsetProduct;cbn[bind_execution]in Run;try discriminate.
 destruct(eval_pure_instruction iw context(ScalarInstruction induction(index_arithmetic_operation IndexSum)[base;offset_product])three)
 as[last|reason| |reason|reason]eqn:Last;cbn[bind_execution]in Run;try discriminate.
 inversion Run;subst last.
 assert(ProductValue:one product=Some(ScalarBinding(Bits Index(group*span)))).
 { eapply bind_fresh_lookup;eapply index_arithmetic_pure_binding with(kind:=IndexProduct);[exact Context|exact Group|exact Span|apply Values;cbn;auto 12|apply Values;cbn;auto 12|apply Values;cbn;auto 12|exact Product]. }
 assert(OneLane:one lane_id=Some(ScalarBinding(Bits Index lane)))by(eapply pure_instruction_preserves_existing;[exact Product|exact Lane]).
 assert(BaseValue:two base=Some(ScalarBinding(Bits Index(lane+group*span)))).
 { eapply bind_fresh_lookup;eapply index_arithmetic_pure_binding with(kind:=IndexSum);[exact Context|exact OneLane|exact ProductValue|apply Values;cbn;auto 12|apply Values;cbn;auto 12|apply Values;cbn;auto 12|exact Base]. }
 assert(TwoOffset:two offset_id=Some(ScalarBinding(Bits Index offset))).
 { eapply pure_instruction_preserves_existing;[exact Base|];eapply pure_instruction_preserves_existing;[exact Product|exact Offset]. }
 assert(TwoStride:two stride_id=Some(ScalarBinding(Bits Index stride))).
 { eapply pure_instruction_preserves_existing;[exact Base|];eapply pure_instruction_preserves_existing;[exact Product|exact Stride]. }
 assert(OffsetValue:three offset_product=Some(ScalarBinding(Bits Index(offset*stride)))).
 { eapply bind_fresh_lookup;eapply index_arithmetic_pure_binding with(kind:=IndexProduct);[exact Context|exact TwoOffset|exact TwoStride|apply Values;cbn;auto 12|apply Values;cbn;auto 12|apply Values;cbn;auto 12|exact OffsetProduct]. }
 assert(ThreeBase:three base=Some(ScalarBinding(Bits Index(lane+group*span))))by(eapply pure_instruction_preserves_existing;[exact OffsetProduct|exact BaseValue]).
 assert(Controls:eval_pure_prefix iw context(tile_affine_controls product base offset_product lane_id group_id offset_id stride_id span_id)env=Returned three).
 { unfold tile_affine_controls;cbn[eval_pure_prefix];rewrite Product;cbn[bind_execution];rewrite Base;cbn[bind_execution];rewrite OffsetProduct;reflexivity. }
 exists three;split;[exact Controls|];split.
 - eapply pure_prefix_preserves_below;[|exact Controls].
   unfold tile_affine_controls;cbn[forallb fresh_pure_instructionb pure_instruction_result].
   rewrite(proj2(Nat.leb_le _ _)ProductFresh),(proj2(Nat.leb_le _ _)BaseFresh),(proj2(Nat.leb_le _ _)OffsetFresh);reflexivity.
 - eapply index_arithmetic_pure_binding with(kind:=IndexSum);[exact Context|exact ThreeBase|exact OffsetValue|apply Values;cbn;auto 12|apply Values;cbn;auto 12|apply Values;cbn;auto 12|exact Last].
Qed.
