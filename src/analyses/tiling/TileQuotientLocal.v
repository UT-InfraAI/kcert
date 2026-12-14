(** Local exact quotient replacement under executed index bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR StridedOrderedChunks.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import admission.LaunchAdmission prefix.PurePrefix execution.StructuredBindingFrame execution.StructuredControlFrame rewrite.PureRewriteSyntax execution.BoundedStraightRegion execution.RegionComparison tiling.OrderedTileAffinePrefix.
Import ListNotations.
Open Scope Z_scope.
Definition tile_quotient_operation:scalar_operation:=
 {|scalar_instruction:=Binary DivU;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition tile_quotient_bindings iw row divisor group zero(env:runtime_environment):Prop:=
 exists index span counter,
 env row=Some(ScalarBinding(Bits Index index))/\env divisor=Some(ScalarBinding(Bits Index span))/\
 env group=Some(ScalarBinding(Bits Index counter))/\env zero=Some(ScalarBinding(Bits Index 0))/\
 value_well_formed iw(Bits Index index)/\value_well_formed iw(Bits Index span)/\
 value_well_formed iw(Bits Index counter)/\0<span/\index/span=counter.
Theorem tile_quotient_bindings_frame:forall iw row divisor group zero,
 environment_frame_property(tile_quotient_bindings iw row divisor group zero).
Proof.
 intros iw row divisor group zero before after Frame
 [index[span[counter[Row[Divisor[Group[Zero[IndexValid[SpanValid[CounterValid[Positive Equal]]]]]]]]]]].
 exists index,span,counter;repeat first [assumption|split|eapply Frame;eassumption].
Qed.
Theorem tile_quotient_scalar_eval:forall iw index span,
 value_well_formed iw(Bits Index index)->value_well_formed iw(Bits Index span)->0<span->
 eval_scalar iw tile_quotient_operation[Bits Index index;Bits Index span]=Returned(make_bits iw Index(index/span)).
Proof.
 intros iw index span IndexValid SpanValid Positive;unfold eval_scalar.
 assert(Valid:validate_scalar_operation iw tile_quotient_operation=true)by reflexivity.
 rewrite Valid;cbn[scalar_arguments_check tile_quotient_operation scalar_operands value_type scalar_type_eqb].
 rewrite(proj2(value_wfb_spec _ _)IndexValid),(proj2(value_wfb_spec _ _)SpanValid).
 cbn[eval_scalar_payload tile_quotient_operation scalar_instruction scalar_result eval_binary_payload payload_of].
 rewrite(proj2(Z.eqb_neq span 0)ltac:(lia));reflexivity.
Qed.
Theorem tile_quotient_instruction_equal:forall iw row divisor group zero env cfg context fuel run result memory,
 tile_quotient_bindings iw row divisor group zero env->
 eval_instruction_in_context iw cfg context fuel run
 (ScalarInstruction result(index_arithmetic_operation IndexSum)[group;zero])env memory=
 eval_instruction_in_context iw cfg context fuel run
 (ScalarInstruction result tile_quotient_operation[row;divisor])env memory.
Proof.
 intros iw row divisor group zero env cfg context fuel run result memory
 [index[span[counter[Row[Divisor[Group[Zero[IndexValid[SpanValid[CounterValid[Positive Equal]]]]]]]]]]].
 unfold eval_instruction_in_context;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 cbn[lookup_scalars];rewrite Row,Divisor,Group,Zero;cbn[bind_execution].
 assert(ZeroValid:value_well_formed iw(Bits Index 0)).
 { unfold value_well_formed;pose proof(scalar_modulus_positive iw Index);lia. }
 rewrite(tile_quotient_scalar_eval iw index span IndexValid SpanValid Positive),
 (index_arithmetic_eval iw IndexSum counter 0 CounterValid ZeroValid).
 cbn[index_arithmetic_value];rewrite Z.add_0_r,Equal;reflexivity.
Qed.
Definition tile_quotient_match row divisor operation operands:=
 scalar_operation_eqb operation tile_quotient_operation&&match operands with
 |[first;second]=>Nat.eqb first row&&Nat.eqb second divisor|_=>false end.
Theorem tile_quotient_match_sound:forall row divisor operation operands,
 tile_quotient_match row divisor operation operands=true->operation=tile_quotient_operation/\operands=[row;divisor].
Proof.
 intros row divisor operation operands Checked;unfold tile_quotient_match in Checked.
 apply andb_true_iff in Checked as[Operation Operands];apply scalar_operation_eqb_spec in Operation.
 destruct operands as[|first[|second[|extra rest]]];try discriminate.
 apply andb_true_iff in Operands as[First Second];apply Nat.eqb_eq in First,Second;subst;auto.
Qed.
Definition tile_quotient_map row divisor group zero:pure_rewrite_map:=
 {|pure_scalar_rule:=fun _ _ operation operands=>if tile_quotient_match row divisor operation operands
 then(index_arithmetic_operation IndexSum,[group;zero])else(operation,operands);
 pure_float_rule:=fun _ _ operation operands=>(operation,operands)|}.
Theorem tile_quotient_primitive_equal:forall iw row divisor group zero instruction following env cfg context fuel run memory,
 primitive_instruction instruction=true->tile_quotient_bindings iw row divisor group zero env->
 eval_instruction_in_context iw cfg context fuel run(pure_instruction(tile_quotient_map row divisor group zero)following instruction)env memory=
 eval_instruction_in_context iw cfg context fuel run instruction env memory.
Proof.
 intros iw row divisor group zero instruction following env cfg context fuel run memory Primitive Bindings.
 destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;try reflexivity.
 cbn[pure_instruction tile_quotient_map pure_scalar_rule].
 destruct(tile_quotient_match row divisor operation operands)eqn:Matched;[|reflexivity].
 apply tile_quotient_match_sound in Matched as[Operation Operands];subst.
 apply tile_quotient_instruction_equal;exact Bindings.
Qed.

Fixpoint tile_quotient_flat_regionb body:=match body with
 |RegionEnd _ _=>true
 |RegionDo instruction following=>primitive_instruction instruction&&tile_quotient_flat_regionb following end.
Theorem tile_quotient_region_execution:forall body iw cfg context fuel expected types row divisor group zero env memory out final,
 tile_quotient_flat_regionb body=true->check_execution_context iw context=Returned tt->
 tile_quotient_bindings iw row divisor group zero env->
 eval_region_in_context fuel iw cfg context expected types body env memory=Returned(out,final)->
 eval_region_in_context fuel iw cfg context expected types(pure_region(tile_quotient_map row divisor group zero)body)env memory=Returned(out,final).
Proof.
 induction body as[kind ids|instruction following IH];intros iw cfg context[|fuel]expected types row divisor group zero env memory out final Flat Context Bindings Run;
 cbn[eval_region_in_context]in Run;rewrite Context in Run;cbn[bind_execution]in Run;try discriminate;
 cbn[pure_region eval_region_in_context];rewrite Context;cbn[bind_execution].
 - exact Run.
 - cbn[tile_quotient_flat_regionb]in Flat;apply andb_true_iff in Flat as[Primitive Following].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[local written]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   rewrite(tile_quotient_primitive_equal iw row divisor group zero instruction following env cfg context fuel
    (eval_region_in_context fuel iw cfg context)memory Primitive Bindings),Step;cbn[bind_execution].
   eapply IH;[exact Following|exact Context| |exact Run].
   eapply tile_quotient_bindings_frame;[eapply structured_instruction_preserves_existing;exact Step|exact Bindings].
Qed.

Theorem tile_quotient_bindings_after_affine:forall iw context product base offset_product induction
 lane_id group_id offset_id stride_id span_id divisor zero width stride lane group offset env after,
 check_execution_context iw context=Returned tt->
 0<width->0<stride->0<=lane<stride->0<=group->0<=offset<width->
 env lane_id=Some(ScalarBinding(Bits Index lane))->env group_id=Some(ScalarBinding(Bits Index group))->
 env offset_id=Some(ScalarBinding(Bits Index offset))->env stride_id=Some(ScalarBinding(Bits Index stride))->
 env span_id=Some(ScalarBinding(Bits Index(width*stride)))->
 env divisor=Some(ScalarBinding(Bits Index(width*stride)))->env zero=Some(ScalarBinding(Bits Index 0))->
 (forall value,In value[lane;group;offset;stride;width*stride;group*(width*stride);
 lane+group*(width*stride);offset*stride;lane+group*(width*stride)+offset*stride]->value_well_formed iw(Bits Index value))->
 eval_pure_prefix iw context(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id)env=Returned after->
 tile_quotient_bindings iw induction divisor group_id zero after.
Proof.
 intros iw context product base offset_product induction lane_id group_id offset_id stride_id span_id divisor zero width stride lane group offset env after
 Context Width Stride LaneRange GroupRange OffsetRange Lane Group Offset Step Span Divisor Zero Values Run.
 pose proof(pure_prefix_preserves_existing _ _ _ _ _ Run)as Frame.
 destruct(tile_affine_prefix_value_and_frame iw context 0 product base offset_product induction lane_id group_id offset_id stride_id span_id
 lane group offset stride(width*stride)env after Context ltac:(lia)ltac:(lia)ltac:(lia)
 Lane Group Offset Step Span Values Run)as[before_index[Controls[Agreement Bound]]].
 assert(Row:after induction=Some(ScalarBinding(Bits Index(lane+group*(width*stride)+offset*stride)))).
 { eapply bind_fresh_lookup;exact Bound. }
 exists(lane+group*(width*stride)+offset*stride),(width*stride),group.
 split;[exact Row|];split;[apply Frame;exact Divisor|];split;[apply Frame;exact Group|];split;[apply Frame;exact Zero|].
 split;[apply Values;cbn;auto 12|];split;[apply Values;cbn;auto 12|];split;[apply Values;cbn;auto 12|].
 split;[nia|].
 replace(group*(width*stride))with(width*stride*group)by ring.
 apply strided_group_metadata_index;assumption.
Qed.
