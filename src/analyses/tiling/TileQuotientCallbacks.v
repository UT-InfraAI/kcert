(** Exact quotient factoring in complete affine tile callbacks. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR TypedLoopResultComparison.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import tiling.TileQuotientLocal rewrite.PureRewriteSyntax prefix.PurePrefix prefix.PurePrefixCorrespondence rewrite.SequenceScheduling tiling.OrderedTileAffinePrefix execution.TerminalValueLoopExecution execution.StructuredBindingFrame execution.IterationFootprints memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.
Theorem tile_quotient_region_joint_completion:forall body iw cfg context source_fuel target_fuel expected types row divisor group zero env memory source_out source_memory target_out target_memory,
 tile_quotient_flat_regionb body=true->check_execution_context iw context=Returned tt->
 tile_quotient_bindings iw row divisor group zero env->
 eval_region_in_context source_fuel iw cfg context expected types body env memory=Returned(source_out,source_memory)->
 eval_region_in_context target_fuel iw cfg context expected types(pure_region(tile_quotient_map row divisor group zero)body)env memory=Returned(target_out,target_memory)->
 source_out=target_out/\source_memory=target_memory.
Proof.
 induction body as[kind ids|instruction following IH];intros iw cfg context[|source_fuel][|target_fuel]expected types row divisor group zero env memory source_out source_memory target_out target_memory Flat Context Bindings Source Target;
 cbn[eval_region_in_context]in Source;rewrite Context in Source;cbn[bind_execution]in Source;try discriminate;
 cbn[pure_region eval_region_in_context]in Target;rewrite Context in Target;cbn[bind_execution]in Target;try discriminate.
 - rewrite Source in Target;injection Target;auto.
 - cbn[tile_quotient_flat_regionb]in Flat;apply Bool.andb_true_iff in Flat as[Primitive Rest].
   rewrite(tile_quotient_primitive_equal iw row divisor group zero instruction following env cfg context target_fuel
    (eval_region_in_context target_fuel iw cfg context)memory Primitive Bindings)in Target.
   rewrite<-(scheduling_primitive_budget_independent instruction iw cfg context source_fuel target_fuel
    (eval_region_in_context source_fuel iw cfg context)(eval_region_in_context target_fuel iw cfg context)env memory Primitive)in Target.
   destruct(eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)instruction env memory)
   as[[local written]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Source,Target;try discriminate.
   eapply IH;[exact Rest|exact Context| |exact Source|exact Target].
   eapply tile_quotient_bindings_frame;[eapply structured_instruction_preserves_existing;exact Step|exact Bindings].
Qed.
Theorem tile_quotient_affine_callback_joint_completion:forall iw cfg context source_fuel target_fuel types body
 product base offset_product induction arguments lane_id group_id offset_id stride_id span_id divisor zero
 lane group offset width stride env values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->tile_quotient_flat_regionb body=true->
 0<width->0<stride->0<=lane<stride->0<=group->0<=offset<width->
 env lane_id=Some(ScalarBinding(Bits Index lane))->env group_id=Some(ScalarBinding(Bits Index group))->
 env stride_id=Some(ScalarBinding(Bits Index stride))->env span_id=Some(ScalarBinding(Bits Index(width*stride)))->
 env divisor=Some(ScalarBinding(Bits Index(width*stride)))->env zero=Some(ScalarBinding(Bits Index 0))->
 (forall z,In z[lane;group;offset;stride;width*stride;group*(width*stride);
 lane+group*(width*stride);offset*stride;lane+group*(width*stride)+offset*stride]->value_well_formed iw(Bits Index z))->
 ordinary_terminal_loop_body source_fuel iw cfg context env offset_id arguments types
 (fold_right RegionDo body(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id))
 offset values memory=Returned(source_out,source_memory)->
 ordinary_terminal_loop_body target_fuel iw cfg context env offset_id arguments types
 (fold_right RegionDo(pure_region(tile_quotient_map induction divisor group_id zero)body)
 (tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id))
 offset values memory=Returned(target_out,target_memory)->
 source_out=target_out/\source_memory=target_memory.
Proof.
 intros iw cfg context source_fuel target_fuel types body product base offset_product induction arguments lane_id group_id offset_id stride_id span_id divisor zero
 lane group offset width stride env values memory source_out source_memory target_out target_memory
 Context Body Width Stride LaneRange GroupRange OffsetRange Lane Group Step Span Divisor Zero Values Source Target.
 unfold ordinary_terminal_loop_body in Source,Target;unfold make_bits in Source,Target.
 rewrite(normalize_bits_small iw Index offset ltac:(apply Values;cbn;auto 12))in Source,Target.
 cbn[bind_runtime_values]in Source,Target.
 destruct(bind_fresh env offset_id(ScalarBinding(Bits Index offset)))as[counter|reason| |reason|reason]eqn:Counter;
 cbn[bind_execution]in Source,Target;try discriminate.
 destruct(bind_runtime_values counter arguments values)as[carried|reason| |reason|reason]eqn:Carry;
 cbn[bind_execution]in Source,Target;try discriminate.
 assert(Preserve:forall id value,env id=Some value->carried id=Some value).
 { intros id value Existing;eapply bind_runtime_values_preserves_existing;[exact Carry|eapply bind_fresh_preserves_existing;[exact Counter|exact Existing]]. }
 destruct(successful_pure_prefix_entry(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id)
 source_fuel iw cfg context YieldExit types body carried memory source_out source_memory Context ltac:(reflexivity)Source)
 as[first_remaining[after[Prefix Following]]].
 destruct(successful_pure_prefix_entry(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id)
 target_fuel iw cfg context YieldExit types(pure_region(tile_quotient_map induction divisor group_id zero)body)carried memory target_out target_memory Context ltac:(reflexivity)Target)
 as[second_remaining[after_target[TargetPrefix TargetFollowing]]].
 rewrite Prefix in TargetPrefix;injection TargetPrefix as Equal;subst after_target.
 eapply tile_quotient_region_joint_completion;[exact Body|exact Context| |exact Following|exact TargetFollowing].
 eapply(tile_quotient_bindings_after_affine iw context product base offset_product induction lane_id group_id offset_id stride_id span_id divisor zero width stride lane group offset carried after);
 try eassumption;try(apply Preserve;assumption).
 eapply bind_runtime_values_preserves_existing;[exact Carry|eapply bind_fresh_lookup;exact Counter].
Qed.
