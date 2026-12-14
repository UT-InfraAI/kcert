(** Exact comparison of the counter loops emitted by ordered tiling. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR TypedLoopResultComparison.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStraightRegion tiling.OrderedTileAffinePrefix tiling.TiledRuntimeCallbacks execution.TerminalValueLoopExecution execution.OrdinaryLoopResults execution.StructuredBindingFrame execution.IterationFootprints memory.RankOneAccess.
From Kcert.Analyses Require Import execution.StructuredBodyCorrespondence.
Import ListNotations.
Open Scope Z_scope.
Theorem ordered_tile_inner_joint_completion : forall iw cfg context bound source_iterations source_fuel target_fuel types body
 product base offset_product induction arguments lane_id group_id offset_id stride_id span_id
 lane group width stride span first second values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->bounded_structured_regionb bound body=true->
 identities_below bound(induction::arguments)->~In induction arguments->environments_agree_below bound first second->
 (bound<=product)%nat->(bound<=base)%nat->(bound<=offset_product)%nat->(bound<=offset_id)%nat->
 second lane_id=Some(ScalarBinding(Bits Index lane))->second group_id=Some(ScalarBinding(Bits Index group))->
 second stride_id=Some(ScalarBinding(Bits Index stride))->second span_id=Some(ScalarBinding(Bits Index span))->
 (forall offset,0<=offset<width->forall z,
 In z[lane;group;offset;stride;span;group*span;lane+group*span;offset*stride;lane+group*span+offset*stride]->
 value_well_formed iw(Bits Index z))->
 run_runtime_for source_iterations iw types
 (fun offset=>ordinary_terminal_loop_body source_fuel iw cfg context first induction arguments types body(lane+group*span+offset*stride))
 0 width 1 values memory=Returned(source_out,source_memory)->
 run_runtime_for target_fuel iw types
 (ordinary_terminal_loop_body target_fuel iw cfg context second offset_id arguments types
 (fold_right RegionDo body(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id)))
 0 width 1 values memory=Returned(target_out,target_memory)->
 source_out=target_out /\source_memory=target_memory.
Proof.
 intros iw cfg context bound source_iterations source_fuel target_fuel types body product base offset_product induction arguments lane_id group_id offset_id stride_id span_id
 lane group width stride span first second values memory source_out source_memory target_out target_memory
 Context Body Ids Fresh Agreement ProductFresh BaseFresh OffsetFresh CounterFresh Lane Group Stride Span Values Source Target.
 eapply typed_for_invariant_joint_completion with(invariant:=fun offset=>0<=offset)(index:=0)(upper:=width)(step:=1);[lia| | |exact Source|exact Target].
 - intros;lia.
 - intros offset carried current first_out first_memory second_out second_memory Nonnegative Active SourceBody TargetBody.
   eapply(tiled_runtime_callback_joint_completion iw cfg context bound source_fuel target_fuel types body
    product base offset_product induction arguments lane_id group_id offset_id stride_id span_id
    lane group offset stride span first second carried current first_out first_memory second_out second_memory);
    try eassumption.
   intros z Member;apply(Values offset ltac:(lia)z Member).
Qed.
Theorem ordered_tile_group_callback_joint_completion : forall iw cfg context bound source_iterations source_fuel target_fuel types body
 product base offset_product induction arguments lane_id group_id offset_id stride_id span_id zero_id width_id one_id group_args inner_results
 lane group width stride span first second values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->bounded_structured_regionb bound body=true->
 identities_below bound(induction::arguments)->~In induction arguments->environments_agree_below bound first second->
 (bound<=product)%nat->(bound<=base)%nat->(bound<=offset_product)%nat->(bound<=offset_id)%nat->(bound<=group_id)%nat->
 Forall(fun id=>(bound<=id)%nat)group_args->0<width<scalar_half iw Index->
 value_well_formed iw(Bits Index group)->
 second zero_id=Some(ScalarBinding(Bits Index 0))->second width_id=Some(ScalarBinding(Bits Index width))->
 second one_id=Some(ScalarBinding(Bits Index 1))->
 second lane_id=Some(ScalarBinding(Bits Index lane))->
 second stride_id=Some(ScalarBinding(Bits Index stride))->second span_id=Some(ScalarBinding(Bits Index span))->
 (forall offset,0<=offset<width->forall z,
 In z[lane;group;offset;stride;span;group*span;lane+group*span;offset*stride;lane+group*span+offset*stride]->
 value_well_formed iw(Bits Index z))->
 run_runtime_for source_iterations iw types
 (fun offset=>ordinary_terminal_loop_body source_fuel iw cfg context first induction arguments types body(lane+group*span+offset*stride))
 0 width 1 values memory=Returned(source_out,source_memory)->
 ordinary_terminal_loop_body target_fuel iw cfg context second group_id group_args types
 (RegionDo(ForInstruction zero_id width_id one_id offset_id arguments group_args inner_results types
 (fold_right RegionDo body(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id)))
 (RegionEnd YieldExit inner_results))group values memory=Returned(target_out,target_memory)->
 source_out=target_out /\source_memory=target_memory.
Proof.
 intros iw cfg context bound source_iterations source_fuel target_fuel types body product base offset_product induction arguments lane_id group_id offset_id stride_id span_id zero_id width_id one_id group_args inner_results
 lane group width stride span first second values memory source_out source_memory target_out target_memory
 Context Body Ids Fresh Agreement ProductFresh BaseFresh OffsetFresh CounterFresh GroupFresh ArgumentsFresh Width GroupValid
 Zero WidthBinding One Lane Stride Span Values Source Target.
 unfold ordinary_terminal_loop_body in Target;unfold make_bits in Target;rewrite(normalize_bits_small _ _ _ GroupValid)in Target.
 cbn[bind_runtime_values]in Target.
 destruct(bind_fresh second group_id(ScalarBinding(Bits Index group)))as[group_bound|reason| |reason|reason]eqn:GroupBind;
 cbn[bind_execution]in Target;try discriminate.
 destruct(bind_runtime_values group_bound group_args values)as[group_local|reason| |reason|reason]eqn:ArgumentsBind;
 cbn[bind_execution]in Target;try discriminate.
 assert(Preserve:forall id value,second id=Some value->group_local id=Some value).
 { intros id value Existing;eapply bind_runtime_values_preserves_existing;[exact ArgumentsBind|eapply bind_fresh_preserves_existing;[exact GroupBind|exact Existing]]. }
 assert(Initial:lookup_bindings group_local group_args=Returned values)by(eapply successful_runtime_results_readback;exact ArgumentsBind).
 destruct(actual_loop_yield_runtime_result target_fuel iw cfg context zero_id width_id one_id offset_id arguments group_args inner_results types
 (fold_right RegionDo body(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id))
 group_local memory target_out target_memory 0 width 1 values Context
 (Preserve _ _ Zero)(Preserve _ _ WidthBinding)(Preserve _ _ One)Initial Target)as[remaining Inner].
 assert(Half:1<scalar_half iw Index)by(destruct iw;vm_compute;reflexivity).
 rewrite(signed_nonnegative_index iw 0 ltac:(lia)),(signed_nonnegative_index iw width ltac:(lia)),
 (signed_nonnegative_index iw 1 ltac:(lia))in Inner.
 assert(LocalAgreement:environments_agree_below bound first group_local).
 { eapply environments_agree_below_trans;[exact Agreement|].
   eapply environments_agree_below_trans;[eapply fresh_binding_preserves_below;[exact GroupFresh|exact GroupBind]|].
   eapply fresh_runtime_values_preserve_below;[exact ArgumentsFresh|exact ArgumentsBind]. }
 eapply(ordered_tile_inner_joint_completion iw cfg context bound source_iterations source_fuel remaining types body
 product base offset_product induction arguments lane_id group_id offset_id stride_id span_id lane group width stride span
 first group_local values memory source_out source_memory target_out target_memory);try eassumption.
 - apply Preserve;exact Lane.
 - eapply bind_runtime_values_preserves_existing;[exact ArgumentsBind|eapply bind_fresh_lookup;exact GroupBind].
 - apply Preserve;exact Stride.
 - apply Preserve;exact Span.
Qed.

Theorem ordered_tile_groups_joint_completion : forall iw cfg context bound source_groups_fuel source_inner_fuel source_fuel target_fuel types body
 product base offset_product induction arguments lane_id group_id offset_id stride_id span_id zero_id width_id one_id group_args inner_results
 lane groups width stride span first second values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->bounded_structured_regionb bound body=true->
 identities_below bound(induction::arguments)->~In induction arguments->environments_agree_below bound first second->
 (bound<=product)%nat->(bound<=base)%nat->(bound<=offset_product)%nat->(bound<=offset_id)%nat->(bound<=group_id)%nat->
 Forall(fun id=>(bound<=id)%nat)group_args->0<width<scalar_half iw Index->
 (forall group,0<=group<groups->value_well_formed iw(Bits Index group))->
 second zero_id=Some(ScalarBinding(Bits Index 0))->second width_id=Some(ScalarBinding(Bits Index width))->
 second one_id=Some(ScalarBinding(Bits Index 1))->
 second lane_id=Some(ScalarBinding(Bits Index lane))->
 second stride_id=Some(ScalarBinding(Bits Index stride))->second span_id=Some(ScalarBinding(Bits Index span))->
 (forall group,0<=group<groups->forall offset,0<=offset<width->forall z,
 In z[lane;group;offset;stride;span;group*span;lane+group*span;offset*stride;lane+group*span+offset*stride]->
 value_well_formed iw(Bits Index z))->
 run_runtime_for source_groups_fuel iw types
 (fun group carried current=>run_runtime_for source_inner_fuel iw types
 (fun offset=>ordinary_terminal_loop_body source_fuel iw cfg context first induction arguments types body(lane+group*span+offset*stride))
 0 width 1 carried current)0 groups 1 values memory=Returned(source_out,source_memory)->
 run_runtime_for target_fuel iw types
 (ordinary_terminal_loop_body target_fuel iw cfg context second group_id group_args types
 (RegionDo(ForInstruction zero_id width_id one_id offset_id arguments group_args inner_results types
 (fold_right RegionDo body(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id)))
 (RegionEnd YieldExit inner_results)))0 groups 1 values memory=Returned(target_out,target_memory)->
 source_out=target_out /\source_memory=target_memory.
Proof.
 intros iw cfg context bound source_groups_fuel source_inner_fuel source_fuel target_fuel types body product base offset_product induction arguments lane_id group_id offset_id stride_id span_id zero_id width_id one_id group_args inner_results
 lane groups width stride span first second values memory source_out source_memory target_out target_memory
 Context Body Ids Fresh Agreement ProductFresh BaseFresh OffsetFresh CounterFresh GroupFresh ArgumentsFresh Width GroupValid
 Zero WidthBinding One Lane Stride Span Values Source Target.
 eapply typed_for_invariant_joint_completion with(invariant:=fun group=>0<=group)(index:=0)(upper:=groups)(step:=1);[lia| | |exact Source|exact Target].
 - intros;lia.
 - intros group carried current first_out first_memory second_out second_memory Nonnegative Active SourceBody TargetBody.
   eapply(ordered_tile_group_callback_joint_completion iw cfg context bound source_inner_fuel source_fuel target_fuel types body
    product base offset_product induction arguments lane_id group_id offset_id stride_id span_id zero_id width_id one_id group_args inner_results
    lane group width stride span first second carried current first_out first_memory second_out second_memory);
    try eassumption.
   + apply GroupValid;lia.
   + intros offset Offset z Member;apply(Values group ltac:(lia)offset Offset z Member).
Qed.

