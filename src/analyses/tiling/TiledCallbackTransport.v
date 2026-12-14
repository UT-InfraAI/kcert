(** Exact comparison of the actual generated affine callback and its source. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.DelayedInductionBinding prefix.PurePrefix prefix.PurePrefixCorrespondence.
From Kcert.Analyses Require Import tiling.OrderedTileAffinePrefix execution.BoundedStraightRegion.
From Kcert.Analyses Require Import execution.StructuredBodyCorrespondence.
From Kcert.Analyses Require Import execution.StructuredFuelTransport.
Import ListNotations.
Open Scope Z_scope.
Theorem tiled_callback_joint_completion : forall iw cfg context bound source_fuel target_fuel types body
 product base offset_product induction arguments lane_id group_id offset_id stride_id span_id
 lane group offset stride span first second source_local target_carried values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->bounded_structured_regionb bound body=true->
 identities_below bound(induction::arguments)->~In induction arguments->environments_agree_below bound first second->
 (bound<=product)%nat->(bound<=base)%nat->(bound<=offset_product)%nat->
 bind_runtime_values first(induction::arguments)(ScalarBinding(Bits Index(lane+group*span+offset*stride))::values)=Returned source_local->
 bind_runtime_values second arguments values=Returned target_carried->
 target_carried lane_id=Some(ScalarBinding(Bits Index lane))->target_carried group_id=Some(ScalarBinding(Bits Index group))->
 target_carried offset_id=Some(ScalarBinding(Bits Index offset))->target_carried stride_id=Some(ScalarBinding(Bits Index stride))->
 target_carried span_id=Some(ScalarBinding(Bits Index span))->
 (forall z,In z[lane;group;offset;stride;span;group*span;lane+group*span;offset*stride;lane+group*span+offset*stride]->value_well_formed iw(Bits Index z))->
 eval_region_in_context source_fuel iw cfg context YieldExit types body source_local memory=Returned(source_out,source_memory)->
 eval_region_in_context target_fuel iw cfg context YieldExit types
 (fold_right RegionDo body(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id))target_carried memory=
 Returned(target_out,target_memory)->
 source_out=target_out /\source_memory=target_memory.
Proof.
 intros iw cfg context bound source_fuel target_fuel types body product base offset_product induction arguments lane_id group_id offset_id stride_id span_id
 lane group offset stride span first second source_local target_carried values memory source_out source_memory target_out target_memory
 Context Body Ids Fresh Agreement ProductFresh BaseFresh OffsetFresh SourceBind CarryBind Lane Group Offset Stride Span Values SourceRun TargetRun.
 assert(Pure:forallb pure_prefix_instruction(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id)=true)by reflexivity.
 destruct(successful_pure_prefix_entry (tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id) target_fuel iw cfg context YieldExit types body target_carried memory target_out target_memory Context Pure TargetRun)
 as[remaining[after_index[Prefix Following]]].
 destruct(tile_affine_prefix_value_and_frame iw context bound product base offset_product induction lane_id group_id offset_id stride_id span_id
 lane group offset stride span target_carried after_index Context ProductFresh BaseFresh OffsetFresh Lane Group Offset Stride Span Values Prefix)
 as[before_index[Controls[Frame IndexBind]]].
 inversion Ids as[|head tail Induction Arguments];subst.
 destruct(bounded_bind_fresh bound before_index target_carried induction(ScalarBinding(Bits Index(lane+group*span+offset*stride)))after_index
 (environments_agree_below_sym _ _ _ Frame)Induction IndexBind)as[delayed[Delayed AfterAgreement]].
 assert(SourceAgreement:environments_agree_below bound source_local delayed).
 { eapply bounded_delayed_induction_agreement;[exact Ids|exact Fresh|exact Agreement|exact SourceBind|exact CarryBind|exact Delayed]. }
 assert(CallbackAgreement:environments_agree_below bound source_local after_index).
 { eapply environments_agree_below_trans;[exact SourceAgreement|apply environments_agree_below_sym;exact AfterAgreement]. }
 eapply(bounded_structured_region_joint_completion bound source_fuel remaining iw cfg context YieldExit types
 body source_local after_index memory source_out source_memory target_out target_memory);eassumption.
Qed.
