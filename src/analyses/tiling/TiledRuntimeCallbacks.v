(** Compare actual ordinary loop callbacks at affine and cleanup indices. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence execution.BoundedStraightRegion.
From Kcert.Analyses Require Import execution.TerminalValueLoopExecution tiling.TiledCallbackTransport execution.StructuredBindingFrame.
From Kcert.Analyses Require Import tiling.OrderedTileAffinePrefix execution.IterationFootprints.
From Kcert.Analyses Require Import execution.StructuredFuelTransport.
Import ListNotations.
Open Scope Z_scope.
Lemma fresh_runtime_values_preserve_below : forall ids bound env values after,
 Forall(fun id=>(bound<=id)%nat)ids->bind_runtime_values env ids values=Returned after->
 environments_agree_below bound env after.
Proof.
 intros ids bound env values after Fresh Bind id Below;symmetry.
 eapply bind_runtime_values_frame;[exact Bind|].
 intro Member;rewrite Forall_forall in Fresh;pose proof(Fresh id Member);lia.
Qed.
Theorem ordinary_structured_callbacks_joint_completion : forall iw cfg context bound source_fuel target_fuel types body
 induction arguments row first second values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->bounded_structured_regionb bound body=true->
 identities_below bound(induction::arguments)->environments_agree_below bound first second->
 ordinary_terminal_loop_body source_fuel iw cfg context first induction arguments types body row values memory=Returned(source_out,source_memory)->
 ordinary_terminal_loop_body target_fuel iw cfg context second induction arguments types body row values memory=Returned(target_out,target_memory)->
 source_out=target_out /\source_memory=target_memory.
Proof.
 intros iw cfg context bound source_fuel target_fuel types body induction arguments row first second values memory source_out source_memory target_out target_memory
 Context Body Ids Agreement Source Target.
 unfold ordinary_terminal_loop_body in Source,Target.
 destruct(bind_runtime_values first(induction::arguments)(ScalarBinding(make_bits iw Index row)::values))as[source_local|reason| |reason|reason]eqn:SourceBind;
 cbn[bind_execution]in Source;try discriminate.
 destruct(bounded_bind_runtime_values _ _ _ _ _ _ Ids Agreement SourceBind)as[target_local[TargetBind LocalAgreement]].
 rewrite TargetBind in Target;cbn[bind_execution]in Target.
 eapply(bounded_structured_region_joint_completion bound source_fuel target_fuel iw cfg context YieldExit types
 body source_local target_local memory source_out source_memory target_out target_memory);eassumption.
Qed.
Theorem ordinary_straight_callbacks_joint_completion : forall iw cfg context bound source_fuel target_fuel types body
 induction arguments row first second values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->bounded_straight_value_regionb bound body=true->
 identities_below bound(induction::arguments)->environments_agree_below bound first second->
 ordinary_terminal_loop_body source_fuel iw cfg context first induction arguments types body row values memory=Returned(source_out,source_memory)->
 ordinary_terminal_loop_body target_fuel iw cfg context second induction arguments types body row values memory=Returned(target_out,target_memory)->
 source_out=target_out /\source_memory=target_memory.
Proof.
 intros;eapply ordinary_structured_callbacks_joint_completion;eauto using bounded_straight_value_region_structured.
Qed.
Theorem tiled_runtime_callback_joint_completion : forall iw cfg context bound source_fuel target_fuel types body
 product base offset_product induction arguments lane_id group_id offset_id stride_id span_id
 lane group offset stride span first second values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->bounded_structured_regionb bound body=true->
 identities_below bound(induction::arguments)->~In induction arguments->environments_agree_below bound first second->
 (bound<=product)%nat->(bound<=base)%nat->(bound<=offset_product)%nat->(bound<=offset_id)%nat->
 second lane_id=Some(ScalarBinding(Bits Index lane))->second group_id=Some(ScalarBinding(Bits Index group))->
 second stride_id=Some(ScalarBinding(Bits Index stride))->second span_id=Some(ScalarBinding(Bits Index span))->
 (forall z,In z[lane;group;offset;stride;span;group*span;lane+group*span;offset*stride;lane+group*span+offset*stride]->value_well_formed iw(Bits Index z))->
 ordinary_terminal_loop_body source_fuel iw cfg context first induction arguments types body
 (lane+group*span+offset*stride)values memory=Returned(source_out,source_memory)->
 ordinary_terminal_loop_body target_fuel iw cfg context second offset_id arguments types
 (fold_right RegionDo body(tile_affine_prefix product base offset_product induction lane_id group_id offset_id stride_id span_id))
 offset values memory=Returned(target_out,target_memory)->
 source_out=target_out /\source_memory=target_memory.
Proof.
 intros iw cfg context bound source_fuel target_fuel types body product base offset_product induction arguments lane_id group_id offset_id stride_id span_id
 lane group offset stride span first second values memory source_out source_memory target_out target_memory
 Context Body Ids Fresh Agreement ProductFresh BaseFresh OffsetFresh CounterFresh Lane Group Stride Span Values Source Target.
 unfold ordinary_terminal_loop_body in Source,Target.
 unfold make_bits in Source,Target.
 rewrite(normalize_bits_small iw Index(lane+group*span+offset*stride)ltac:(apply Values;cbn;auto 12))in Source.
 rewrite(normalize_bits_small iw Index offset ltac:(apply Values;cbn;auto 12))in Target.
 destruct(bind_runtime_values first(induction::arguments)(ScalarBinding(Bits Index(lane+group*span+offset*stride))::values))
 as[source_local|reason| |reason|reason]eqn:SourceBind;cbn[bind_execution]in Source;try discriminate.
 cbn[bind_runtime_values]in Target.
 destruct(bind_fresh second offset_id(ScalarBinding(Bits Index offset)))as[counter_local|reason| |reason|reason]eqn:Counter;
 cbn[bind_execution]in Target;try discriminate.
 destruct(bind_runtime_values counter_local arguments values)as[target_carried|reason| |reason|reason]eqn:Carried;
 cbn[bind_execution]in Target;try discriminate.
 assert(CounterFrame:environments_agree_below bound second counter_local)by(eapply fresh_binding_preserves_below;eassumption).
 assert(SourceCounterAgreement:environments_agree_below bound first counter_local)by(eapply environments_agree_below_trans;eassumption).
 assert(Preserve:forall id value,second id=Some value->target_carried id=Some value).
 { intros id value Existing;eapply bind_runtime_values_preserves_existing;[exact Carried|eapply bind_fresh_preserves_existing;[exact Counter|exact Existing]]. }
 eapply(tiled_callback_joint_completion iw cfg context bound source_fuel target_fuel types body product base offset_product induction arguments lane_id group_id offset_id stride_id span_id lane group offset stride span first counter_local source_local target_carried values memory source_out source_memory target_out target_memory);
 try eassumption.
 - apply Preserve;exact Lane.
 - apply Preserve;exact Group.
 - eapply bind_runtime_values_preserves_existing;[exact Carried|eapply bind_fresh_lookup;exact Counter].
 - apply Preserve;exact Stride.
 - apply Preserve;exact Span.
Qed.
