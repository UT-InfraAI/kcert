(** Complete instruction comparison for quotient factoring in ordered tiles. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR TypedLoopResultComparison.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import tiling.TileQuotientLocal tiling.TileQuotientRegion tiling.OrderedTileControlPrefix tiling.OrderedTileIndexBounds tiling.OrderedTileRegionComparison execution.OrdinaryLoopResults execution.TerminalValueLoopExecution execution.StructuredBindingFrame execution.IterationFootprints memory.RankOneAccess base.BoundedEnvironment execution.BoundedStraightRegion prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.PurePrefixPositiveAgreement.
Import ListNotations.
Open Scope Z_scope.
Definition quotient_scoped_instruction base divisor width stride lower upper step induction arguments initial results outer_args group_args group_results inner_results tail_results types body:=
 ForInstruction lower step step(base+10)%nat outer_args initial results types
 (fold_right RegionDo(factored_tile_cleanup_region base divisor lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 (tile_control_prefix base width stride lower upper)).
Theorem tile_quotient_scoped_joint_completion:forall iw cfg context base divisor bound source_fuel target_fuel width stride lane rows cap
 lower upper step induction arguments initial results outer_args group_args group_results inner_results tail_results types body
 env values memory source_local source_memory target_local target_memory,
 check_execution_context iw context=Returned tt->bounded_straight_value_regionb bound body=true->tile_quotient_flat_regionb body=true->
 identities_below bound(induction::arguments)->(0<width)%nat->0<stride->0<=lane<stride->0<=rows<cap->
 cap+stride<scalar_half iw Index->Z.of_nat width*stride<scalar_half iw Index->
 env lower=Some(ScalarBinding(Bits Index lane))->env upper=Some(ScalarBinding(Bits Index rows))->env step=Some(ScalarBinding(Bits Index stride))->
 env divisor=Some(ScalarBinding(Bits Index(Z.of_nat width*stride)))->lookup_bindings env initial=Returned values->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
 (ForInstruction lower step step(base+10)%nat outer_args initial results types
 (fold_right RegionDo(tile_counter_cleanup_region base lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 (tile_control_prefix base(Z.of_nat width)stride lower upper)))env memory=Returned(source_local,source_memory)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
 (quotient_scoped_instruction base divisor(Z.of_nat width)stride lower upper step induction arguments initial results outer_args group_args group_results inner_results tail_results types body)
 env memory=Returned(target_local,target_memory)->
 source_local=target_local/\source_memory=target_memory.
Proof.
 intros iw cfg context base divisor bound source_fuel target_fuel width stride lane rows cap lower upper step induction arguments initial results outer_args group_args group_results inner_results tail_results types body
 env values memory source_local source_memory target_local target_memory Context Body Flat Ids Width Stride Lane Rows Cap Span Lower Upper Step Divisor Initial Source Target.
 unfold quotient_scoped_instruction in Target.
 assert(Wide:0<Z.of_nat width)by lia.
 pose proof(tile_controls_signed_bounds iw(Z.of_nat width)stride lane rows cap Wide Stride Lane Rows Cap Span)as Bounds.
 destruct(actual_loop_runtime_result source_fuel iw cfg context lower step step(base+10)%nat outer_args initial results types
 (fold_right RegionDo(tile_counter_cleanup_region base lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 (tile_control_prefix base(Z.of_nat width)stride lower upper))env memory source_local source_memory
 lane stride stride values Context Lower Step Step Initial Source)as[source_out[SourceLoop SourceBind]].
 destruct(actual_loop_runtime_result target_fuel iw cfg context lower step step(base+10)%nat outer_args initial results types
 (fold_right RegionDo(factored_tile_cleanup_region base divisor lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 (tile_control_prefix base(Z.of_nat width)stride lower upper))env memory target_local target_memory
 lane stride stride values Context Lower Step Step Initial Target)as[target_out[TargetLoop TargetBind]].
 assert(LaneRange:0<=lane<scalar_half iw Index)by(apply Bounds;cbn;auto 14).
 assert(StrideRange:0<=stride<scalar_half iw Index)by(apply Bounds;cbn;auto 14).
 rewrite(signed_nonnegative_index iw lane LaneRange),(signed_nonnegative_index iw stride StrideRange)in SourceLoop,TargetLoop.
 pose proof(typed_for_single_iteration_result runtime_binding source_fuel iw(runtime_arguments_check iw types)
 (ordinary_terminal_loop_body source_fuel iw cfg context env(base+10)%nat outer_args types
 (fold_right RegionDo(tile_counter_cleanup_region base lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 (tile_control_prefix base(Z.of_nat width)stride lower upper)))lane stride stride values memory source_out source_memory ltac:(lia)ltac:(lia)SourceLoop)as SourceBody.
 pose proof(typed_for_single_iteration_result runtime_binding target_fuel iw(runtime_arguments_check iw types)
 (ordinary_terminal_loop_body target_fuel iw cfg context env(base+10)%nat outer_args types
 (fold_right RegionDo(factored_tile_cleanup_region base divisor lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 (tile_control_prefix base(Z.of_nat width)stride lower upper)))lane stride stride values memory target_out target_memory ltac:(lia)ltac:(lia)TargetLoop)as TargetBody.
 unfold ordinary_terminal_loop_body in SourceBody,TargetBody;unfold make_bits in SourceBody,TargetBody.
 assert(LaneValid:value_well_formed iw(Bits Index lane))by(unfold value_well_formed;pose proof(index_half_modulus iw);lia).
 rewrite(normalize_bits_small _ _ _ LaneValid)in SourceBody,TargetBody;cbn[bind_runtime_values]in SourceBody,TargetBody.
 destruct(bind_fresh env(base+10)%nat(ScalarBinding(Bits Index lane)))as[root_bound|reason| |reason|reason]eqn:Root;
 cbn[bind_execution]in SourceBody,TargetBody;try discriminate.
 destruct(bind_runtime_values root_bound outer_args values)as[root_local|reason| |reason|reason]eqn:RootArgs;
 cbn[bind_execution]in SourceBody,TargetBody;try discriminate.
 assert(RootPreserve:forall id value,env id=Some value->root_local id=Some value).
 { intros id value Existing;eapply bind_runtime_values_preserves_existing;[exact RootArgs|eapply bind_fresh_preserves_existing;[exact Root|exact Existing]]. }
 destruct(successful_pure_prefix_entry(tile_control_prefix base(Z.of_nat width)stride lower upper)source_fuel iw cfg context YieldExit types
 (tile_counter_cleanup_region base lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 root_local memory source_out source_memory Context ltac:(reflexivity)SourceBody)as[first_remaining[controls[ControlRun Following]]].
 destruct(successful_pure_prefix_entry(tile_control_prefix base(Z.of_nat width)stride lower upper)target_fuel iw cfg context YieldExit types
 (factored_tile_cleanup_region base divisor lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 root_local memory target_out target_memory Context ltac:(reflexivity)TargetBody)as[second_remaining[second_controls[SecondControlRun SecondFollowing]]].
 rewrite ControlRun in SecondControlRun;injection SecondControlRun as EqualControls;subst second_controls.
 destruct(tile_control_prefix_values iw context base(Z.of_nat width)stride lower upper lane rows root_local controls ltac:(nia)Context
 (RootPreserve _ _ Lower)(RootPreserve _ _ Upper)
 (tile_controls_well_formed iw(Z.of_nat width)stride lane rows cap Wide Stride Lane Rows Cap Span)ControlRun)
 as[ControlFrame[Zero[One[WidthBinding[SpanBinding[GroupsBinding TailBinding]]]]]].
 assert(Preserve:forall id value,env id=Some value->controls id=Some value).
 { intros id value Existing;eapply pure_prefix_preserves_existing;[exact ControlRun|apply RootPreserve;exact Existing]. }
 assert(OuterInitial:lookup_bindings controls outer_args=Returned values).
 { eapply existing_runtime_bindings_lookup;[eapply pure_prefix_preserves_existing;exact ControlRun|eapply successful_runtime_results_readback;exact RootArgs]. }
 assert(Equal:source_out=target_out/\source_memory=target_memory).
 { eapply(tile_quotient_cleanup_joint_completion iw cfg context base divisor bound first_remaining second_remaining width stride lane rows cap
 lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body controls values memory source_out source_memory target_out target_memory);
 try eassumption;apply Preserve;assumption. }
 destruct Equal as[SameValues SameMemory];subst target_out target_memory.
 rewrite SourceBind in TargetBind;injection TargetBind as EqualLocal;split;congruence.
Qed.
