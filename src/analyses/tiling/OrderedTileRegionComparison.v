(** Exact full groups and cleanup for the actual decoded tile region. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR StridedLaneChunks TypedLoopResultComparison.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStraightRegion tiling.OrderedTileAffinePrefix tiling.TiledRuntimeCallbacks execution.TerminalValueLoopExecution.
From Kcert.Analyses Require Import tiling.OrderedTileLoopComparison tiling.OrderedTileIndexBounds execution.OrdinaryLoopResults execution.StructuredBindingFrame memory.RankOneAccess.
From Kcert.Analyses Require Import execution.StructuredBodyCorrespondence.
Import ListNotations.
Open Scope Z_scope.
Definition tile_counter_group_region base lower step induction arguments group_args inner_results types body :=
 RegionDo(ForInstruction base(base+2)%nat(base+1)%nat(base+12)%nat arguments group_args inner_results types
 (fold_right RegionDo body(tile_affine_prefix(base+7)%nat(base+8)%nat(base+9)%nat induction lower(base+11)%nat(base+12)%nat step(base+3)%nat)))
 (RegionEnd YieldExit inner_results).
Definition tile_counter_cleanup_region base lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body :=
 RegionDo(ForInstruction base(base+4)%nat(base+1)%nat(base+11)%nat group_args outer_args group_results types
 (tile_counter_group_region base lower step induction arguments group_args inner_results types body))
 (RegionDo(ForInstruction(base+6)%nat upper step induction arguments group_results tail_results types body)(RegionEnd YieldExit tail_results)).
Theorem tile_counter_cleanup_region_joint_completion : forall iw cfg context base source_fuel target_fuel width stride lane rows cap
 lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body
 first second values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->bounded_structured_regionb base body=true->
 identities_below base(induction::arguments)->~In induction arguments->environments_agree_below base first second->
 Forall(fun id=>(base<=id)%nat)group_args->Forall(fun id=>(base<=id)%nat)group_results->
 (0<width)%nat->0<stride->0<=lane<stride->0<=rows<cap->
 cap+stride<scalar_half iw Index->Z.of_nat width*stride<scalar_half iw Index->
 runtime_arguments_check iw types values=true->
 second lower=Some(ScalarBinding(Bits Index lane))->second upper=Some(ScalarBinding(Bits Index rows))->
 second step=Some(ScalarBinding(Bits Index stride))->lookup_bindings second outer_args=Returned values->
 second base=Some(ScalarBinding(Bits Index 0))->second(base+1)%nat=Some(ScalarBinding(Bits Index 1))->
 second(base+2)%nat=Some(ScalarBinding(Bits Index(Z.of_nat width)))->
 second(base+3)%nat=Some(ScalarBinding(Bits Index(Z.of_nat width*stride)))->
 second(base+4)%nat=Some(ScalarBinding(Bits Index(rows/(Z.of_nat width*stride))))->
 second(base+6)%nat=Some(ScalarBinding(Bits Index(lane+rows/(Z.of_nat width*stride)*(Z.of_nat width*stride))))->
 run_runtime_for source_fuel iw types(ordinary_terminal_loop_body source_fuel iw cfg context first induction arguments types body)
 lane rows stride values memory=Returned(source_out,source_memory)->
 eval_region_in_context target_fuel iw cfg context YieldExit types
 (tile_counter_cleanup_region base lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 second memory=Returned(target_out,target_memory)->
 source_out=target_out /\source_memory=target_memory.
Proof.
 intros iw cfg context base source_fuel target_fuel width stride lane rows cap lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body
 first second values memory source_out source_memory target_out target_memory Context Body Ids Fresh Agreement ArgumentsFresh ResultsFresh
 Width Stride Lane Rows Cap Span Values Lower Upper Step Initial Zero One WidthBinding SpanBinding GroupsBinding TailBinding Source Target.
 assert(Wide:0<Z.of_nat width)by lia.
 pose proof(tile_controls_signed_bounds iw(Z.of_nat width)stride lane rows cap Wide Stride Lane Rows Cap Span)as Controls.
 assert(WidthRange:0<Z.of_nat width<scalar_half iw Index)by(pose proof(Controls (Z.of_nat width) ltac:(cbn;auto 14));lia).
 assert(RowsRange:0<=rows<scalar_half iw Index)by(pose proof(Controls rows ltac:(cbn;auto 14));lia).
 pose proof(lane_counter_tiling_preserves_complete_execution runtime_binding width source_fuel iw(runtime_arguments_check iw types)
 (ordinary_terminal_loop_body source_fuel iw cfg context first induction arguments types body)lane rows stride values memory source_out source_memory
 Width ltac:(lia)Stride Lane RowsRange Values Source)as Tiled.
 unfold run_lane_counter_tiled_for in Tiled.
 destruct(run_typed_for(Z.to_nat(rows/(Z.of_nat width*stride)))iw(runtime_arguments_check iw types)
 (strided_counter_group_body lane width stride iw(runtime_arguments_check iw types)
 (ordinary_terminal_loop_body source_fuel iw cfg context first induction arguments types body))
 0(rows/(Z.of_nat width*stride))1 values memory)as[[carried middle]|reason| |reason|reason]eqn:SourceGroups;
 cbn[bind_execution]in Tiled;try discriminate.
 destruct target_fuel as[|target_fuel];unfold tile_counter_cleanup_region in Target;
 cbn[eval_region_in_context]in Target;rewrite Context in Target;cbn[bind_execution]in Target;try discriminate.
 destruct(eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
 (ForInstruction base(base+4)%nat(base+1)%nat(base+11)%nat group_args outer_args group_results types
 (tile_counter_group_region base lower step induction arguments group_args inner_results types body))second memory)
 as[[group_after group_memory]|reason| |reason|reason]eqn:GroupInstruction;cbn[bind_execution]in Target;try discriminate.
 destruct(actual_loop_runtime_result target_fuel iw cfg context base(base+4)%nat(base+1)%nat(base+11)%nat group_args outer_args group_results types
 (tile_counter_group_region base lower step induction arguments group_args inner_results types body)second memory group_after group_memory
 0(rows/(Z.of_nat width*stride))1 values Context Zero GroupsBinding One Initial GroupInstruction)as[group_values[TargetGroups GroupBind]].
 assert(Half:1<scalar_half iw Index)by(destruct iw;vm_compute;reflexivity).
 assert(QuotientRange:0<=rows/(Z.of_nat width*stride)<scalar_half iw Index)by(apply Controls;cbn;auto 14).
 rewrite(signed_nonnegative_index iw 0 ltac:(lia)),(signed_nonnegative_index iw(rows/(Z.of_nat width*stride))QuotientRange),
 (signed_nonnegative_index iw 1 ltac:(lia))in TargetGroups.
 assert(CanonicalGroups:run_runtime_for(Z.to_nat(rows/(Z.of_nat width*stride)))iw types
 (fun group current current_memory=>run_runtime_for width iw types
 (fun offset=>ordinary_terminal_loop_body source_fuel iw cfg context first induction arguments types body(lane+group*(Z.of_nat width*stride)+offset*stride))
 0(Z.of_nat width)1 current current_memory)0(rows/(Z.of_nat width*stride))1 values memory=Returned(carried,middle)).
 { eapply typed_for_complete_body_transport;[|exact SourceGroups].
   intros group current current_memory next written GroupRun;unfold strided_counter_group_body in GroupRun.
   eapply typed_for_complete_body_transport;[|exact GroupRun].
   intros offset current_values current_state next_values next_state Callback.
   replace(lane+group*(Z.of_nat width*stride)+offset*stride)with(lane+Z.of_nat width*stride*group+stride*offset)by ring;exact Callback. }
 assert(GroupEqual:carried=group_values /\middle=group_memory).
 { eapply(ordered_tile_groups_joint_completion iw cfg context base (Z.to_nat(rows/(Z.of_nat width*stride)))width source_fuel target_fuel types body
 (base+7)%nat(base+8)%nat(base+9)%nat induction arguments lower(base+11)%nat(base+12)%nat step(base+3)%nat base(base+2)%nat(base+1)%nat group_args inner_results
 lane(rows/(Z.of_nat width*stride))(Z.of_nat width)stride(Z.of_nat width*stride)first second values memory carried middle group_values group_memory);
 try eassumption;try lia.
   - intros group Group;unfold value_well_formed;pose proof(index_half_modulus iw);lia.
   - intros group Group offset Offset z Member.
     eapply(tile_affine_well_formed iw(Z.of_nat width)stride lane rows cap group offset);eassumption. }
 destruct GroupEqual as[SameValues SameMemory];subst group_values group_memory.
 assert(GroupFrame:environments_agree_below base first group_after).
 { eapply environments_agree_below_trans;[exact Agreement|].
   eapply fresh_runtime_values_preserve_below;[exact ResultsFresh|exact GroupBind]. }
 assert(Preserve:forall id value,second id=Some value->group_after id=Some value)by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 pose proof(successful_runtime_results_readback _ _ _ _ GroupBind)as TailInitial.
 destruct(actual_loop_yield_runtime_result target_fuel iw cfg context(base+6)%nat upper step induction arguments group_results tail_results types body group_after middle target_out target_memory
 (lane+rows/(Z.of_nat width*stride)*(Z.of_nat width*stride))rows stride carried Context(Preserve _ _ TailBinding)(Preserve _ _ Upper)(Preserve _ _ Step)TailInitial Target)
 as[tail_fuel TargetTail].
 rewrite(signed_nonnegative_index iw(lane+rows/(Z.of_nat width*stride)*(Z.of_nat width*stride))ltac:(apply Controls;cbn;auto 14)),
 (signed_nonnegative_index iw rows RowsRange),(signed_nonnegative_index iw stride ltac:(pose proof(Controls stride ltac:(cbn;auto 14));lia))in TargetTail.
 replace(lane+Z.of_nat width*stride*(rows/(Z.of_nat width*stride)))with(lane+rows/(Z.of_nat width*stride)*(Z.of_nat width*stride))in Tiled by ring.
 eapply typed_for_joint_completion;[|exact Tiled|exact TargetTail].
 intros index current current_memory first_out first_memory second_out second_memory First Second.
 eapply(ordinary_structured_callbacks_joint_completion iw cfg context base source_fuel tail_fuel types body induction arguments index first group_after current current_memory first_out first_memory second_out second_memory);eassumption.
Qed.
