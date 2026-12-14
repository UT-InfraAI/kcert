(** Full groups use the factored quotient. The cleanup keeps the source body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR TypedLoopResultComparison.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import tiling.TileQuotientLocal tiling.TileQuotientLoops rewrite.PureRewriteSyntax tiling.OrderedTileRegionComparison tiling.OrderedTileIndexBounds execution.OrdinaryLoopResults execution.TerminalValueLoopExecution execution.StructuredBindingFrame execution.IterationFootprints memory.RankOneAccess base.BoundedEnvironment execution.BoundedStraightRegion tiling.TiledRuntimeCallbacks.
Import ListNotations.
Open Scope Z_scope.
Definition factored_tile_cleanup_region base divisor lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body:=
 RegionDo(ForInstruction base(base+4)%nat(base+1)%nat(base+11)%nat group_args outer_args group_results types
 (factored_tile_group_region base divisor lower step induction arguments group_args inner_results types body))
 (RegionDo(ForInstruction(base+6)%nat upper step induction arguments group_results tail_results types body)(RegionEnd YieldExit tail_results)).
Theorem tile_quotient_cleanup_joint_completion:forall iw cfg context base divisor bound source_fuel target_fuel width stride lane rows cap
 lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body env values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->bounded_straight_value_regionb bound body=true->tile_quotient_flat_regionb body=true->
 identities_below bound(induction::arguments)->(0<width)%nat->0<stride->0<=lane<stride->0<=rows<cap->
 cap+stride<scalar_half iw Index->Z.of_nat width*stride<scalar_half iw Index->
 env lower=Some(ScalarBinding(Bits Index lane))->env upper=Some(ScalarBinding(Bits Index rows))->
 env step=Some(ScalarBinding(Bits Index stride))->env divisor=Some(ScalarBinding(Bits Index(Z.of_nat width*stride)))->
 lookup_bindings env outer_args=Returned values->
 env base=Some(ScalarBinding(Bits Index 0))->env(base+1)%nat=Some(ScalarBinding(Bits Index 1))->
 env(base+2)%nat=Some(ScalarBinding(Bits Index(Z.of_nat width)))->env(base+3)%nat=Some(ScalarBinding(Bits Index(Z.of_nat width*stride)))->
 env(base+4)%nat=Some(ScalarBinding(Bits Index(rows/(Z.of_nat width*stride))))->
 env(base+6)%nat=Some(ScalarBinding(Bits Index(lane+rows/(Z.of_nat width*stride)*(Z.of_nat width*stride))))->
 eval_region_in_context source_fuel iw cfg context YieldExit types
 (tile_counter_cleanup_region base lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 env memory=Returned(source_out,source_memory)->
 eval_region_in_context target_fuel iw cfg context YieldExit types
 (factored_tile_cleanup_region base divisor lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body)
 env memory=Returned(target_out,target_memory)->
 source_out=target_out/\source_memory=target_memory.
Proof.
 intros iw cfg context base divisor bound source_fuel target_fuel width stride lane rows cap lower upper step induction arguments outer_args group_args group_results inner_results tail_results types body env values memory source_out source_memory target_out target_memory
 Context Body Flat Ids Width Stride Lane Rows Cap Span Lower Upper Step Divisor Initial Zero One WidthBinding SpanBinding GroupsBinding TailBinding Source Target.
 assert(Wide:0<Z.of_nat width)by lia.
 pose proof(tile_controls_signed_bounds iw(Z.of_nat width)stride lane rows cap Wide Stride Lane Rows Cap Span)as Controls.
 assert(WidthRange:0<Z.of_nat width<scalar_half iw Index)by(pose proof(Controls (Z.of_nat width)ltac:(cbn;auto 14));lia).
 assert(Half:1<scalar_half iw Index)by(destruct iw;vm_compute;reflexivity).
 assert(QuotientRange:0<=rows/(Z.of_nat width*stride)<scalar_half iw Index)by(apply Controls;cbn;auto 14).
 destruct source_fuel as[|source_fuel];unfold tile_counter_cleanup_region in Source;
 cbn[eval_region_in_context]in Source;rewrite Context in Source;cbn[bind_execution]in Source;try discriminate.
 destruct target_fuel as[|target_fuel];unfold factored_tile_cleanup_region in Target;
 cbn[eval_region_in_context]in Target;rewrite Context in Target;cbn[bind_execution]in Target;try discriminate.
 destruct(eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
 (ForInstruction base(base+4)%nat(base+1)%nat(base+11)%nat group_args outer_args group_results types
 (tile_counter_group_region base lower step induction arguments group_args inner_results types body))env memory)
 as[[first_local first_memory]|reason| |reason|reason]eqn:FirstInstruction;cbn[bind_execution]in Source;try discriminate.
 destruct(eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
 (ForInstruction base(base+4)%nat(base+1)%nat(base+11)%nat group_args outer_args group_results types
 (factored_tile_group_region base divisor lower step induction arguments group_args inner_results types body))env memory)
 as[[second_local second_memory]|reason| |reason|reason]eqn:SecondInstruction;cbn[bind_execution]in Target;try discriminate.
 destruct(actual_loop_runtime_result source_fuel iw cfg context base(base+4)%nat(base+1)%nat(base+11)%nat group_args outer_args group_results types
 (tile_counter_group_region base lower step induction arguments group_args inner_results types body)env memory first_local first_memory
 0(rows/(Z.of_nat width*stride))1 values Context Zero GroupsBinding One Initial FirstInstruction)as[first_values[FirstLoop FirstBind]].
 destruct(actual_loop_runtime_result target_fuel iw cfg context base(base+4)%nat(base+1)%nat(base+11)%nat group_args outer_args group_results types
 (factored_tile_group_region base divisor lower step induction arguments group_args inner_results types body)env memory second_local second_memory
 0(rows/(Z.of_nat width*stride))1 values Context Zero GroupsBinding One Initial SecondInstruction)as[second_values[SecondLoop SecondBind]].
 rewrite(signed_nonnegative_index iw 0 ltac:(lia)),(signed_nonnegative_index iw(rows/(Z.of_nat width*stride))QuotientRange),
 (signed_nonnegative_index iw 1 ltac:(lia))in FirstLoop,SecondLoop.
 assert(Equal:first_values=second_values/\first_memory=second_memory).
 { eapply(tile_quotient_groups_joint_completion iw cfg context source_fuel target_fuel base divisor types body lower step induction arguments group_args inner_results
 lane(rows/(Z.of_nat width*stride))(Z.of_nat width)stride env values memory first_values first_memory second_values second_memory);try eassumption.
 - intros group Group;unfold value_well_formed;pose proof(index_half_modulus iw);lia.
 - intros group Group offset Offset z Member;eapply(tile_affine_well_formed iw(Z.of_nat width)stride lane rows cap group offset);eassumption. }
 destruct Equal as[EqualValues EqualMemory];subst second_values second_memory.
 rewrite FirstBind in SecondBind;injection SecondBind as EqualLocal;subst second_local.
 assert(Preserve:forall id value,env id=Some value->first_local id=Some value)by(intros;eapply bind_runtime_values_preserves_existing;eassumption).
 pose proof(successful_runtime_results_readback _ _ _ _ FirstBind)as TailInitial.
 destruct(actual_loop_yield_runtime_result source_fuel iw cfg context(base+6)%nat upper step induction arguments group_results tail_results types body first_local first_memory source_out source_memory
 (lane+rows/(Z.of_nat width*stride)*(Z.of_nat width*stride))rows stride first_values Context(Preserve _ _ TailBinding)(Preserve _ _ Upper)(Preserve _ _ Step)TailInitial Source)as[first_remaining FirstTail].
 destruct(actual_loop_yield_runtime_result target_fuel iw cfg context(base+6)%nat upper step induction arguments group_results tail_results types body first_local first_memory target_out target_memory
 (lane+rows/(Z.of_nat width*stride)*(Z.of_nat width*stride))rows stride first_values Context(Preserve _ _ TailBinding)(Preserve _ _ Upper)(Preserve _ _ Step)TailInitial Target)as[second_remaining SecondTail].
 eapply typed_for_joint_completion;[|exact FirstTail|exact SecondTail].
 intros index carried current first_out first_final second_out second_final FirstBody SecondBody.
 eapply(ordinary_straight_callbacks_joint_completion iw cfg context bound first_remaining second_remaining types body induction arguments index
 first_local first_local carried current first_out first_final second_out second_final);try eassumption.
 apply environments_agree_below_refl.
Qed.
