(** Exact quotient factoring through full tile groups. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR TypedLoopResultComparison.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import tiling.TileQuotientLocal tiling.TileQuotientCallbacks rewrite.PureRewriteSyntax tiling.OrderedTileAffinePrefix tiling.OrderedTileRegionComparison execution.OrdinaryLoopResults execution.TerminalValueLoopExecution execution.StructuredBindingFrame execution.IterationFootprints memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.
Definition factored_tile_group_region base divisor lower step induction arguments group_args inner_results types body:=
 tile_counter_group_region base lower step induction arguments group_args inner_results types
 (pure_region(tile_quotient_map induction divisor(base+11)%nat base)body).
Theorem tile_quotient_group_callback_joint_completion:forall iw cfg context source_fuel target_fuel base divisor types body
 lower step induction arguments group_args inner_results lane group width stride env values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->tile_quotient_flat_regionb body=true->
 0<width<scalar_half iw Index->0<stride->0<=lane<stride->0<=group->value_well_formed iw(Bits Index group)->
 env base=Some(ScalarBinding(Bits Index 0))->env(base+1)%nat=Some(ScalarBinding(Bits Index 1))->
 env(base+2)%nat=Some(ScalarBinding(Bits Index width))->env(base+3)%nat=Some(ScalarBinding(Bits Index(width*stride)))->
 env lower=Some(ScalarBinding(Bits Index lane))->env step=Some(ScalarBinding(Bits Index stride))->
 env divisor=Some(ScalarBinding(Bits Index(width*stride)))->
 (forall offset,0<=offset<width->forall z,In z[lane;group;offset;stride;width*stride;group*(width*stride);
 lane+group*(width*stride);offset*stride;lane+group*(width*stride)+offset*stride]->value_well_formed iw(Bits Index z))->
 ordinary_terminal_loop_body source_fuel iw cfg context env(base+11)%nat group_args types
 (tile_counter_group_region base lower step induction arguments group_args inner_results types body)group values memory=Returned(source_out,source_memory)->
 ordinary_terminal_loop_body target_fuel iw cfg context env(base+11)%nat group_args types
 (factored_tile_group_region base divisor lower step induction arguments group_args inner_results types body)group values memory=Returned(target_out,target_memory)->
 source_out=target_out/\source_memory=target_memory.
Proof.
 intros iw cfg context source_fuel target_fuel base divisor types body lower step induction arguments group_args inner_results lane group width stride env values memory source_out source_memory target_out target_memory
 Context Body Width Stride LaneRange GroupRange GroupValid Zero One WidthBinding Span Lane Step Divisor Values Source Target.
 unfold ordinary_terminal_loop_body in Source,Target;unfold make_bits in Source,Target.
 rewrite(normalize_bits_small _ _ _ GroupValid)in Source,Target;cbn[bind_runtime_values]in Source,Target.
 destruct(bind_fresh env(base+11)%nat(ScalarBinding(Bits Index group)))as[group_bound|reason| |reason|reason]eqn:GroupBind;
 cbn[bind_execution]in Source,Target;try discriminate.
 destruct(bind_runtime_values group_bound group_args values)as[group_local|reason| |reason|reason]eqn:ArgumentsBind;
 cbn[bind_execution]in Source,Target;try discriminate.
 assert(Preserve:forall id value,env id=Some value->group_local id=Some value).
 { intros id value Existing;eapply bind_runtime_values_preserves_existing;[exact ArgumentsBind|eapply bind_fresh_preserves_existing;[exact GroupBind|exact Existing]]. }
 assert(Initial:lookup_bindings group_local group_args=Returned values)by(eapply successful_runtime_results_readback;exact ArgumentsBind).
 unfold tile_counter_group_region in Source;unfold factored_tile_group_region,tile_counter_group_region in Target.
 destruct(actual_loop_yield_runtime_result source_fuel iw cfg context base(base+2)%nat(base+1)%nat(base+12)%nat arguments group_args inner_results types
 (fold_right RegionDo body(tile_affine_prefix(base+7)%nat(base+8)%nat(base+9)%nat induction lower(base+11)%nat(base+12)%nat step(base+3)%nat))
 group_local memory source_out source_memory 0 width 1 values Context(Preserve _ _ Zero)(Preserve _ _ WidthBinding)(Preserve _ _ One)Initial Source)as[first_remaining First].
 destruct(actual_loop_yield_runtime_result target_fuel iw cfg context base(base+2)%nat(base+1)%nat(base+12)%nat arguments group_args inner_results types
 (fold_right RegionDo(pure_region(tile_quotient_map induction divisor(base+11)%nat base)body)
 (tile_affine_prefix(base+7)%nat(base+8)%nat(base+9)%nat induction lower(base+11)%nat(base+12)%nat step(base+3)%nat))
 group_local memory target_out target_memory 0 width 1 values Context(Preserve _ _ Zero)(Preserve _ _ WidthBinding)(Preserve _ _ One)Initial Target)as[second_remaining Second].
 assert(Half:1<scalar_half iw Index)by(destruct iw;vm_compute;reflexivity).
 rewrite(signed_nonnegative_index iw 0 ltac:(lia)),(signed_nonnegative_index iw width ltac:(lia)),(signed_nonnegative_index iw 1 ltac:(lia))in First,Second.
 eapply typed_for_invariant_joint_completion with(invariant:=fun offset=>0<=offset)(index:=0)(upper:=width)(step:=1);[lia| | |exact First|exact Second].
 - intros;lia.
 - intros offset carried current first_out first_memory second_out second_memory Nonnegative Active FirstBody SecondBody.
   eapply(tile_quotient_affine_callback_joint_completion iw cfg context first_remaining second_remaining types body
    (base+7)%nat(base+8)%nat(base+9)%nat induction arguments lower(base+11)%nat(base+12)%nat step(base+3)%nat divisor base
    lane group offset width stride group_local carried current first_out first_memory second_out second_memory);
    try eassumption;try lia;try(apply Preserve;assumption).
   + eapply bind_runtime_values_preserves_existing;[exact ArgumentsBind|eapply bind_fresh_lookup;exact GroupBind].
   + intros z Member;apply(Values offset ltac:(lia)z Member).
Qed.
Theorem tile_quotient_groups_joint_completion:forall iw cfg context source_fuel target_fuel base divisor types body
 lower step induction arguments group_args inner_results lane groups width stride env values memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->tile_quotient_flat_regionb body=true->
 0<width<scalar_half iw Index->0<stride->0<=lane<stride->
 (forall group,0<=group<groups->value_well_formed iw(Bits Index group))->
 env base=Some(ScalarBinding(Bits Index 0))->env(base+1)%nat=Some(ScalarBinding(Bits Index 1))->
 env(base+2)%nat=Some(ScalarBinding(Bits Index width))->env(base+3)%nat=Some(ScalarBinding(Bits Index(width*stride)))->
 env lower=Some(ScalarBinding(Bits Index lane))->env step=Some(ScalarBinding(Bits Index stride))->
 env divisor=Some(ScalarBinding(Bits Index(width*stride)))->
 (forall group,0<=group<groups->forall offset,0<=offset<width->forall z,
 In z[lane;group;offset;stride;width*stride;group*(width*stride);lane+group*(width*stride);offset*stride;lane+group*(width*stride)+offset*stride]->value_well_formed iw(Bits Index z))->
 run_runtime_for source_fuel iw types(ordinary_terminal_loop_body source_fuel iw cfg context env(base+11)%nat group_args types
 (tile_counter_group_region base lower step induction arguments group_args inner_results types body))0 groups 1 values memory=Returned(source_out,source_memory)->
 run_runtime_for target_fuel iw types(ordinary_terminal_loop_body target_fuel iw cfg context env(base+11)%nat group_args types
 (factored_tile_group_region base divisor lower step induction arguments group_args inner_results types body))0 groups 1 values memory=Returned(target_out,target_memory)->
 source_out=target_out/\source_memory=target_memory.
Proof.
 intros iw cfg context source_fuel target_fuel base divisor types body lower step induction arguments group_args inner_results lane groups width stride env values memory source_out source_memory target_out target_memory
 Context Body Width Stride Lane GroupValid Zero One WidthBinding Span LaneBinding Step Divisor Values Source Target.
 eapply typed_for_invariant_joint_completion with(invariant:=fun group=>0<=group)(index:=0)(upper:=groups)(step:=1);[lia| | |exact Source|exact Target].
 - intros;lia.
 - intros group carried current first_out first_memory second_out second_memory Nonnegative Active FirstBody SecondBody.
   eapply(tile_quotient_group_callback_joint_completion iw cfg context source_fuel target_fuel base divisor types body lower step induction arguments group_args inner_results
    lane group width stride env carried current first_out first_memory second_out second_memory);try eassumption.
   + apply GroupValid;lia.
   + intros offset Offset z Member;apply(Values group ltac:(lia)offset Offset z Member).
Qed.
