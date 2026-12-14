(** The accepted decoded reference exposes every actual, bounded source
    output event. No output trace is supplied by the caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR NormalizedDeclarations NormalizedStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence
 halfdot.HalfDotLoopCoverage integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe
 integer.SubgroupSourceRecipe integer.SubgroupSourceExecution integer.SubgroupSourceCoverage
 integer.SubgroupSourceWrites integer.SubgroupRootCaptures.
Import ListNotations.
Open Scope Z_scope.
Lemma subgroup_source_event_coordinate_bounds:forall events groups cols,
 0<=groups ->0<=cols ->
 map(fun event=>(source_event_group event,source_event_column event))events=
 flat_map(fun group=>map(fun column=>(group,column))(half_dot_iteration_indices 0(Z.to_nat cols)))
  (half_dot_iteration_indices 0(Z.to_nat groups)) ->
 Forall(fun event=>0<=source_event_group event<groups /\0<=source_event_column event<cols)events.
Proof.
 intros events groups cols Groups Cols Coordinates;apply Forall_forall;intros event Member.
 assert(Pair:In(source_event_group event,source_event_column event)
  (flat_map(fun group=>map(fun column=>(group,column))(half_dot_iteration_indices 0(Z.to_nat cols)))
   (half_dot_iteration_indices 0(Z.to_nat groups)))).
 { rewrite <-Coordinates;apply in_map_iff;exists event;split;[reflexivity|exact Member]. }
 apply in_flat_map in Pair as[group[Group Columns]].
 apply in_map_iff in Columns as[column[Pair Column]].
 injection Pair as SameGroup SameColumn.
 pose proof(half_dot_iteration_indices_bounds _ _ _ Group)as GroupBounds.
 pose proof(half_dot_iteration_indices_bounds _ _ _ Column)as ColumnBounds.
 rewrite Z2Nat.id in GroupBounds by exact Groups;rewrite Z2Nat.id in ColumnBounds by exact Cols;lia.
Qed.
Theorem subgroup_recipe_source_events:forall function plan recipe fuel cfg context entry memory values final groups,
 subgroup_check_native_recipe function plan=Some recipe ->
 check_execution_context Index64 context=Returned tt ->
 entry(source_groups(subgroup_recipe_source recipe))=Some(ScalarBinding(Bits Index groups)) ->
 0<=groups<scalar_half Index64 Index ->
 eval_region_in_context fuel Index64 cfg context ReturnExit[]
  (decoded_body(decoded_function_region(subgroup_recipe_decoded recipe)))entry memory=Returned(values,final) ->
 values=[] /\exists root events,
 eval_pure_prefix Index64 context(source_root_prefix(subgroup_recipe_source recipe))entry=Returned root /\
 subgroup_source_chain(subgroup_recipe_source recipe)cfg context memory events final /\
 Forall(subgroup_source_event_capture(subgroup_recipe_source recipe)context root)events /\
 Forall(fun event=>0<=source_event_group event<groups /\
  0<=source_event_column event<subgroup_column_count plan)events /\
 map(subgroup_source_output(subgroup_column_count plan))events=
  seq 0(Z.to_nat groups*Z.to_nat(subgroup_column_count plan)).
Proof.
 intros function plan recipe fuel cfg context entry memory values final groups Checked Context Groups GroupRange Run.
 destruct(subgroup_native_recipe_source_execution _ _ _ Checked)as[Decode Controls].
 destruct(subgroup_source_function_checked _ _ _ Decode)as[Decoded[Canonical[Constants[RowPure ColumnPure]]]].
 pose proof(subgroup_native_recipe_source_checks _ _ _ Checked)as Checks.
 unfold subgroup_native_source_checks in Checks;repeat rewrite Bool.andb_true_iff in Checks.
 destruct Checks as[[[[[Roots Address]Row]Epilogue]Word]Inputs].
 unfold subgroup_native_root_checks in Roots;repeat rewrite Bool.andb_true_iff in Roots.
 destruct Roots as[[[[[[Dimensions Count]Initial]Scales]Output]Position]Captures].
 destruct(subgroup_dimensions_source_bounds _ Dimensions)as[Cols[ColsOutputs[Outputs Rest]]].
 assert(ColumnRange:0<=subgroup_column_count plan<scalar_half Index64 Index)
 by(change(scalar_half Index64 Index)with 9223372036854775808;lia).
 rewrite(subgroup_source_function_execution _ _ _ Decode)in Run.
 unfold subgroup_source_kernel in Run.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context
  (subgroup_source_constants_pure _ Constants)Run)as[remaining[root[Root Tail]]].
 destruct(subgroup_recipe_root_loop_values function plan recipe cfg context entry root memory Checked Context Root)
 as[Zero[One Other]].
 unfold subgroup_source_controls_checkb in Controls;repeat rewrite Bool.andb_true_iff in Controls.
 destruct Controls as[[ZeroMember OneMember]ColumnMember].
 pose proof(subgroup_recipe_root_literal function plan recipe cfg context entry root memory
  (source_columns(subgroup_recipe_source recipe))Index(subgroup_column_count plan)Checked Context Root ColumnMember)as Columns.
 unfold make_bits in Columns;rewrite normalize_bits_small in Columns by(change(0<=subgroup_column_count plan<18446744073709551616);lia).
 assert(GroupValue:root(source_groups(subgroup_recipe_source recipe))=Some(ScalarBinding(Bits Index groups)))
 by(apply(pure_prefix_preserves_existing _ _ _ _ _ Root);exact Groups).
 destruct(subgroup_source_kernel_tail_events _ _ _ _ _ _ _ _ _ _ Context RowPure Zero One GroupValue
  GroupRange Columns ColumnRange Tail)as[Values[events[Chain[CapturesAgain Coordinates]]]].
 split;[exact Values|exists root,events;split;[exact Root|split;[exact Chain|split;[exact CapturesAgain|split]]]].
 - eapply subgroup_source_event_coordinate_bounds;[lia|lia|exact Coordinates].
 - eapply subgroup_source_coordinates_complete;[lia|lia|exact Coordinates].
Qed.
