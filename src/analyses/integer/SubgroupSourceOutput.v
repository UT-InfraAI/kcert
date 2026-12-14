(** Extract the actual K fold and unchanged epilogue of one source output.
    The payload observer uses the original decoded epilogue, at fixed fuel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext I32Subgroup.
From Kcert.Analyses Require Import prefix.PrefixExecution prefix.PurePrefix prefix.PurePrefixCorrespondence
 integer.SubgroupSourceExecution integer.SourceI32Fold integer.I32SubgroupEpilogue
 integer.SubgroupObserverFuel integer.I32SubgroupMemory execution.StructuredBindingFrame.
Import ListNotations.
Open Scope Z_scope.
Definition subgroup_source_fold_body syntax fuel cfg context parent:runtime_loop_body:=
 fun index carried memory=>bind_execution
  (bind_runtime_values parent[source_induction syntax;source_carry syntax]
   (ScalarBinding(make_bits Index64 Index index)::carried))
  (fun env=>eval_region_in_context fuel Index64 cfg context YieldExit[ScalarType(Integer W32)]
   (source_word_region syntax)env memory).
Definition subgroup_source_payload_observer syntax cfg context parent memory value:=
 match bind_runtime_values parent[source_sum syntax][source_i32_binding value]with
 |Returned after=>observe_subgroup_epilogue(source_epilogue syntax)6 cfg context after memory
 |_=>None end.
Theorem subgroup_source_output_write:forall syntax cfg context environment memory fuel final parent count initial term view index,
 check_execution_context Index64 context=Returned tt ->
 forallb pure_prefix_instruction(source_column_prefix syntax)=true ->
 eval_pure_prefix Index64 context(source_column_prefix syntax)environment=Returned parent ->
 parent(source_zero syntax)=Some(ScalarBinding(Bits Index 0)) ->
 parent(source_one syntax)=Some(ScalarBinding(Bits Index 1)) ->
 parent(source_count syntax)=Some(ScalarBinding(Bits Index(Z.of_nat count))) ->
 parent(source_initial syntax)=Some(source_i32_binding initial) ->
 0<=Z.of_nat count<scalar_half Index64 Index ->0<=initial<subgroup_i32_modulus ->
 (forall budget,source_i32_iteration_summary count(subgroup_source_fold_body syntax budget cfg context parent)term memory) ->
 (forall budget after,
  bind_runtime_values parent[source_sum syntax]
   [source_i32_binding(subgroup_i32_fold(map term(seq 0 count))initial)]=Returned after ->
  after(epi_output(source_epilogue syntax))=Some(FloatingMemrefBinding Binary32 view) /\
  forall remaining local state,
   eval_instruction_prefix budget Index64 cfg context(subgroup_epilogue_prefix(source_epilogue syntax))after memory=
    Returned(remaining,(local,state)) ->
   local(epi_output_index(source_epilogue syntax))=Some(ScalarBinding(Bits Index index))) ->
 view_element view=Store32 ->view_offset view=0 ->view_strides view=[1] ->
 eval_region_in_context fuel Index64 cfg context YieldExit[](subgroup_source_column syntax)environment memory=Returned([],final) ->
 exists bytes allocation,
 subgroup_source_payload_observer syntax cfg context parent memory
  (subgroup_i32_fold(map term(seq 0 count))initial)=Some bytes /\
 List.length bytes=4%nat /\Forall byte_valid bytes /\memory(view_allocation view)=Some allocation /\
 final=subgroup_output_memory memory(view_allocation view)allocation(write_bytes(allocation_cells allocation)(4*index)bytes).
Proof.
 intros syntax cfg context environment memory fuel final parent count initial term view index Context Pure Parent
 Zero One Count Initial CountRange InitialRange Summary Epilogue Width Offset Strides Run.
 unfold subgroup_source_column in Run.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context Pure Run)
  as[remaining[actual[Prefix Tail]]].
 rewrite Parent in Prefix;injection Prefix as <-.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Tail)
  as[budget[after[state[Fuel[Loop End]]]]].
 assert(Bounds:subgroup_source_bounds Index64 parent(source_zero syntax)(source_count syntax)(source_one syntax)=
  Returned(0,Z.of_nat count))by(eapply subgroup_source_bounds_known;eassumption).
 assert(Start:lookup_bindings parent[source_initial syntax]=Returned[source_i32_binding initial]).
 { cbn[lookup_bindings];unfold lookup_binding;rewrite Initial;reflexivity. }
 destruct(subgroup_source_unit_for_run Index64 cfg context budget parent memory
  (source_zero syntax)(source_count syntax)(source_one syntax)(source_induction syntax)
  [source_carry syntax][source_initial syntax][source_sum syntax][ScalarType(Integer W32)][source_i32_binding initial]
  (source_word_region syntax)0(Z.of_nat count)after state Bounds Start Loop)as[values[Fold Bound]].
 change(run_runtime_for budget Index64[ScalarType(Integer W32)](subgroup_source_fold_body syntax budget cfg context parent)
  0(Z.of_nat count)1[source_i32_binding initial]memory=Returned(values,state))in Fold.
 destruct(source_i32_full_fold_value _ _ _ _ _ _ _ _ InitialRange(Summary budget)Fold)as[Values Memory];subst values state.
 destruct(Epilogue budget after Bound)as[View Index].
 destruct(subgroup_epilogue_actual_write _ _ _ _ _ _ _ _ _ _ View Width Offset Strides Index End)
  as[Empty[bytes[allocation[Observed[Present Written]]]]].
 pose proof(subgroup_epilogue_observer_minimal _ _ _ _ _ _ _ Observed)as Minimal.
 exists bytes,allocation;split.
 - unfold subgroup_source_payload_observer;rewrite Bound;exact Minimal.
 - destruct(subgroup_epilogue_payload_length _ _ _ _ _ _ _ Minimal)as[Length Valid].
   repeat split;assumption.
Qed.

Theorem subgroup_source_output_known_address:forall syntax cfg context environment memory fuel final parent count initial term view base column,
 check_execution_context Index64 context=Returned tt ->
 forallb pure_prefix_instruction(source_column_prefix syntax)=true ->
 eval_pure_prefix Index64 context(source_column_prefix syntax)environment=Returned parent ->
 parent(source_zero syntax)=Some(ScalarBinding(Bits Index 0)) ->
 parent(source_one syntax)=Some(ScalarBinding(Bits Index 1)) ->
 parent(source_count syntax)=Some(ScalarBinding(Bits Index(Z.of_nat count))) ->
 parent(source_initial syntax)=Some(source_i32_binding initial) ->
 parent(epi_output(source_epilogue syntax))=Some(FloatingMemrefBinding Binary32 view) ->
 parent(epi_output_base(source_epilogue syntax))=Some(ScalarBinding(Bits Index base)) ->
 parent(epi_column(source_epilogue syntax))=Some(ScalarBinding(Bits Index column)) ->
 0<=Z.of_nat count<scalar_half Index64 Index ->0<=initial<subgroup_i32_modulus ->
 0<=base+column<scalar_modulus Index64 Index ->
 (forall budget,source_i32_iteration_summary count(subgroup_source_fold_body syntax budget cfg context parent)term memory) ->
 view_element view=Store32 ->view_offset view=0 ->view_strides view=[1] ->
 eval_region_in_context fuel Index64 cfg context YieldExit[](subgroup_source_column syntax)environment memory=Returned([],final) ->
 exists bytes allocation,
 subgroup_source_payload_observer syntax cfg context parent memory
  (subgroup_i32_fold(map term(seq 0 count))initial)=Some bytes /\
 List.length bytes=4%nat /\Forall byte_valid bytes /\memory(view_allocation view)=Some allocation /\
 final=subgroup_output_memory memory(view_allocation view)allocation(write_bytes(allocation_cells allocation)(4*(base+column))bytes).
Proof.
 intros syntax cfg context environment memory fuel final parent count initial term view base column Context Pure Parent
 Zero One Count Initial Output Base Column CountRange InitialRange AddressRange Summary Width Offset Strides Run.
 eapply subgroup_source_output_write;try eassumption.
 intros budget after Bound.
 assert(Kept:forall id value,parent id=Some value ->after id=Some value).
 { intros id value Known;eapply bind_runtime_values_preserves_existing;[exact Bound|exact Known]. }
 split;[apply Kept;exact Output|].
 intros remaining local state Prefix.
 pose proof(subgroup_epilogue_index_value _ _ _ _ _ _ _ _ _ _ _ (Kept _ _ Base)(Kept _ _ Column)Prefix)as Value.
 unfold make_bits in Value;rewrite normalize_bits_small in Value by exact AddressRange;exact Value.
Qed.
