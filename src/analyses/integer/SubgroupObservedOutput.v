(** Exact output writes from checked source observations and typed captures.
    The payload is computed by the original ordered FP32 epilogue. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext I32Subgroup.
From Kcert.Analyses Require Import prefix.PurePrefix integer.SourceI32Fold integer.SourceI32Form
 integer.I32SubgroupMemory integer.I32SubgroupEpilogue integer.SubgroupInputSnapshot
 integer.SubgroupSourceExecution integer.SubgroupSourceOutput integer.SubgroupSourceWord
 integer.SubgroupNativeRecipe integer.SubgroupObservedTerm
 readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyAllocationLocalTransport.
Import ListNotations.
Open Scope Z_scope.
Definition subgroup_observed_result syntax word cfg context parent snapshot count initial:=
 subgroup_i32_fold(map(subgroup_observed_term syntax word cfg context parent snapshot)(seq 0 count))initial.
Definition subgroup_observed_payload syntax word cfg context parent snapshot count initial:=
 match subgroup_source_payload_observer syntax cfg context parent snapshot
  (subgroup_observed_result syntax word cfg context parent snapshot count initial)with
 |Some bytes=>bytes|None=>[0;0;0;0]end.
Theorem subgroup_observed_payload_length:forall syntax word cfg context parent snapshot count initial,
 List.length(subgroup_observed_payload syntax word cfg context parent snapshot count initial)=4%nat.
Proof.
 intros;unfold subgroup_observed_payload.
 destruct(subgroup_source_payload_observer syntax cfg context parent snapshot
  (subgroup_observed_result syntax word cfg context parent snapshot count initial))as[bytes|]eqn:Observed;[|reflexivity].
 unfold subgroup_source_payload_observer in Observed.
 destruct(bind_runtime_values _ _ _)as[after| | | |];try discriminate.
 exact(proj1(subgroup_epilogue_payload_length _ _ _ _ _ _ _ Observed)).
Qed.
Theorem subgroup_payload_observer_snapshot:forall syntax cfg context parent memory snapshot value,
 readonly_prefix_checkb(subgroup_epilogue_prefix(source_epilogue syntax))=true ->
 (forall after,bind_runtime_values parent[source_sum syntax][source_i32_binding value]=Returned after ->
  prefix_load_allocations_agree(subgroup_epilogue_prefix(source_epilogue syntax))after memory snapshot) ->
 subgroup_source_payload_observer syntax cfg context parent memory value=
 subgroup_source_payload_observer syntax cfg context parent snapshot value.
Proof.
 intros syntax cfg context parent memory snapshot value Checked Frame;unfold subgroup_source_payload_observer.
 destruct(bind_runtime_values _ _ _)as[after| | | |];try reflexivity.
 apply subgroup_epilogue_snapshot;[exact Checked|apply Frame;reflexivity].
Qed.
Theorem subgroup_observed_output_write:forall syntax word cfg context environment memory snapshot fuel final parent count initial view base column,
 subgroup_native_word_valid syntax word ->subgroup_word_captures word parent count ->
 readonly_prefix_checkb(subgroup_native_word_prefix syntax word)=true ->
 subgroup_observer_input_frame syntax word parent memory snapshot ->subgroup_activation_input_frame word parent memory snapshot ->
 readonly_prefix_checkb(subgroup_epilogue_prefix(source_epilogue syntax))=true ->
 (forall after,bind_runtime_values parent[source_sum syntax]
  [source_i32_binding(subgroup_observed_result syntax word cfg context parent snapshot count initial)]=Returned after ->
  prefix_load_allocations_agree(subgroup_epilogue_prefix(source_epilogue syntax))after memory snapshot) ->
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
 view_element view=Store32 ->view_offset view=0 ->view_strides view=[1] ->
 eval_region_in_context fuel Index64 cfg context YieldExit[](subgroup_source_column syntax)environment memory=Returned([],final) ->
 exists allocation,memory(view_allocation view)=Some allocation /\
 final=subgroup_output_memory memory(view_allocation view)allocation(write_bytes(allocation_cells allocation)(4*(base+column))
  (subgroup_observed_payload syntax word cfg context parent snapshot count initial)).
Proof.
 intros syntax word cfg context environment memory snapshot fuel final parent count initial view base column
 Valid Captures WordChecked Prefix Activation EpiChecked EpiFrame Context Pure Parent Zero One Count Initial Output Base Column
 CountRange InitialRange AddressRange Width Offset Strides Run.
 assert(Summary:forall budget,source_i32_iteration_summary count(subgroup_source_fold_body syntax budget cfg context parent)
  (subgroup_observed_term syntax word cfg context parent snapshot)memory).
 { intros budget;eapply subgroup_observed_snapshot_summary;eassumption. }
 destruct(subgroup_source_output_known_address _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context Pure Parent
  Zero One Count Initial Output Base Column CountRange InitialRange AddressRange Summary Width Offset Strides Run)
 as[bytes[allocation[Observed[Length[Bytes[Present Written]]]]]].
 change(subgroup_source_payload_observer syntax cfg context parent memory
  (subgroup_observed_result syntax word cfg context parent snapshot count initial)=Some bytes)in Observed.
 rewrite(subgroup_payload_observer_snapshot syntax cfg context parent memory snapshot
  (subgroup_observed_result syntax word cfg context parent snapshot count initial)EpiChecked EpiFrame)in Observed.
 exists allocation;split;[exact Present|unfold subgroup_observed_payload;rewrite Observed;exact Written].
Qed.
