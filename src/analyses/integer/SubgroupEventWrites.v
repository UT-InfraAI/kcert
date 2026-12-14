(** Derive actual output stores from the checked source body and caller.
    Every term, address, and payload comes from executed source instructions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext I32Subgroup.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence
 execution.IterationControl execution.StructuredBindingFrame base.NativeArgumentSeparation
 integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe integer.SubgroupRecipeFacts
 integer.SubgroupSourceRecipe integer.SubgroupSourceExecution integer.SubgroupSourceWrites
 integer.SubgroupSourceOutput integer.SubgroupCapturedAddress integer.SubgroupCallerViews
 integer.SubgroupRootCaptures integer.SubgroupObservedTerm integer.SubgroupObservedOutput
 integer.SubgroupContractInputs integer.SubgroupOutputObservation integer.I32SubgroupEpilogue integer.I32SubgroupLaunch.
Import ListNotations.
Open Scope Z_scope.
Theorem subgroup_recipe_event_write:forall function plan recipe cfg context entry root snapshot parameters schema values entries output_view event,
 subgroup_check_native_recipe function plan=Some recipe ->parameters=decoded_function_parameters(subgroup_recipe_decoded recipe) ->
 input_contract_valid Index64 cfg(map snd parameters)schema values entries ->
 native_argument_noaliasb(map snd parameters)schema 3=true ->parameter_environment parameters values entry ->
 argument_view values 3=Some output_view ->check_execution_context Index64 context=Returned tt ->
 eval_pure_prefix Index64 context(source_root_prefix(subgroup_recipe_source recipe))entry=Returned root ->
 subgroup_source_event_capture(subgroup_recipe_source recipe)context root event ->
 subgroup_source_event_exec(subgroup_recipe_source recipe)cfg context event ->
 0<=source_event_group event ->0<=source_event_column event<subgroup_column_count plan ->
 0<=source_event_group event*subgroup_column_count plan+source_event_column event<scalar_modulus Index64 Index ->
 subgroup_unchanged_inputs(view_allocation output_view)(source_event_before event)snapshot ->
 subgroup_source_event_write(view_allocation output_view)(subgroup_column_count plan)
  (subgroup_source_payload(fun _=>Z.to_nat(subgroup_word_count plan))
   (subgroup_output_term(subgroup_recipe_source recipe)(subgroup_recipe_word recipe)cfg context root snapshot(subgroup_column_count plan))
   (fun _=>subgroup_native_initial_bits plan)
   (subgroup_output_epilogue(subgroup_recipe_source recipe)cfg context root snapshot(subgroup_column_count plan)))event.
Proof.
 intros function plan recipe cfg context entry root snapshot parameters schema values entries output_view event
 Checked ParametersEq Contract Noalias Parameters Output Context Root Capture Execute Group Column AddressRange Frame.
 set(syntax:=subgroup_recipe_source recipe)in *.
 set(word:=subgroup_recipe_word recipe)in *.
 destruct(subgroup_recipe_source_read_facts _ _ _ Checked)
 as[Dimensions[AddressCheck[RowReadonly[EpiChecked[WordChecked[WordInputs[EpiInputs[ActivationInputs[OutputCheck OutputPosition]]]]]]]]].
 change(subgroup_capture_address_checkb syntax=true)in AddressCheck.
 change(Forall vector.Fp16LoadRunExecution.readonly_instruction(source_row_prefix syntax))in RowReadonly.
 rewrite <-ParametersEq in WordInputs,EpiInputs,ActivationInputs,OutputCheck,OutputPosition.
 destruct(subgroup_dimensions_source_bounds _ Dimensions)as[Cols[ColsOutputs[Outputs[Words[WordBound CountRange]]]]].
 destruct(subgroup_native_recipe_source_execution _ _ _ Checked)as[Decode Controls].
 destruct(subgroup_source_function_checked _ _ _ Decode)as[Decoded[Canonical[Constants[RowPure ColumnPure]]]].
 assert(RootParameters:parameter_environment parameters values root)
 by(eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Root|exact Parameters]).
 destruct(subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract RootParameters OutputCheck)
 as[actual_output[RootOutput[Width[Offset Strides]]]].
 assert(SameOutput:actual_output=output_view).
 { destruct(nth_error parameters 3)as[[id ty]|]eqn:Position;[|discriminate].
   apply Nat.eqb_eq in OutputPosition;subst id.
   destruct(RootParameters _ _ _ Position)as[binding[Value Known]].
   rewrite RootOutput in Known;injection Known as <-.
   unfold argument_view in Output;rewrite Value in Output;injection Output as Same;exact Same. }
 subst actual_output.
 destruct(subgroup_recipe_root_loop_values function plan recipe cfg context entry root snapshot Checked Context Root)
 as[Zero[One[Count[Initial[InitialRange CountBounds]]]]].
 pose proof(subgroup_recipe_root_word_captures function plan recipe cfg context entry root snapshot parameters schema values entries
 Checked ParametersEq Contract Parameters Context Root)as RootWord.
 unfold subgroup_source_controls_checkb in Controls;repeat rewrite Bool.andb_true_iff in Controls.
 destruct Controls as[[ZeroMember OneMember]Columns].
 pose proof(subgroup_recipe_root_literal function plan recipe cfg context entry root snapshot(source_columns syntax)Index
 (subgroup_column_count plan)Checked Context Root Columns)as RootColumns.
 unfold make_bits in RootColumns;rewrite normalize_bits_small in RootColumns
 by(change(0<=subgroup_column_count plan<18446744073709551616);lia).
 pose proof Execute as Original;unfold subgroup_source_event_exec in Original.
 pose proof Original as PrefixRun;unfold subgroup_source_column in PrefixRun.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context ColumnPure PrefixRun)
 as[remaining[parent[Parent Tail]]].
 assert(ParentCapture:subgroup_parent_capture syntax context root(source_event_group event)(source_event_column event)=Returned parent).
 { unfold subgroup_parent_capture;unfold subgroup_source_event_capture in Capture;rewrite Capture;exact Parent. }
 destruct(subgroup_parent_capture_address syntax cfg context root(source_event_group event)(source_event_column event)parent snapshot
 (subgroup_column_count plan)Context RowPure RowReadonly AddressCheck RootColumns
 ltac:(change(0<=source_event_group event<18446744073709551616);change(scalar_modulus Index64 Index)with 18446744073709551616 in AddressRange;nia)
 ltac:(change(0<=source_event_column event<18446744073709551616);lia)
 ltac:(nia)ParentCapture)as[Base[ParentColumn Kept]].
 assert(ParentParameters:parameter_environment parameters values parent)
 by(eapply parameter_environment_preserved;[exact Kept|exact RootParameters]).
 assert(ParentWord:subgroup_word_captures word parent(Z.to_nat(subgroup_word_count plan)))
 by(eapply subgroup_word_captures_preserved;[exact Kept|exact RootWord]).
 assert(WordValid:subgroup_native_word_valid syntax word).
 { destruct(subgroup_native_recipe_checked _ _ _ Checked)as[Reference WordCheckedSource];eapply subgroup_native_word_checked;exact WordCheckedSource. }
 assert(WordFrame:subgroup_observer_input_frame syntax word parent(source_event_before event)snapshot).
 { eapply subgroup_caller_observer_snapshot_frame;[exact Contract|exact Noalias|exact ParentParameters|exact Output|exact WordInputs|exact Frame]. }
 assert(ActivationFrame:subgroup_activation_input_frame word parent(source_event_before event)snapshot).
 { eapply subgroup_caller_activation_snapshot_frame;[exact Contract|exact Noalias|exact ParentParameters|exact Output|exact ActivationInputs|exact Frame]. }
 assert(EpiFrame:forall after,bind_runtime_values parent[source_sum syntax]
  [SourceI32Fold.source_i32_binding(subgroup_observed_result syntax word cfg context parent snapshot
   (Z.to_nat(subgroup_word_count plan))(subgroup_native_initial_bits plan))]=Returned after ->
  readonly.ReadonlyAllocationLocalTransport.prefix_load_allocations_agree(subgroup_epilogue_prefix(source_epilogue syntax))after(source_event_before event)snapshot).
 { intros after Bound;eapply subgroup_caller_prefix_snapshot_frame;[exact Contract|exact Noalias| |exact Output|exact EpiInputs|exact Frame].
   eapply parameter_environment_preserved;[eapply bind_runtime_values_preserves_existing;exact Bound|exact ParentParameters]. }
 destruct(subgroup_observed_output_write syntax word cfg context(source_event_environment event)(source_event_before event)snapshot
 (source_event_fuel event)(source_event_after event)parent(Z.to_nat(subgroup_word_count plan))(subgroup_native_initial_bits plan)output_view
 (source_event_group event*subgroup_column_count plan)(source_event_column event)
 WordValid ParentWord WordChecked WordFrame ActivationFrame EpiChecked EpiFrame Context ColumnPure Parent
 (Kept _ _ Zero)(Kept _ _ One)(Kept _ _ Count)(Kept _ _ Initial)(Kept _ _ RootOutput)Base ParentColumn
 CountBounds InitialRange AddressRange Width Offset Strides Original)as[allocation[Present Written]].
 exists allocation;split;[exact Present|].
 unfold subgroup_source_output;rewrite(subgroup_event_payload_observation _ _ _ _ _ _ _ _ _ _ _ _ Group Column ParentCapture).
 rewrite Z2Nat.id by lia;exact Written.
Qed.
