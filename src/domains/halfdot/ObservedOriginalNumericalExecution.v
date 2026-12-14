(** Cached original numerical observations retain actual execution evidence.
    Their exact samples supply the ordered fold, output half and recipe budget. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref LaunchContext NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalProfiles.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourceNumericalPolicy NumericalBudgetRecipe SourceNumericalContext.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext SerialOutputFoldSourceFocus RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextObserver NestedHalfDotContextStores NestedHalfDotCompiledContext CompiledHalfDotSlotBudget.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalValues.
From Kcert.Domains.halfdot Require Import OriginalSerialOutcomeBridge.
From Kcert.Domains.halfdot Require Import ActualSourceTruncation.
From Kcert.Domains.halfdot Require Import ActualOriginalNumericalColumn.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_original_observation_same_frame_numerical_execution:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column observation,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->nested_observation_at focus row column observation->
 exists local,
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local/\
 exists frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
   (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
   (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
   (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
   (source_entry_before column)(source_entry_after column),
 exists raw,
 focused_dot_upper frame=ordinary_source_count focus/\
 collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))(nested_dot_form _ _ _ _ site)
 (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (focused_dot_parent frame)(nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)0(source_entry_before column)=
 Returned(nested_observation_samples observation)/\
 half_dot_fold_trace(source_contract_index target)(half_dot_suffix(nested_dot_form _ _ _ _ site))source_half_dot_zero
 (nested_observation_samples observation)(focused_dot_value frame)/\
 map fst(nested_observation_samples observation)=half_dot_iteration_indices 0(Z.to_nat(ordinary_source_count focus))/\
 source_half_dot_count(nested_observation_samples observation)=Z.to_nat(ordinary_source_count focus)/\
 eval_floating(source_contract_index target)(FloatTruncate NearestEven)[focused_dot_value frame]=Returned(FloatingBinding(FloatBits Binary16 raw))/\
 focused_dot_store_environment frame(nested_dot_truncated _ _ _ _ site)=Some(FloatingBinding(FloatBits Binary16 raw))/\
 floating_raw_valid Binary16 raw/\
 nested_observation_slot observation=original_reached_column_slot focus row column/\
 resolve_memref_access(source_contract_index target)(ordinary_source_view focus)
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]=
 Returned(output_offset(nested_observation_slot observation))/\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (source_entry_before column)(FloatingMemrefBinding Binary16(ordinary_source_view focus))
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]
 (FloatingBinding(FloatBits Binary16 raw))=Returned(source_entry_after column)/\
 floating_slot_value(config_byte_order(source_contract_memory target))(ordinary_source_final focus)(nested_observation_slot observation)=Some raw.
Proof.
 intros target source selector schema bound checked site controls stores input focus row column observation Row Column At.
 destruct At as[local[Binding[frame[Upper[View[Collected[Count[Indices Slot]]]]]]]].
 destruct(actual_original_same_reached_frame_store _ _ _ _ _ _ _ _ stores _ focus row column local frame Row Column Binding View)
 as[raw[Value[RawValid[Resolve Store]]]].
 destruct(actual_focused_original_fold_prefix_and_truncation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame raw
 (nested_dot_described _ _ _ _ site)(nested_dot_left_independent _ _ _ _ site)(nested_dot_right_independent _ _ _ _ site)Value)
 as[samples[Prefix[Trace[SourceIndices[SourceCount Truncate]]]]].
 rewrite Collected in Prefix;inversion Prefix;subst samples.
 rewrite Upper in Collected.
 exists local;split;[exact Binding|]. exists frame,raw.
 split;[exact Upper|]. split;[exact Collected|]. split;[exact Trace|]. split;[exact Indices|]. split;[exact Count|].
 split;[exact Truncate|]. split;[exact Value|]. split;[exact RawValid|]. split;[exact Slot|].
 split;[rewrite Slot;exact Resolve|]. split;[exact Store|].
 rewrite Slot;eapply actual_original_stored_half_is_the_final_observed_half;
 [exact stores|exact Row|exact Column|exact RawValid|exact Resolve|exact Store].
Qed.
Theorem actual_compiled_original_slot_has_ordered_raw_execution_and_budget:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input slot profile,
 serial_source_contract target source selector schema checked input->
 In slot(compiled_nested_context_slots target source selector schema bound checked site input)->
 exists observation,
 nested_original_observation_fact target source selector schema bound checked site controls input observation/\
 nested_observation_slot observation=slot/\
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy profile)(nested_source_context_descriptor site))
 (compiled_nested_context_of target source selector schema bound checked site input slot)=
 Some(original_half_dot_sample_budget profile(nested_observation_samples observation))/\
 exists reference source_result raw,
 source_stage_outcome _ _ _ _(SerialSourceStage checked)input reference/\
 half_dot_fold_trace(source_contract_index target)(half_dot_suffix(nested_dot_form _ _ _ _ site))source_half_dot_zero
 (nested_observation_samples observation)source_result/\
 eval_floating(source_contract_index target)(FloatTruncate NearestEven)[source_result]=Returned(FloatingBinding(FloatBits Binary16 raw))/\
 floating_raw_valid Binary16 raw/\
 floating_slot_value(config_byte_order(source_contract_memory target))reference slot=Some raw.
Proof.
 intros target source selector schema bound checked site controls stores input slot profile Caller Member.
 destruct(compiled_nested_original_slot_budget _ _ _ _ _ checked site controls input slot profile Caller Member)
 as[observation[Actual[Address Budget]]].
 exists observation;split;[exact Actual|]. split;[exact Address|]. split;[exact Budget|].
 destruct Actual as[focus[row[column[Row[Column At]]]]].
 destruct(actual_original_observation_same_frame_numerical_execution _ _ _ _ _ _ _ _ stores _ focus row column observation Row Column At)
 as[local [Binding [frame [raw [Upper [Collected [Trace [Indices [Count [Truncate [Value [RawValid [Slot [Resolve [Store Final]]]]]]]]]]]]]]].
 exists(ordinary_source_final focus),(focused_dot_value frame),raw.
 split;[eapply actual_original_focus_is_complete_serial_outcome;[exact stores|exact Caller]|].
 split;[exact Trace|]. split;[exact Truncate|]. split;[exact RawValid|]. rewrite <-Address;exact Final.
Qed.
