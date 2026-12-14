(** Each actual original output value persists to the final serial outcome.
    Distinct reached source coordinates imply disjoint encoded byte stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingResult RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import mapping.RectangularOwnership mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus memory.NumericalOutputStore.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import SourceEntryMemoryChain.
From Kcert.Analyses Require Import correspondence.ActualFloatingStoreFrames.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalFrames.
Import ListNotations.
Open Scope Z_scope.
Lemma actual_original_distinct_coordinate_slots_disjoint:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column other_row other_column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 In other_row(ordinary_source_foci focus)->In other_column(focused_source_column_entries other_row)->
 (source_entry_index(focused_source_row_entry row)<>source_entry_index(focused_source_row_entry other_row)\/
 source_entry_index column<>source_entry_index other_column)->
 floating_slot_disjoint(original_reached_column_slot focus row column)(original_reached_column_slot focus other_row other_column).
Proof.
 intros target source selector schema bound checked site controls input focus row column other_row other_column Row Column OtherRow OtherColumn Different.
 destruct(nested_reached_coordinate_ranges _ _ _ _ _ _ _ _ _ focus row column Row Column)as[Rows Columns].
 destruct(nested_reached_coordinate_ranges _ _ _ _ _ _ _ _ _ focus other_row other_column OtherRow OtherColumn)as[OtherRows OtherColumns].
 assert(Index:source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column<>
 source_entry_index(focused_source_row_entry other_row)*ordinary_source_columns focus+source_entry_index other_column).
 { intros Same;destruct(rectangular_linear_index_injective _ _ _ _ _ (ordinary_source_columns_positive focus)Columns OtherColumns Same)as[R C];destruct Different;congruence. }
 unfold floating_slot_disjoint,original_reached_column_slot,rectangular_source_slot;cbn[output_format output_offset output_allocation floating_bytes fst snd].
 destruct(Z_lt_ge_dec(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)
 (source_entry_index(focused_source_row_entry other_row)*ordinary_source_columns focus+source_entry_index other_column));[right;left|right;right];lia.
Qed.
Theorem actual_original_column_preserves_distinct_coordinate_slot:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column other_row other_column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 In other_row(ordinary_source_foci focus)->In other_column(focused_source_column_entries other_row)->
 (source_entry_index(focused_source_row_entry row)<>source_entry_index(focused_source_row_entry other_row)\/
 source_entry_index column<>source_entry_index other_column)->
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after column)(original_reached_column_slot focus other_row other_column)=
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_before column)(original_reached_column_slot focus other_row other_column).
Proof.
 intros target source selector schema bound checked site controls stores input focus row column other_row other_column Row Column OtherRow OtherColumn Different.
 destruct(actual_original_reached_column_store _ _ _ _ _ _ _ _ stores _ focus row column Row Column)as[raw[Valid[Resolve Store]]].
 eapply actual_floating_store_preserves_other_slot;[exact Valid|exact Resolve|exact Store|].
 eapply actual_original_distinct_coordinate_slots_disjoint;eassumption.
Qed.
Theorem actual_original_row_preserves_distinct_row_slot:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row other_row other_column,
 In row(ordinary_source_foci focus)->In other_row(ordinary_source_foci focus)->In other_column(focused_source_column_entries other_row)->
 source_entry_index(focused_source_row_entry row)<>source_entry_index(focused_source_row_entry other_row)->
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after(focused_source_row_entry row))(original_reached_column_slot focus other_row other_column)=
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_before(focused_source_row_entry row))(original_reached_column_slot focus other_row other_column).
Proof.
 intros target source selector schema bound checked site controls stores input focus row other_row other_column Row OtherRow OtherColumn Different.
 destruct(actual_original_row_column_memory_chain _ _ _ _ _ _ _ _ _ focus row Row)as[Setup Trace].
 rewrite <-Setup;eapply actual_empty_source_loop_preserves_slot;[exact Trace|].
 apply Forall_forall;intros column Column.
 eapply actual_original_column_preserves_distinct_coordinate_slot;[exact stores|exact Row|exact Column|exact OtherRow|exact OtherColumn|left;exact Different].
Qed.
Theorem actual_original_selected_column_value_persists_to_row_end:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after(focused_source_row_entry row))(original_reached_column_slot focus row column)=
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after column)(original_reached_column_slot focus row column).
Proof.
 intros target source selector schema bound checked site controls stores input focus row column Row Column.
 destruct(actual_original_row_column_memory_chain _ _ _ _ _ _ _ _ _ focus row Row)as[Setup Trace].
 eapply actual_empty_source_loop_retains_selected_entry_slot;[exact Trace|eapply actual_empty_source_loop_indices_unique;exact Trace|exact Column|].
 apply Forall_forall;intros other Other Different.
 eapply actual_original_column_preserves_distinct_coordinate_slot;[exact stores|exact Row|exact Other|exact Row|exact Column|right;exact Different].
Qed.
Theorem actual_original_selected_column_value_persists_to_final:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 floating_slot_value(config_byte_order(source_contract_memory target))(ordinary_source_final focus)(original_reached_column_slot focus row column)=
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after column)(original_reached_column_slot focus row column).
Proof.
 intros target source selector schema bound checked site controls stores input focus row column Row Column.
 transitivity(floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after(focused_source_row_entry row))(original_reached_column_slot focus row column)).
 - destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _(ordinary_source_entry_collection focus))as[_[Trace Indices]].
   eapply actual_empty_source_loop_retains_selected_entry_slot;[exact Trace|eapply actual_empty_source_loop_indices_unique;exact Trace| |].
   + destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Member[Same Valid]]].
     rewrite Same;exact Member.
   + apply Forall_forall;intros entry Member Different.
     destruct(forall2_source_entry_member _ _ _ _ _ (ordinary_source_reached_foci focus)Member)as[other[Other[Same Valid]]].
     rewrite <-Same in Different|-*;eapply actual_original_row_preserves_distinct_row_slot;
     [exact stores|exact Other|exact Row|exact Column|exact Different].
 - eapply actual_original_selected_column_value_persists_to_row_end;eassumption.
Qed.
Theorem actual_original_stored_half_is_the_final_observed_half:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column raw,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->floating_raw_valid Binary16 raw->
 resolve_memref_access(source_contract_index target)(ordinary_source_view focus)
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]=Returned(output_offset(original_reached_column_slot focus row column))->
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (source_entry_before column)(FloatingMemrefBinding Binary16(ordinary_source_view focus))
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]
 (FloatingBinding(FloatBits Binary16 raw))=Returned(source_entry_after column)->
 floating_slot_value(config_byte_order(source_contract_memory target))(ordinary_source_final focus)(original_reached_column_slot focus row column)=Some raw.
Proof.
 intros target source selector schema bound checked site controls stores input focus row column raw Row Column Valid Resolve Store.
 rewrite(actual_original_selected_column_value_persists_to_final _ _ _ _ _ _ _ _ stores _ focus row column Row Column).
 eapply actual_floating_store_defines_slot;eassumption.
Qed.
