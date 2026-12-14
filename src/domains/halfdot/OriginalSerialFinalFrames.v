(** Exact headers and framing for the complete immutable original serial source.
    Each leaf store is derived from checked source syntax and reached execution.
    The two loop chains compose these local facts without any caller callback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome FloatingValue.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext KernelArguments NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import mapping.SerialRectangularForm mapping.SerialOutputFoldForm halfdot.SerialOutputFoldSourceFocus readonly.ReadonlySetup readonly.ReadonlyRegion readonly.ReadonlyPrefixReadSetTransport memory.NumericalOutputStore prefix.PrefixExecution.
From Kcert.Framework Require Import SourceInputContract SourceAdmission.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import SourceEntryMemoryChain.
From Kcert.Analyses Require Import correspondence.ActualFloatingStoreFrames.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
Import ListNotations.
Open Scope Z_scope.
Lemma original_reached_column_slot_active:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 In(original_reached_column_slot focus row column)(admitted_nested_active_slots focus).
Proof.
 intros target source selector schema bound checked site controls input focus row column Row Column.
 destruct(nested_reached_coordinate_ranges _ _ _ _ _ _ _ _ _ focus row column Row Column)as[Rows Columns].
 unfold admitted_nested_active_slots,rectangular_source_slots,original_reached_column_slot.
 apply in_map_iff;exists(source_entry_index(focused_source_row_entry row),source_entry_index column);split;[reflexivity|].
 apply source_rectangular_active_membership;[exact(ordinary_source_rows_nonnegative focus)|pose proof(ordinary_source_columns_positive focus);lia|split;assumption].
Qed.
Theorem actual_original_row_column_memory_chain:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row,
 In row(ordinary_source_foci focus)->
 focused_source_setup_memory row=source_entry_before(focused_source_row_entry row)/\
 empty_source_loop_trace(source_contract_index target)
 (empty_source_region_body(focused_source_column_fuel row)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (focused_source_setup_environment row)(rectangular_column_induction(rectangular_row(admitted_nested_description site)))(rectangular_body(rectangular_row(admitted_nested_description site))))
 0(ordinary_source_columns focus)(focused_source_setup_memory row)(focused_source_column_entries row)(source_entry_after(focused_source_row_entry row)).
Proof.
 intros target source selector schema bound checked site controls input focus row Row.
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Entry[Same Valid]]].
 destruct Valid as[Binding[Setup[Bounds Collected]]].
 destruct(checked_serial_output_fold_components _ _(nested_source_rectangular _ _ _ _ site))as[_[_[_[_[_[Read _]]]]]].
 assert(Supported:forallb readonly_primitiveb(rectangular_setup(rectangular_row(admitted_nested_description site)))=true).
 { rewrite forallb_forall in Read|-*;intros instruction Member.
   specialize(Read instruction Member);destruct instruction;cbn[readonly_setup_instructionb readonly_primitiveb]in Read|-*;discriminate||reflexivity. }
 split;[eapply readonly_prefix_memory;[exact Supported|exact Setup]|].
 exact(proj1(proj2(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected))).
Qed.
Theorem actual_original_row_headers_frame:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row,
 In row(ordinary_source_foci focus)->source_entry_headers_frame(admitted_nested_active_slots focus)(focused_source_row_entry row).
Proof.
 intros target source selector schema bound checked site controls stores input focus row Row.
 destruct(actual_original_row_column_memory_chain _ _ _ _ _ _ _ _ _ focus row Row)as[Setup Trace].
 unfold source_entry_headers_frame;rewrite <-Setup.
 eapply actual_empty_source_loop_headers_frame;[exact Trace|].
 apply Forall_forall;intros column Column.
 destruct(actual_original_column_headers_frame _ _ _ _ _ _ _ _ stores _ focus row column Row Column)as[Headers Frame].
 split;[exact Headers|].
 eapply memory_framing_slots_mono;[|exact Frame].
 intros slot[Same|[]];subst slot;eapply original_reached_column_slot_active;eassumption.
Qed.
Theorem actual_immutable_original_final_headers_frame:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input),
 memory_headers_equiv(listed_memory(input_caller input))(ordinary_source_final focus)/\
 memory_framing(admitted_nested_active_slots focus)(listed_memory(input_caller input))(ordinary_source_final focus).
Proof.
 intros target source selector schema bound checked site controls stores input focus.
 eapply actual_empty_source_loop_headers_frame;[exact(proj1(proj2(collect_empty_source_loop_sound _ _ _ _ _ _ _ _(ordinary_source_entry_collection focus))))|].
 apply Forall_forall;intros entry Entry.
 destruct(forall2_source_entry_member _ _ _ _ _ (ordinary_source_reached_foci focus)Entry)as[row[Row[Same Valid]]].
 rewrite <-Same;eapply actual_original_row_headers_frame;eassumption.
Qed.
