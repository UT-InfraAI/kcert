(** An active candidate row-major slot selects a real reached original body.
    Exact source coordinate identity follows from source pitch injectivity. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import mapping.RectangularOwnership mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceAdmission.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_active_row_major_slot_has_original_body_coordinates:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)batch column,
 0<=batch<ordinary_source_rows focus->0<=column<ordinary_source_columns focus->
 exists row entry local,
 In row(ordinary_source_foci focus)/\In entry(focused_source_column_entries row)/\
 source_entry_index(focused_source_row_entry row)=batch/\source_entry_index entry=column/\
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index column)]=Returned local/\
 eval_region_in_context(focused_source_column_fuel row)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 YieldExit[](rectangular_body(rectangular_row(admitted_nested_description site)))local(source_entry_before entry)=Returned([],source_entry_after entry).
Proof.
 intros target source selector schema bound checked site controls input focus batch column Batch Column.
 set(slot:=rectangular_source_slot Binary16(view_allocation(ordinary_source_view focus))0(ordinary_source_columns focus)(batch,column)).
 assert(Active:In slot(admitted_nested_active_slots focus)).
 { unfold slot,admitted_nested_active_slots,rectangular_source_slots;apply in_map_iff;exists(batch,column);split;[reflexivity|].
   apply source_rectangular_active_membership;[exact(ordinary_source_rows_nonnegative focus)|pose proof(ordinary_source_columns_positive focus);lia|split;assumption]. }
 destruct(admitted_nested_active_slot_reached _ _ _ _ _ _ _ _ _ focus slot Active)
 as[row[entry[local[Row[Entry[RowRange[ColumnRange[Slot[Binding Execute]]]]]]]]].
 assert(Index:batch*ordinary_source_columns focus+column=
 source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index entry).
 { pose proof(f_equal output_offset Slot)as Offset;unfold slot,rectangular_source_slot in Offset;cbn[output_offset fst snd floating_bytes]in Offset;lia. }
 destruct(rectangular_linear_index_injective _ _ _ _ _(ordinary_source_columns_positive focus)Column ColumnRange Index)as[Rows Columns].
 exists row,entry,local;split;[exact Row|];split;[exact Entry|].
 split;[symmetry;exact Rows|];split;[symmetry;exact Columns|].
 rewrite Columns;split;assumption.
Qed.
