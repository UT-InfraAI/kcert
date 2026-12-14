(** An actual candidate row-major slot fixes the original source coordinates.
    The original observed frame can be retained throughout the arithmetic join. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import mapping.RectangularOwnership mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus RectangularSourceSlots NestedHalfDotSourceAdmission NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Domains.halfdot Require Import ActualSourceSlotCoordinates.
Import ListNotations.
Open Scope Z_scope.

Theorem actual_source_slot_and_candidate_block_have_equal_coordinates:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column physical,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 0<=gpu_identity_value physical GpuBlockId AxisX<ordinary_source_columns focus->
 output_offset(original_reached_column_slot focus row column)=
 2*(gpu_identity_value physical GpuBlockId AxisY*ordinary_source_columns focus+gpu_identity_value physical GpuBlockId AxisX)->
 source_entry_index(focused_source_row_entry row)=gpu_identity_value physical GpuBlockId AxisY /\
 source_entry_index column=gpu_identity_value physical GpuBlockId AxisX.
Proof.
 intros target source selector schema bound checked site controls input focus row column physical Row Column CandidateColumn Offset.
 destruct(nested_reached_coordinate_ranges _ _ _ _ _ _ _ _ _ focus row column Row Column)as[SourceRow SourceColumn].
 unfold original_reached_column_slot,rectangular_source_slot in Offset;cbn[output_offset floating_bytes fst snd]in Offset.
 assert(Index:source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column=
 gpu_identity_value physical GpuBlockId AxisY*ordinary_source_columns focus+gpu_identity_value physical GpuBlockId AxisX)by lia.
 exact(rectangular_linear_index_injective _ _ _ _ _(ordinary_source_columns_positive focus)SourceColumn CandidateColumn Index).
Qed.

Theorem actual_active_candidate_block_has_reached_original_body:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)physical,
 0<=gpu_identity_value physical GpuBlockId AxisY<ordinary_source_rows focus->
 0<=gpu_identity_value physical GpuBlockId AxisX<ordinary_source_columns focus->
 exists row column local,
 In row(ordinary_source_foci focus)/\In column(focused_source_column_entries row)/\
 source_entry_index(focused_source_row_entry row)=gpu_identity_value physical GpuBlockId AxisY /\
 source_entry_index column=gpu_identity_value physical GpuBlockId AxisX /\
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(gpu_identity_value physical GpuBlockId AxisX))]=Returned local/\
 eval_region_in_context(focused_source_column_fuel row)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 YieldExit[](rectangular_body(rectangular_row(admitted_nested_description site)))local(source_entry_before column)=Returned([],source_entry_after column).
Proof. intros;eapply actual_active_row_major_slot_has_original_body_coordinates;eassumption. Qed.
