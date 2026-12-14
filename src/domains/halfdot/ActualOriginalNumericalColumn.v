(** One actual reached original frame supplies the source operands, ordered
    FP32 result, nearest-even half result, Store16, and final observation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome NormalizedStructured
 NormalizedDeclarations FloatingOps FloatingCompute RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments Memref LaunchContext NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm mapping.SerialOutputFoldForm halfdot.SerialOutputFoldSourceFocus prefix.PrefixExecution prefix.PurePrefix prefix.ConstantPrefixBindings correspondence.SourcePrefixAffine mapping.OutputFoldAccess affine.AffineAccessFootprints memory.IndexProvenance correspondence.OriginalSourceControls memory.RankOneAccess.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext RectangularSourceSlots SerialOutputFoldSourceFocus NestedHalfDotSourceFocus NestedHalfDotSourceSlots NestedHalfDotSourceAdmission NestedHalfDotContextObserver NestedHalfDotContextStores.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Domains.halfdot Require Import OriginalSerialFinalValues.
From Kcert.Domains.halfdot Require Import ActualSourceTruncation.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_original_same_reached_frame_store:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
   (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
   (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
   (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
   (source_entry_before column)(source_entry_after column)),
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local->
 local(nested_dot_output_view _ _ _ _ site)=Some(FloatingMemrefBinding Binary16(ordinary_source_view focus))->
 exists raw,
 focused_dot_store_environment frame(nested_dot_truncated _ _ _ _ site)=Some(FloatingBinding(FloatBits Binary16 raw))/\
 floating_raw_valid Binary16 raw/\
 resolve_memref_access(source_contract_index target)(ordinary_source_view focus)
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]=
 Returned(output_offset(original_reached_column_slot focus row column))/\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (source_entry_before column)(FloatingMemrefBinding Binary16(ordinary_source_view focus))
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]
 (FloatingBinding(FloatBits Binary16 raw))=Returned(source_entry_after column).
Proof.
 intros target source selector schema bound checked site controls stores input focus row column local frame Row Column Binding View.
 destruct(forall2_source_focus_member _ _ _ _ _ _(ordinary_source_reached_foci focus)Row)as[entry[Entry[Same Valid]]].
 pose proof(actual_original_output_focus_affine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 (ordinary_source_prefix focus)Valid Binding)as Models.
 destruct(nested_reached_coordinate_ranges _ _ _ _ _ _ _ _ _ focus row column Row Column)as[RowRange ColumnRange].
 pose proof(admitted_nested_context_column_pitch _ _ _ _ _ _ _ _ stores input focus)as Pitch.
 assert(Checked:check_output_fold_writes(decoded_function_parameters(nested_source_kernel _ _ _ _ site))
 (nested_context_affine_seed site)(ordinary_source_columns focus)
 (fold_right RegionDo(RegionDo(nested_original_half_dot_instruction site)
 (RegionDo(FloatingInstruction(nested_dot_truncated _ _ _ _ site)(FloatTruncate NearestEven)[nested_dot_result _ _ _ _ site])
 (fold_right RegionDo(RegionDo(StoreInstruction(nested_dot_output_view _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)
 (nested_dot_output_indices _ _ _ _ site))(RegionEnd YieldExit[]))(nested_dot_postfix _ _ _ _ site))))(nested_dot_prefix _ _ _ _ site))=
 Some(nested_context_writes stores)).
 { unfold nested_original_half_dot_instruction;rewrite Pitch,<- (nested_dot_output_shape _ _ _ _ site);exact(nested_context_writes_checked stores). }
 assert(Range:0<=source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column<scalar_modulus(source_contract_index target)Index).
 { pose proof(ordinary_source_active_headroom focus);pose proof(index_half_modulus(source_contract_index target));
 pose proof(ordinary_source_columns_positive focus);nia. }
 destruct(ordinary_source_view_layout focus)as[Element[Space[Origin[Extent Stride]]]].
 destruct(focused_original_dot_row_major_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame
 _ _ _ _ _ _ _ Models Checked Range View Element Origin Stride)as[raw[Value[ValidRaw[Arguments[Resolved Stored]]]]].
 exists raw;split;[exact Value|]. split;[exact ValidRaw|]. split;[|exact Stored].
 unfold original_reached_column_slot,rectangular_source_slot;cbn[output_offset floating_bytes];rewrite Z.add_0_l;exact Resolved.
Qed.
Theorem actual_original_reached_column_numerical_execution:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 exists local,
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local/\
 exists frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
   (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
   (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
   (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
   (source_entry_before column)(source_entry_after column),
 exists samples raw,
 focused_dot_upper frame=ordinary_source_count focus/\
 collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))(nested_dot_form _ _ _ _ site)
 (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (focused_dot_parent frame)(nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)0(source_entry_before column)=Returned samples/\
 half_dot_fold_trace(source_contract_index target)(half_dot_suffix(nested_dot_form _ _ _ _ site))source_half_dot_zero samples(focused_dot_value frame)/\
 map fst samples=half_dot_iteration_indices 0(Z.to_nat(ordinary_source_count focus))/\
 source_half_dot_count samples=Z.to_nat(ordinary_source_count focus)/\
 eval_floating(source_contract_index target)(FloatTruncate NearestEven)[focused_dot_value frame]=Returned(FloatingBinding(FloatBits Binary16 raw))/\
 focused_dot_store_environment frame(nested_dot_truncated _ _ _ _ site)=Some(FloatingBinding(FloatBits Binary16 raw))/\
 floating_raw_valid Binary16 raw/\
 resolve_memref_access(source_contract_index target)(ordinary_source_view focus)
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]=
 Returned(output_offset(original_reached_column_slot focus row column))/\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (source_entry_before column)(FloatingMemrefBinding Binary16(ordinary_source_view focus))
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]
 (FloatingBinding(FloatBits Binary16 raw))=Returned(source_entry_after column)/\
 floating_slot_value(config_byte_order(source_contract_memory target))(ordinary_source_final focus)(original_reached_column_slot focus row column)=Some raw.
Proof.
 intros target source selector schema bound checked site controls stores input focus row column Row Column.
 destruct(admitted_nested_reached_dot _ _ _ _ _ _ _ _ _ focus row column Row Column)as[local[Binding[frame[Upper[Range View]]]]].
 destruct(actual_original_same_reached_frame_store _ _ _ _ _ _ _ _ stores _ focus row column local frame Row Column Binding View)
 as[raw[Value[RawValid[Resolve Store]]]].
 destruct(actual_focused_original_fold_prefix_and_truncation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame raw
 (nested_dot_described _ _ _ _ site)(nested_dot_left_independent _ _ _ _ site)(nested_dot_right_independent _ _ _ _ site)Value)
 as[samples[Prefix[Trace[Indices[Count Truncate]]]]].
 rewrite Upper in Prefix,Indices,Count.
 exists local;split;[exact Binding|]. exists frame,samples,raw.
 split;[exact Upper|]. split;[exact Prefix|]. split;[exact Trace|]. split;[exact Indices|]. split;[exact Count|].
 split;[exact Truncate|]. split;[exact Value|]. split;[exact RawValid|]. split;[exact Resolve|]. split;[exact Store|].
 eapply actual_original_stored_half_is_the_final_observed_half;
 [exact stores|exact Row|exact Column|exact RawValid|exact Resolve|exact Store].
Qed.
