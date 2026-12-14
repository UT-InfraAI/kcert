(** Original output stores are tied to one actual admitted source focus. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome NormalizedStructured
 NormalizedDeclarations FloatingOps FloatingCompute RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments Memref LaunchContext NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm mapping.SerialOutputFoldForm halfdot.SerialOutputFoldSourceFocus prefix.PrefixExecution prefix.PurePrefix prefix.ConstantPrefixBindings correspondence.SourcePrefixAffine mapping.OutputFoldAccess affine.AffineAccessFootprints memory.IndexProvenance correspondence.OriginalSourceControls memory.RankOneAccess.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext RectangularSourceSlots SerialOutputFoldSourceFocus NestedHalfDotSourceFocus NestedHalfDotSourceSlots NestedHalfDotSourceAdmission NestedHalfDotContextObserver.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextStores.
From Kcert.Analyses Require Import correspondence.ActualFloatingStoreFrames.
From Kcert.Domains.halfdot Require Import SourceEntryMemoryChain.
Definition original_reached_column_slot {target source selector schema bound checked site controls input}
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column:=
 rectangular_source_slot Binary16(view_allocation(ordinary_source_view focus))0(ordinary_source_columns focus)
 (source_entry_index(focused_source_row_entry row),source_entry_index column).
Theorem actual_original_reached_column_store:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 exists raw,floating_raw_valid Binary16 raw /\
 resolve_memref_access(source_contract_index target)(ordinary_source_view focus)
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]=
 Returned(output_offset(original_reached_column_slot focus row column)) /\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
 (source_entry_before column)(FloatingMemrefBinding Binary16(ordinary_source_view focus))
 [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]
 (FloatingBinding(FloatBits Binary16 raw))=Returned(source_entry_after column).
Proof.
 intros target source selector schema bound checked site controls stores input focus row column Row Column.
 destruct(admitted_nested_reached_dot _ _ _ _ _ _ _ _ _ focus row column Row Column)as[local[Binding[frame[Upper[CountRange View]]]]].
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
 exists raw;split;[exact ValidRaw|].
 split;[|exact Stored].
 unfold original_reached_column_slot,rectangular_source_slot;cbn[output_offset floating_bytes];rewrite Z.add_0_l;exact Resolved.
Qed.
Theorem actual_original_column_headers_frame:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 source_entry_headers_frame [original_reached_column_slot focus row column]column.
Proof.
 intros target source selector schema bound checked site controls stores input focus row column Row Column.
 destruct(actual_original_reached_column_store _ _ _ _ _ _ _ _ stores _ focus row column Row Column)as[raw[Valid[Resolve Store]]].
 unfold source_entry_headers_frame.
 pose proof(actual_floating_store_headers_frame _ _ _ _ _ _ _ _ _ _ Valid Resolve Store)as Frame.
 exact Frame.
Qed.
