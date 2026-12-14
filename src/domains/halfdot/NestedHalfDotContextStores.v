(** Physical output-slot meaning from checked original address arithmetic. *)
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
Definition nested_context_affine_seed {source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 let description:=admitted_nested_description site in
 source_rectangular_affine_seed(rectangular_prefix description)(rectangular_row_induction description)
   (rectangular_setup(rectangular_row description))(rectangular_column_induction(rectangular_row description)).
Record checked_nested_context_stores target source selector schema bound checked site
 (controls:checked_admitted_nested_controls target source selector schema bound checked site):={
 nested_context_pitch:Z;
 nested_context_columns_literal:admitted_source_columns _ _ _ _ _ _ _ controls=OriginalLiteralIndex nested_context_pitch;
 nested_context_writes:list affine_access_footprint;
 nested_context_writes_checked:check_output_fold_writes(decoded_function_parameters(nested_source_kernel _ _ _ _ site))
   (nested_context_affine_seed site)nested_context_pitch(rectangular_body(rectangular_row(admitted_nested_description site)))=Some nested_context_writes
}.
Arguments nested_context_pitch {target source selector schema bound checked site controls} _.
Arguments nested_context_columns_literal {target source selector schema bound checked site controls} _.
Arguments nested_context_writes {target source selector schema bound checked site controls} _.
Arguments nested_context_writes_checked {target source selector schema bound checked site controls} _.
Theorem admitted_nested_context_column_pitch:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input),
 ordinary_source_columns focus=nested_context_pitch stores.
Proof.
 intros target source selector schema bound checked site controls stores input focus.
 destruct(nested_source_literal_controls_sound _ _ _ _ site(admitted_source_literals_checked _ _ _ _ _ _ _ controls))
   as[Pure[Lower[Step Rest]]].
 destruct(nested_source_origin_controls_sound _ _ _ _ site _ _ _ _(admitted_source_origins_checked _ _ _ _ _ _ _ controls))
   as[Rows[Columns RestOrigins]].
 rewrite(nested_context_columns_literal stores)in Columns;cbn[original_index_originb]in Columns.
 apply andb_true_iff in Columns as[Literal Range];apply nonnegative_indexb_spec in Range;unfold nonnegative_index in Range.
 pose proof(checked_actual_source_index_constant _ _ _ _ _ _ _ _ _ _ _ _ Pure Literal(ordinary_source_prefix focus))as Column.
 unfold make_bits in Column;rewrite normalize_bits_small in Column by(pose proof(index_half_modulus(source_contract_index target));lia).
 destruct(actual_source_zero_unit_constants _ _ _ _ _ _ _ _ _ _ _ _ Pure Lower Step(ordinary_source_prefix focus))as[Lo Delta].
 pose proof(actual_source_zero_unit_bounds(source_contract_index target)_ _ _ _ _ Lo Column Delta Range)as Bounds.
 pose proof(ordinary_source_column_bounds focus)as ActualBounds;unfold admitted_nested_description in ActualBounds.
 rewrite ActualBounds in Bounds;inversion Bounds;reflexivity.
Qed.
Theorem nested_reached_coordinate_ranges:forall target source selector schema bound checked site controls input
 (focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column,
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 0<=source_entry_index(focused_source_row_entry row)<ordinary_source_rows focus /\
 0<=source_entry_index column<ordinary_source_columns focus.
Proof.
 intros target source selector schema bound checked site controls input focus row column Row Column.
 assert(Member:In(source_entry_index(focused_source_row_entry row),source_entry_index column)(source_rectangular_coordinates(ordinary_source_foci focus))).
 { unfold source_rectangular_coordinates;apply in_flat_map;exists row;split;[exact Row|]. apply in_map_iff;exists column;split;[reflexivity|exact Column]. }
 rewrite(ordinary_source_complete_coordinates focus)in Member.
 apply source_rectangular_active_membership in Member;[exact Member|exact(ordinary_source_rows_nonnegative focus)|pose proof(ordinary_source_columns_positive focus);lia].
Qed.
Definition nested_context_reached_store target source selector schema bound checked site controls input slot:Prop:=
 exists(focus:admitted_nested_source_focus target source selector schema bound checked site controls input)row column local,
 In row(ordinary_source_foci focus) /\In column(focused_source_column_entries row) /\
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local /\
 exists frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
   (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
   (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
   (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
   (source_entry_before column)(source_entry_after column),
 exists raw,
 output_format slot=Binary16 /\output_allocation slot=view_allocation(ordinary_source_view focus) /\
 focused_dot_store_environment frame(nested_dot_truncated _ _ _ _ site)=Some(FloatingBinding(FloatBits Binary16 raw)) /\
 floating_raw_valid Binary16 raw /\
 resolve_memref_access(source_contract_index target)(ordinary_source_view focus)
   [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]=Returned(output_offset slot) /\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(admitted_nested_source_context target))
   (source_entry_before column)(FloatingMemrefBinding Binary16(ordinary_source_view focus))
   [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]
   (FloatingBinding(FloatBits Binary16 raw))=Returned(source_entry_after column).
Theorem nested_original_observation_store_meaning:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input observation,
 nested_original_observation_fact target source selector schema bound checked site controls input observation->
 nested_context_reached_store target source selector schema bound checked site controls input(nested_observation_slot observation).
Proof.
 intros target source selector schema bound checked site controls stores input observation Actual.
 destruct Actual as[focus[row[column[Row[Column At]]]]].
 destruct At as[local[Binding[frame[Upper[View[Samples[Count[Indices Slot]]]]]]]].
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
 exists focus,row,column,local;split;[exact Row|];split;[exact Column|];split;[exact Binding|]. exists frame,raw.
 rewrite Slot;cbn[rectangular_source_slot output_format output_allocation output_offset floating_bytes].
 split;[reflexivity|];split;[reflexivity|];split;[exact Value|];split;[exact ValidRaw|];split;[|exact Stored].
 change(resolve_memref_access(source_contract_index target)(ordinary_source_view focus)
   [Bits Index(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column)]=
   Returned(2*(source_entry_index(focused_source_row_entry row)*ordinary_source_columns focus+source_entry_index column))).
 exact Resolved.
Qed.
Definition certify_nested_context_stores target source selector schema bound checked site
 (controls:checked_admitted_nested_controls target source selector schema bound checked site):
 option(checked_nested_context_stores target source selector schema bound checked site controls).
Proof.
 destruct(admitted_source_columns _ _ _ _ _ _ _ controls)as[pitch|lower upper]eqn:Origin;[|exact None].
 destruct(check_output_fold_writes(decoded_function_parameters(nested_source_kernel _ _ _ _ site))
   (nested_context_affine_seed site)pitch(rectangular_body(rectangular_row(admitted_nested_description site))))as[writes|]eqn:Writes;[|exact None].
 exact(Some{|nested_context_pitch:=pitch;nested_context_columns_literal:=Origin;
   nested_context_writes:=writes;nested_context_writes_checked:=Writes|}).
Defined.
