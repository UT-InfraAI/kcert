(** Whole serial source memory frames and stored values from actual reached
    columns and their checked row-major output addresses. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMemoryTotality RuntimeBinding RuntimeMemory RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext LaunchCoverage StaticAttributions StaticScratch AttributedInvocation ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress PhaseAdmission OperationalConfluence.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses.memory Require Import NumericalOutputStore.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement SourcePrefixAffine.
From Kcert.Domains.halfdot Require Import SourceEntryMemoryChain.
From Kcert.Analyses.correspondence Require Import ActualFloatingStoreFrames.
From Kcert.Analyses.mapping Require Import RectangularOwnership SerialRectangularForm SerialOutputFoldForm.
From Kcert.Analyses.readonly Require Import ReadonlySetup ReadonlyRegion.
From Kcert.Analyses.collective Require Import IterationCollective.
From Kcert.Analyses.execution Require Import NoMemoryExecution.
From Kcert.Analyses.correspondence Require Import CanonicalPostCompletion.
From Kcert.Forms.distribute_carries Require Import IndependentCarryPublicationReads.
From Kcert.Domains.halfdot Require Import LaneCaptureInference.
From Kcert.Analyses.prefix Require Import PrefixExecution PrimitivePrefixControl PurePrefixHistory.
From Kcert.Analyses.correspondence Require Import CanonicalPostFactory OwnedPostDispatch.
From Kcert.Analyses.contextual Require Import ContextualValuePrefix ContextualValueControlAdmission.
From Kcert.Domains.halfdot Require Import CanonicalOutputExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Analyses.admission Require Import PrimitivePrefixAdmissionControl.
From Kcert.Analyses.correspondence Require Import OwnedScratchConstruction.
From Kcert.Analyses.execution Require Import StructuredControlFrame.
From Kcert.Analyses.admission Require Import MappedCollectiveAdmission OwnedAttributionAdmission.
From Kcert.Analyses.mapping Require Import RectangularLaneOwners.
From Kcert.Analyses.publication Require Import WaitingPublishedWords BlockWordPublication.
From Kcert.Analyses.collective Require Import BlockPoolConflicts.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.collective Require Import CollectiveInitializationFrame CollectivePostReplay.
From Kcert.Analyses.publication Require Import PublicationBindingFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourceLaunch.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryActualCall IndependentCarryActualPublication IndependentCarryActualCapacity IndependentCarryPublishedReads IndependentCarryReleasedVector IndependentCarrySetupOrigin IndependentCarryConstructedRelease IndependentCarryPostEntry IndependentCarryLeaderExecution IndependentCarryStoreOperands IndependentCarryReduction IndependentCarryReductionEntry.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarryConstructedLeader.
From Kcert.Analyses.correspondence Require Import ActualOrdinaryHalfCompletion ActualOwnedHalfStoreAddress.
From Kcert.Forms.distribute_carries Require Import IndependentCarryCompleteOutput.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanOrdinaryPublication OwnedBooleanCapacityStep CanonicalBooleanCapacity CanonicalCapacityWords.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic.
From Kcert.Analyses.boolean Require Import RetainedCanonicalCapacity OwnedBooleanInitialContext OwnedBooleanInitialEnvironment OwnedBooleanEntryFactory OwnedBooleanDenseViews.
From Kcert.Analyses.publication Require Import OwnedPublishedWordArray ActualSetupPublicationBindings.
From Kcert.Domains.halfdot Require Import ReadonlyPreparedEvents.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SourceFinal.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let coordinates:=independent_front_coordinates _ _ _ _ _ _ _ front.
Let shape:=readonly_output_shape coordinates.
Let settings:=baseline_settings target shape.
Let preparation:=readonly_phase_preparation _ _ _ _ phase.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let initial_facts:=readonly_phase_initial_facts _ _ _ _ phase.
Let checked:=readonly_phase_protocol _ _ _ _ phase.
Let owned_entry:=readonly_phase_entry _ _ _ _ phase.
Let extent:=readonly_output_extent coordinates.
Variable input:normalized_invocation_input.
Variable focus:independent_source_focus target session bound rows columns site input.
Variable invocation:prepared_invocation.
Variable call:independent_actual_call target session bound rows columns site source candidate input focus invocation.
Let Finite:=independent_call_finite _ _ _ _ _ _ _ _ _ _ _ call.
Let Global:=independent_call_globals _ _ _ _ _ _ _ _ _ _ _ call.
Let realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global.
Let origin:=owned_boolean_origin(independent_source_arguments _ _ _ _ _ _ _ focus)declarations(realized_owned_instances _ _ _ realization).
Let fuel:=N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked).
Let evidence:=independent_retained_evidence target session bound rows columns site source candidate input focus invocation call fuel.
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ owned_entry)(realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ owned_entry)(realized_owned_instances _ _ _ realization).
Let data:=independent_front_reduction _ _ _ _ _ _ _ front.
Let post_checked:=readonly_phase_post _ _ _ _ phase.
Let dispatch:=canonical_dispatch _ _ _ _ _ _ _ post_checked.
Variable reduction_entry:checked_independent_reduction_entry target session bound rows columns site source candidate names.
Hypothesis Caller:serial_source_contract _ _ _ _(session_admission _ session)input.
Hypothesis Prepared:owned_source_prepare target source(session_selector _ session)shape preparation input=Returned invocation.
Variable output:memref_descriptor.
Hypothesis Output:argument_view(input_values input)(readonly_output_position coordinates)=Some output.
Let active_slots:=rectangular_source_slots owned_output_format(view_allocation output)0(independent_source_rows _ _ _ _ _ _ _ focus)columns.
Let reached_slot row column:=rectangular_source_slot owned_output_format(view_allocation output)0 columns
 (source_entry_index(focused_source_row_entry row),source_entry_index column).
Let description:=serial_output_fold_data _ _(carry_site_rectangular _ _ _ _ _ site).
Let row_form:=rectangular_row description.

Theorem actual_independent_source_stored_slot:forall row column_entry,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 exists arguments raw,floating_raw_valid owned_output_format raw/\
 resolve_memref_access(source_contract_index target)output arguments=Returned(output_offset(reached_slot row column_entry))/\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (source_entry_before column_entry)(FloatingMemrefBinding owned_output_format output)arguments(FloatingBinding(FloatBits owned_output_format raw))=
   Returned(source_entry_after column_entry).
Proof.
 intros row column_entry Row Column.
 destruct(actual_independent_source_observation target session bound rows columns site source candidate names input focus row column_entry Row Column)as[observation _].
 destruct(actual_independent_every_complete_output target session bound rows columns site source candidate names input focus invocation call reduction_entry
   row column_entry observation Caller Prepared Row Column)as[view[arguments[raw[offset[Argument[Valid[Resolved[Store[Offset All]]]]]]]]].
 assert(Same:view=output).
 { change(argument_view(input_values input)(readonly_output_position coordinates)=Some view)in Argument;congruence. }
 subst view;exists arguments,raw;split;[exact Valid|];split;[|exact Store].
 unfold reached_slot,rectangular_source_slot;cbn[output_offset fst snd floating_bytes];rewrite Z.add_0_l.
 rewrite Offset in Resolved;exact Resolved.
Qed.

Theorem independent_source_slot_active:forall row column_entry,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 In(reached_slot row column_entry)active_slots.
Proof.
 intros row column_entry Row Column.
 destruct(independent_source_reached_ranges _ _ _ _ _ _ _ focus row column_entry Row Column)as[Rows Columns].
 unfold active_slots,rectangular_source_slots,reached_slot;apply in_map_iff.
 exists(source_entry_index(focused_source_row_entry row),source_entry_index column_entry);split;[reflexivity|].
 apply source_rectangular_active_membership;[pose proof(independent_source_row_range _ _ _ _ _ _ _ focus);lia|
   pose proof(carry_site_columns_positive _ _ _ _ _ site);lia|split;assumption].
Qed.

Theorem actual_independent_source_row_memory_chain:forall row,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->
 focused_source_setup_memory row=source_entry_before(focused_source_row_entry row)/\
 empty_source_loop_trace(source_contract_index target)
   (empty_source_region_body(focused_source_column_fuel row)(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
     (focused_source_setup_environment row)(rectangular_column_induction row_form)(rectangular_body row_form))
   0 columns(focused_source_setup_memory row)(focused_source_column_entries row)(source_entry_after(focused_source_row_entry row)).
Proof.
 intros row Row.
 destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Row)as[entry[Entry[Same Valid]]].
 destruct Valid as[Binding[Setup[Bounds Collected]]].
 destruct(checked_serial_output_fold_components _ _(carry_site_rectangular _ _ _ _ _ site))as[_[_[_[_[_[Read _]]]]]].
 assert(Supported:forallb readonly_primitiveb(rectangular_setup row_form)=true).
 { rewrite forallb_forall in Read|-*;intros instruction Member.
   specialize(Read instruction Member);destruct instruction;cbn[readonly_setup_instructionb readonly_primitiveb]in Read|-*;discriminate||reflexivity. }
 split;[eapply readonly_prefix_memory;[exact Supported|exact Setup]|].
 exact(proj1(proj2(collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected))).
Qed.

Theorem actual_independent_source_column_headers_frame:forall row column_entry,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 source_entry_headers_frame[reached_slot row column_entry]column_entry.
Proof.
 intros row column_entry Row Column.
 destruct(actual_independent_source_stored_slot row column_entry Row Column)as[arguments[raw[Valid[Resolved Store]]]].
 unfold source_entry_headers_frame;eapply actual_floating_store_headers_frame;[exact Valid|exact Resolved|exact Store].
Qed.
Theorem actual_independent_source_row_headers_frame:forall row,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->source_entry_headers_frame active_slots(focused_source_row_entry row).
Proof.
 intros row Row;destruct(actual_independent_source_row_memory_chain row Row)as[Setup Trace].
 unfold source_entry_headers_frame;rewrite <-Setup;eapply actual_empty_source_loop_headers_frame;[exact Trace|].
 apply Forall_forall;intros column_entry Column.
 destruct(actual_independent_source_column_headers_frame row column_entry Row Column)as[Headers Frame].
 split;[exact Headers|];eapply memory_framing_slots_mono;[|exact Frame].
 intros slot[Same|[]];subst slot;eapply independent_source_slot_active;[exact Row|exact Column].
Qed.
Theorem actual_independent_source_final_headers_frame:
 memory_headers_equiv(listed_memory(input_caller input))(independent_source_final _ _ _ _ _ _ _ focus)/\
 memory_framing active_slots(listed_memory(input_caller input))(independent_source_final _ _ _ _ _ _ _ focus).
Proof.
 pose proof(independent_source_prefix _ _ _ _ _ _ _ focus)as Prefix.
 pose proof(parallel_root_checked _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site))as Root.
 destruct(actual_source_pure_prefix_execution _ _ _ _ _ _ _ _ _ _(paired_prefix_pure _ _ _ Root)Prefix)as[Pure Memory].
 rewrite <-Memory.
 eapply actual_empty_source_loop_headers_frame;[exact(proj1(proj2(collect_empty_source_loop_sound _ _ _ _ _ _ _ _(independent_source_collection _ _ _ _ _ _ _ focus))))|].
 apply Forall_forall;intros entry Entry.
 destruct(forall2_source_entry_member _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Entry)as[row[Row[Same Valid]]].
 rewrite <-Same;eapply actual_independent_source_row_headers_frame;exact Row.
Qed.
Theorem independent_distinct_coordinate_slots_disjoint:forall row column_entry other_row other_column,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 In other_row(independent_source_foci _ _ _ _ _ _ _ focus)->In other_column(focused_source_column_entries other_row)->
 (source_entry_index(focused_source_row_entry row)<>source_entry_index(focused_source_row_entry other_row)\/
  source_entry_index column_entry<>source_entry_index other_column)->
 floating_slot_disjoint(reached_slot row column_entry)(reached_slot other_row other_column).
Proof.
 intros row column_entry other_row other_column Row Column OtherRow OtherColumn Different.
 destruct(independent_source_reached_ranges _ _ _ _ _ _ _ focus row column_entry Row Column)as[Rows Columns].
 destruct(independent_source_reached_ranges _ _ _ _ _ _ _ focus other_row other_column OtherRow OtherColumn)as[OtherRows OtherColumns].
 assert(Index:source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry<>
   source_entry_index(focused_source_row_entry other_row)*columns+source_entry_index other_column).
 { intros Same;destruct(rectangular_linear_index_injective _ _ _ _ _(carry_site_columns_positive _ _ _ _ _ site)Columns OtherColumns Same)as[R C];
   destruct Different;congruence. }
 unfold floating_slot_disjoint,reached_slot,rectangular_source_slot;cbn[output_format output_offset output_allocation floating_bytes fst snd].
 fold (@owned_output_bytes output_profile);pose proof owned_output_bytes_positive as WidthPositive.
 destruct(Z_lt_ge_dec(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry)
   (source_entry_index(focused_source_row_entry other_row)*columns+source_entry_index other_column));[right;left|right;right];nia.
Qed.
Theorem actual_independent_column_preserves_distinct_slot:forall row column_entry other_row other_column,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 In other_row(independent_source_foci _ _ _ _ _ _ _ focus)->In other_column(focused_source_column_entries other_row)->
 (source_entry_index(focused_source_row_entry row)<>source_entry_index(focused_source_row_entry other_row)\/
  source_entry_index column_entry<>source_entry_index other_column)->
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after column_entry)(reached_slot other_row other_column)=
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_before column_entry)(reached_slot other_row other_column).
Proof.
 intros row column_entry other_row other_column Row Column OtherRow OtherColumn Different.
 destruct(actual_independent_source_stored_slot row column_entry Row Column)as[arguments[raw[Valid[Resolve Store]]]].
 eapply actual_floating_store_preserves_other_slot;[exact Valid|exact Resolve|exact Store|].
 eapply independent_distinct_coordinate_slots_disjoint;[exact Row|exact Column|exact OtherRow|exact OtherColumn|exact Different].
Qed.
Theorem actual_independent_row_preserves_distinct_slot:forall row other_row other_column,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->
 In other_row(independent_source_foci _ _ _ _ _ _ _ focus)->In other_column(focused_source_column_entries other_row)->
 source_entry_index(focused_source_row_entry row)<>source_entry_index(focused_source_row_entry other_row)->
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after(focused_source_row_entry row))(reached_slot other_row other_column)=
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_before(focused_source_row_entry row))(reached_slot other_row other_column).
Proof.
 intros row other_row other_column Row OtherRow OtherColumn Different.
 destruct(actual_independent_source_row_memory_chain row Row)as[Setup Trace].
 rewrite <-Setup;eapply actual_empty_source_loop_preserves_slot;[exact Trace|].
 apply Forall_forall;intros column_entry Column.
 eapply actual_independent_column_preserves_distinct_slot;[exact Row|exact Column|exact OtherRow|exact OtherColumn|left;exact Different].
Qed.
Theorem actual_independent_selected_value_persists_to_row:forall row column_entry,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after(focused_source_row_entry row))(reached_slot row column_entry)=
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after column_entry)(reached_slot row column_entry).
Proof.
 intros row column_entry Row Column.
 destruct(actual_independent_source_row_memory_chain row Row)as[Setup Trace].
 eapply actual_empty_source_loop_retains_selected_entry_slot;[exact Trace|eapply actual_empty_source_loop_indices_unique;exact Trace|exact Column|].
 apply Forall_forall;intros other Other Different.
 eapply actual_independent_column_preserves_distinct_slot;[exact Row|exact Other|exact Row|exact Column|right;exact Different].
Qed.
Theorem actual_independent_selected_value_persists_to_final:forall row column_entry,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 floating_slot_value(config_byte_order(source_contract_memory target))(independent_source_final _ _ _ _ _ _ _ focus)(reached_slot row column_entry)=
 floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after column_entry)(reached_slot row column_entry).
Proof.
 intros row column_entry Row Column.
 transitivity(floating_slot_value(config_byte_order(source_contract_memory target))(source_entry_after(focused_source_row_entry row))(reached_slot row column_entry)).
 - destruct(collect_empty_source_loop_sound _ _ _ _ _ _ _ _(independent_source_collection _ _ _ _ _ _ _ focus))as[_[Trace Indices]].
   eapply actual_empty_source_loop_retains_selected_entry_slot;[exact Trace|eapply actual_empty_source_loop_indices_unique;exact Trace| |].
   + destruct(forall2_source_focus_member _ _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Row)as[entry[Member[Same Valid]]].
     rewrite Same;exact Member.
   + apply Forall_forall;intros entry Member Different.
     destruct(forall2_source_entry_member _ _ _ _ _(independent_source_reached_foci _ _ _ _ _ _ _ focus)Member)as[other[Other[Same Valid]]].
     rewrite <-Same in Different|-*;eapply actual_independent_row_preserves_distinct_slot;[exact Other|exact Row|exact Column|exact Different].
 - eapply actual_independent_selected_value_persists_to_row;[exact Row|exact Column].
Qed.
Theorem actual_independent_stored_half_is_final:forall row column_entry arguments raw,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 floating_raw_valid owned_output_format raw->
 resolve_memref_access(source_contract_index target)output arguments=Returned(output_offset(reached_slot row column_entry))->
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (source_entry_before column_entry)(FloatingMemrefBinding owned_output_format output)arguments(FloatingBinding(FloatBits owned_output_format raw))=
   Returned(source_entry_after column_entry)->
 floating_slot_value(config_byte_order(source_contract_memory target))(independent_source_final _ _ _ _ _ _ _ focus)(reached_slot row column_entry)=Some raw.
Proof.
 intros row column_entry arguments raw Row Column Valid Resolve Store.
 rewrite(actual_independent_selected_value_persists_to_final row column_entry Row Column).
 eapply actual_floating_store_defines_slot;[exact Valid|exact Resolve|exact Store].
Qed.
End SourceFinal.


End OutputProfile.
