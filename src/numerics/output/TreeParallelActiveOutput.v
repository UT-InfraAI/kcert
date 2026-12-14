From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate CheckedParallelWorker CheckedParallelWorkerEntry ParallelWorkerNumericalChecks.
From Kcert.Domains.halfdot Require Import TreeParallelEntry ParallelWorkerActiveCapacity ParallelPhaseActualCall ParallelWorkerResultBindings ParallelWorkerRootBindings ParallelPhaseReleasedWords ParallelPhaseReleasedMemory.
From Kcert.Domains.halfdot Require Import TreeImmutableOutput.
From Kcert.Numerics.output Require Import TreePostCompleteNumericalOutput.
(** Actual source, capacity and release executions derive every complete output half. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import FloatingOps FloatingCompute FloatingResult FloatingNumericalBudget SequenceAdmission Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext Interleaving Barrier ThreadStep Trace Progress
 NormalizedInvocation Invocation KernelArguments.
From Kcert.Analyses Require Import halfdot.HalfDotSourceContextTrace halfdot.HalfDotForm mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus mapping.RectangularLaneOwners.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Analyses Require Import collective.CollectivePostReplay correspondence.OriginalInputOutputEvents publication.WaitingPublishedWords halfdot.ActualHalfProductPartition halfdot.ActualLaneIndices halfdot.OriginalOperandLookup base.StridedReductionPartition halfdot.ImmutablePartitionCorrespondence.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelLocalChecks OriginalParallelCandidate OriginalParallelEntryFreshness OriginalParallelCallerBounds OriginalParallelActualCall OriginalParallelResultArithmetic.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CheckedBooleanOrdinaryPublication boolean.OwnedBooleanEntryFactory boolean.CanonicalBooleanCapacity boolean.RetainedCanonicalCapacity.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic.
From Kcert.Spec.machine Require Import ByteEncoding MemoryTotality PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract FloatingObservation NumericalObservation NumericalProfiles.
From Kcert.Analyses Require Import execution.RuntimeResultReadFrames.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport admission.MappedCollectiveAdmission contextual.ContextualAdmission execution.IterationControl.
From Kcert.Domains.halfdot Require Import CanonicalOutputSyntax CanonicalImmutableOutput.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax correspondence.CanonicalPostFactory correspondence.OwnedPostDispatch correspondence.OriginalParallelPostfixChecks halfdot.HalfDotFoldExecution halfdot.FP32LocalTrace correspondence.CanonicalParallelParentAgreement readonly.ReadonlyPrefixAdmissionFacts prefix.PurePrefix publication.ActualOrdinaryPublicationFrame publication.PublicationBindingFrame.
From Kcert.Numerics.output Require Import CanonicalPostCompleteNumericalOutput PublishedParallelPolicy OriginalGuardedRecipe.
From Kcert.Domains.halfdot Require Import ObservedOriginalNumericalExecution OriginalSerialOutcomeBridge.
From Kcert.Framework Require Import SourceLaunch SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe.
From Kcert.Domains.halfdot Require Import CompiledHalfDotSlotBudget NestedHalfDotContextObserver NestedHalfDotCompiledContext.
From Kcert.Domains.halfdot Require Import OriginalParallelActiveCapacity OriginalParallelNumericalChecks OriginalParallelResultBindings OriginalParallelReleasedWords OriginalParallelReleasedMemory OriginalParallelRootBindings OriginalParallelControlBindings OriginalParallelOutputOrigin ActualOriginalColumnInputFrames RectangularSourceSlots ActualOriginalOwnedEntry.
From Kcert.Analyses Require Import boolean.OwnedBooleanInitialContext boolean.OwnedBooleanDenseViews boolean.CanonicalCapacityWords.
From Kcert.Analyses Require Import halfdot.CapacityDotHeadroom halfdot.CappedDotHeadroom base.RoundedReductionTree.
From Kcert.Spec.numerics Require Import HalfDotGuards.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Theorem prepared_tree_source_column_defines_complete_numerical_half {product_cap:half_product_cap}:
forall (target:baseline_target),
forall (session:source_session target),
forall (bound:nat),
forall (initialized:compiled_halfdot_initialization target session bound),
forall (lanes:Z),
forall (source:normalized_module),
forall (entry:(checked_tree_parallel_entry (product_cap:=product_cap)) target session bound initialized lanes source),
let candidate:=(tree_entry_phase (product_cap:=product_cap)) _ _ _ _ _ _ entry in
let preparation:=phase_candidate_preparation _ _ _ _ _ _ candidate in
let shape:=original_parallel_shape target session bound initialized lanes in
let settings:=baseline_settings target shape in
let plan:=owned_preparation_candidate _ _ _ _ preparation in
let kernel:=owned_preparation_kernel _ _ _ _ preparation in
let site:=initialized_nested_site _ _ _ initialized in
let controls:=initialized_nested_controls _ _ _ initialized in
let syntax:=phase_candidate_syntax _ _ _ _ _ _ candidate in
let checked:=phase_candidate_protocol _ _ _ _ _ _ candidate in
let parameters:=decoded_function_parameters kernel in
let declarations:=decoded_function_attributions kernel in
let fuel:=N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked) in
forall (input:normalized_invocation_input),
forall (focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input),
forall (invocation:prepared_invocation),
let initial:=prepared_initial invocation in
forall row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column))source_samples reference,
 serial_source_contract _ _ _ _(session_admission _ session)input->owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local->
 collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))(nested_dot_form _ _ _ _ site)
 (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (focused_dot_parent frame)(nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)0(source_entry_before column)=Returned source_samples->
 half_dot_fold_trace(source_contract_index target)(half_dot_suffix(nested_dot_form _ _ _ _ site))local_fp32_zero source_samples(focused_dot_value frame)->
 eval_floating(source_contract_index target)(FloatTruncate NearestEven)[focused_dot_value frame]=Returned(FloatingBinding(FloatBits Binary16 reference))->
 floating_raw_valid Binary16 reference->

 exists raw,floating_budget_equiv Binary16(original_guarded_fp16_budget source_samples)reference raw/\
 forall schedule other other_events,run_trace schedule initial=Returned(other,other_events)->collective_finished other->
 floating_slot_value(config_byte_order(source_contract_memory target))(collective_memory other)(original_reached_column_slot focus row column)=Some raw.
Proof.
 intros target session bound initialized lanes source entry candidate preparation shape settings plan kernel site controls syntax checked parameters declarations fuel input focus invocation initial row column local frame source_samples reference Caller Prepared Row Column Binding Collected SourceFold SourceTruncate RawValid.
 set(numerical:=tree_entry_numerical _ _ _ _ _ _ entry).
 destruct(prepared_worker_source_column_active_capacity _ _ _ _ _ _ candidate(tree_entry_worker _ _ _ _ _ _ entry) input focus invocation row column local frame source_samples
 Caller Prepared Row Column Binding Collected)
 as(Finite&Global&schedule&waiting&events&results&selected&released&publication&ordered&samples&Initialized&Run&Indices&Evidence&Ready&Member&SelectedOwner&Release&Reach&Memory&Selected&Claims&Order&Length&Traces&Complete&Identity&Partition).
 set(realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global).
 set(partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _(phase_candidate_entry _ _ _ _ _ _ candidate))
 (realized_owned_instances _ _ _ realization)).
 set(flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _(phase_candidate_entry _ _ _ _ _ _ candidate))
 (realized_owned_instances _ _ _ realization)).
 destruct(prepared_parallel_phase_constructs_actual_call _ _ _ _ _ _ candidate input focus invocation Caller Prepared)
 as[OtherFinite OtherGlobal Contract Attached OtherInitialized Phase Grid InitialSettings Projection Capabilities Roles].
 pose proof(proj1(Forall_forall _ _)Evidence selected Member)as Retained.
 pose proof Retained as(BeforeReach&OriginalAt&CurrentAt&History&SetupModels&Payload&Published&PublicationModels&SetupFrame&PublicationBindings&Raw&Boolean&BeforeLedger).
 assert(Owned:initialize_owned_invocation _ _ _ realization(baseline_barriers(selected_contract target))
 (decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned initial)by exact Initialized.
 destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned(nth_error_In _ _ OriginalAt))
 as(participant&Thread&ParticipantOwner&PhysicalBound&Attributions).
 set(physical:=thread_context(collective_thread(capacity_result_original selected))).
 assert(Physical:physical=participant_context participant)by(unfold physical;rewrite Thread;reflexivity).
 assert(BoundContext:check_bound_launch_context(settings_limits settings)shape physical=Returned tt)by(rewrite Physical;exact PhysicalBound).
 pose proof(bound_context_execution _ _ _ BoundContext)as ExecutionContext.
 destruct(nested_reached_coordinate_ranges _ _ _ _ _ _ _ _ _ focus row column Row Column)as[SourceRow SourceColumn].
 destruct(actual_original_caller_rectangle_within_static_parallel_shape _ _ _ initialized input focus Caller)as[Rows Columns].
 assert(StaticRow:0<=source_entry_index(focused_source_row_entry row)<original_parallel_rows _ _ _ initialized).
 { split;[exact(proj1 SourceRow)|eapply Z.lt_le_trans;[exact(proj2 SourceRow)|exact(proj2 Rows)]]. }
 assert(StaticColumn:0<=source_entry_index column<original_parallel_columns _ _ _ initialized).
 { split;[exact(proj1 SourceColumn)|eapply Z.lt_le_trans;[exact(proj2 SourceColumn)|exact(proj2 Columns)]]. }
 assert(Block:context_block(physical_access_context physical)=Z.to_N(source_entry_index(focused_source_row_entry row)*original_parallel_columns _ _ _ initialized+source_entry_index column)).
 { apply(f_equal context_block)in SelectedOwner;exact SelectedOwner. }
 destruct(checked_rectangular_block_owner_has_source_coordinates(settings_limits settings)(original_parallel_columns _ _ _ initialized)
 (original_parallel_rows _ _ _ initialized)lanes physical(source_entry_index(focused_source_row_entry row))(source_entry_index column)
 BoundContext StaticRow StaticColumn Block)as[RowCoordinate ColumnCoordinate].
 destruct(worker_result_derives_output_bindings _ _ _ _ _ _ candidate(tree_entry_worker _ _ _ _ _ _ entry) input focus Finite Global
 (baseline_barriers(selected_contract target))initial fuel row column local frame selected Caller Initialized Row Column Binding Retained
 (eq_sym RowCoordinate)(eq_sym ColumnCoordinate)numerical)
 as(Models&Agree&OriginalParameters&CountBinding&Lower&Stride&Upper&One&Zero&Batch&ColumnBinding).
 pose proof(worker_result_retains_source_root _ _ _ _ _ _ candidate(tree_entry_worker _ _ _ _ _ _ entry) input focus Finite Global
 (baseline_barriers(selected_contract target))initial fuel selected Initialized Retained)as RootFrame.
 destruct(actual_original_caller_rectangle_control_bindings _ _ _ initialized input focus Caller)as[RootRows[RootColumns[RowsRange ColumnsRange]]].
 assert(BatchUpper:capacity_result_publication selected(canonical_batch_upper_id(parallel_post_roles site syntax lanes))=
 Some(ScalarBinding(Bits Index(ordinary_source_rows focus))))by(apply RootFrame;exact RootRows).
 assert(ColumnUpper:capacity_result_publication selected(canonical_column_upper_id(parallel_post_roles site syntax lanes))=
 Some(ScalarBinding(Bits Index(ordinary_source_columns focus))))by(apply RootFrame;exact RootColumns).
 assert(View:capacity_result_publication selected(nested_dot_output_view _ _ _ _ site)=Some(FloatingMemrefBinding Binary16(ordinary_source_view focus)))
 by(apply RootFrame;exact(ordinary_source_root_view focus)).
 assert(SelectedOrder:capacity_lane_order results(context_block(capacity_result_owner selected))(Z.to_nat lanes)ordered)
 by(rewrite SelectedOwner;exact Order).
 destruct(parallel_phase_derives_released_leader_memory _ _ _ _ _ _ candidate input focus Finite Global
 (baseline_barriers(selected_contract target))initial fuel results selected released ordered Initialized Indices Evidence Member Reach Claims SelectedOrder)
 as[PA[FA[PartialPublished[FlagPublished[PostModels LeaderSlots]]]]].
 pose proof Ready as[WaitingReach[WaitingValid[WaitingSettings[WaitingCapabilities[WaitingLedger OtherReady]]]]].
 destruct(actual_owned_capacity_initial_metadata _ _ _ _ _ _ _ _ _ Owned)as[InitialValid[Settings[InitialCapabilities InitialLedger]]].
 assert(WaitingEmpty:collective_publications waiting=[])by(rewrite WaitingLedger;exact InitialLedger).
 destruct(prepared_phase_unreleased_frames_source_column _ _ _ _ _ _ candidate input focus invocation row column schedule waiting events released
 Caller Prepared Row Column Run WaitingEmpty Memory)as[Headers Frame].
 assert(ReleasedSettings:collective_settings released=settings).
 { rewrite(traced_action_settings _ _ _ _ Release);exact WaitingSettings. }
 set(released_capabilities:=collective_capabilities released).
 assert(Scope:launch_context_scope shape(PhysicalContext(settings_limits settings)physical)).
 { exists(settings_limits settings),physical;split;[reflexivity|exact(proj1(check_bound_launch_context_sound _ _ _ BoundContext))]. }
 assert(Lanes:0<lanes<scalar_half(source_contract_index target)Index)
 by exact((local_parallel_lanes_range (product_cap:=product_cap)) _ _ _ _ _ _ _ _(worker_local _ _ _ _ _ _ candidate(worker_entry_checked _ _ _ _ _ _ candidate(tree_entry_worker _ _ _ _ _ _ entry)))).
 assert(PublishedLength:Z.of_nat(length(map capacity_result_published ordered))=lanes).
 { rewrite length_map;pose proof(Forall2_length Order)as OrderedLength;rewrite length_seq in OrderedLength;rewrite <-OrderedLength,Z2Nat.id;lia. }
 assert(CountRange:0<=ordinary_source_count focus<scalar_half(source_contract_index target)Index/\ordinary_source_count focus<=original_parallel_count _ _ _ initialized)
 by apply(actual_original_caller_count_within_static_parallel_limit _ _ _ initialized input focus Caller).
 assert(CountLimit:capacity_product_guardb product_cap (Z.to_nat(ordinary_source_count focus))=true).
 { eapply(capacity_product_guard_downward product_cap (Z.to_nat(ordinary_source_count focus))
 (Z.to_nat(original_parallel_count _ _ _ initialized)));
 [apply Z2Nat.inj_le;lia|exact((worker_numerical_count_limit (product_cap:=product_cap)) _ _ _ _ _ _ candidate numerical)]. }

 set(output_checked:=tree_entry_output _ _ _ _ _ _ entry).
 set(output_shadow:=tree_immutable_ordered_shadow _ _ _ _ _ _ _ _ _ _ _ _ output_checked).
 set(output_source:=output_checked_original _ _ _ _(immutable_output_syntax _ _ _ _ _ _ _ _ _ _ output_shadow)).
 destruct(actual_original_parallel_output_loop_roles _ _ _ _ site output_source)as[OriginalUpper[OriginalInduction[OriginalCarry OriginalForm]]].
 assert(Tid:capacity_result_publication selected(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index 0))).
 { destruct PublicationBindings as[PV[FV Tid]].
   assert(ThreadZero:context_thread(physical_access_context physical)=0%N)by(apply(f_equal context_thread)in SelectedOwner;exact SelectedOwner).
   change(capacity_result_publication selected(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index(Z.of_N(context_thread(physical_access_context physical))))))in Tid.
   rewrite ThreadZero in Tid;exact Tid. }
 assert(SlotIdentity:original_reached_column_slot focus row column=
 {|output_format:=Binary16;output_allocation:=view_allocation(ordinary_source_view focus);
 output_offset:=2*Z.of_N(context_block(physical_access_context physical))|}).
 { assert(Pitch:ordinary_source_columns focus=original_parallel_columns _ _ _ initialized)
   by exact(actual_original_caller_has_checked_column_pitch _ _ _ initialized input focus Caller((worker_numerical_column_pitch (product_cap:=product_cap)) _ _ _ _ _ _ candidate numerical)).
   rewrite Block,Z2N.id by nia;unfold original_reached_column_slot,rectangular_source_slot;cbn;rewrite Pitch;f_equal;ring. }
 assert(OutputLaw:exists raw,floating_budget_equiv Binary16(original_guarded_fp16_budget source_samples)reference raw/\
 forall schedule other other_events,run_trace schedule initial=Returned(other,other_events)->collective_finished other->
 floating_slot_value(config_byte_order(source_contract_memory target))(collective_memory other)
 {|output_format:=Binary16;output_allocation:=view_allocation(ordinary_source_view focus);
 output_offset:=2*Z.of_N(context_block(physical_access_context physical))|}=Some raw).
 {
 eapply((actual_checked_tree_active_post_defines_every_complete_numerical_half (product_cap:=product_cap))
 (source_contract_index target)(parallel_chain_next_facts _ _ _ _ _ _ _ _ _(worker_parent _ _ _ _ _ _ candidate(worker_entry_checked _ _ _ _ _ _ candidate(tree_entry_worker _ _ _ _ _ _ entry))))
 (original_parallel_count _ _ _ initialized)parameters(session_schema _ session)(admitted_source_output_position _ _ _ _ _ _ _ controls)
 (parallel_output_ids site syntax)(nested_original_half_dot_instruction site)(parallel_original_following site)
 (postrelease_yes _ _ _ _(canonical_dispatch _ _ _ _ _ _ _(phase_candidate_post _ _ _ _ _ _ candidate)))(Z.to_nat lanes)(tree_entry_fresh _ _ _ _ _ _ entry)output_checked
 (source_contract_memory target)(map snd parameters)(input_values input)(input_caller input)(focused_dot_parent frame)(source_entry_before column)
 (admitted_nested_source_context target)(focused_dot_fuel frame)source_samples(focused_dot_value frame)reference
 (PhysicalContext(settings_limits settings)physical)(capacity_result_publication selected)(collective_memory released)
 (partial(context_block(capacity_result_owner selected)))(flag(context_block(capacity_result_owner selected)))(map capacity_result_published ordered)
 (ordinary_source_count focus)(ordinary_source_view focus)(admitted_nested_active_slots focus)samples)
 with(post_checked:=phase_candidate_post _ _ _ _ _ _ candidate)
 (settings:=settings)(capabilities:=collective_capabilities released)(state:=released)(index:=capacity_result_index selected)(physical:=physical)(generation:=1%N)
 (inputs:=original_input_allocation_ids parameters(input_values input)(half_dot_prefix(nested_dot_form _ _ _ _ site)))
 (allocation:=view_allocation(ordinary_source_view focus))(slot:=fun block=>Z.of_N block).
 - exact Contract.
 - exact OriginalParameters.
 - exact(actual_region_context_checked _ _ _ _ _ _ _ _ _ _ _(ordinary_source_complete focus)).
 - exact ExecutionContext.
 - exact Models.
 - exact(proj1 CountRange).
 - exact(proj2 CountRange).
 - change(environments_agree_on(original_operand_entry_ids(output_original_form _ _ output_source))(focused_dot_parent frame)(capacity_result_publication selected)).
   exact(eq_rect _ (fun form=>environments_agree_on(original_operand_entry_ids form)(focused_dot_parent frame)(capacity_result_publication selected)) Agree _ (eq_sym OriginalForm)).
 - apply actual_original_focus_derives_output_argument.
 - intros slot Known;apply actual_original_active_slot_has_output_allocation;exact Known.
 - exact Headers.
 - exact Frame.
 - change(collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))(output_original_form _ _ output_source)
   (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
   (focused_dot_parent frame)(output_original_induction _ _ output_source)(output_original_carry _ _ output_source)0(source_entry_before column)=Returned source_samples).
   refine(eq_rect _ (fun form=>collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))form
   (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)(focused_dot_parent frame)
   (output_original_induction _ _ output_source)(output_original_carry _ _ output_source)0(source_entry_before column)=Returned source_samples) _ _ (eq_sym OriginalForm)).
   refine(eq_rect _ (fun induction=>collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))(nested_dot_form _ _ _ _ site)
   (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)(focused_dot_parent frame)
   induction(output_original_carry _ _ output_source)0(source_entry_before column)=Returned source_samples) _ _ (eq_sym OriginalInduction)).
   exact(eq_rect _ (fun carry=>collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))(nested_dot_form _ _ _ _ site)
   (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)(focused_dot_parent frame)
   (nested_dot_induction _ _ _ _ site)carry 0(source_entry_before column)=Returned source_samples) Collected _ (eq_sym OriginalCarry)).
 - change(half_dot_fold_trace(source_contract_index target)(half_dot_suffix(output_original_form _ _ output_source))local_fp32_zero source_samples(focused_dot_value frame)).
   exact(eq_rect _ (fun form=>half_dot_fold_trace(source_contract_index target)(half_dot_suffix form)local_fp32_zero source_samples(focused_dot_value frame)) SourceFold _ (eq_sym OriginalForm)).
 - exact SourceTruncate.
 - exact RawValid.
 - rewrite PublishedLength;exact PA.
 - rewrite PublishedLength;exact FA.
 - rewrite PublishedLength;exact(proj2 Lanes).
 - exact LeaderSlots.
 - exact(proj1 PublicationBindings).
 - exact(proj1(proj2 PublicationBindings)).
 - apply actual_scalar_binding_returns_lookup;exact Lower.
 - rewrite PublishedLength;apply actual_scalar_binding_returns_lookup;exact Upper.
 - apply actual_scalar_binding_returns_lookup;exact Stride.
 - exact Zero.
 - exact One.
 - change(lookup_scalar(capacity_result_publication selected)(output_original_upper _ _ output_source)=Returned(Bits Index(ordinary_source_count focus))).
   refine(eq_rect _ (fun upper=>lookup_scalar(capacity_result_publication selected)upper=Returned(Bits Index(ordinary_source_count focus))) _ _ (eq_sym OriginalUpper)).
   apply actual_scalar_binding_returns_lookup;exact CountBinding.
 - apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;cbn;lia.
 - exact Length.
 - exact CountLimit.
 - intros lane Range;assert(At:nth_error samples lane=Some(nth lane samples[])).
   { apply nth_error_nth';rewrite Length;exact Range. }
   exact(Complete lane(nth lane samples[])At).
 - exact Identity.
 - exact Traces.
 - exact(phase_operational initial Phase).
 - exact(worker_following _ _ _ _ _ _ candidate(worker_entry_checked _ _ _ _ _ _ candidate(tree_entry_worker _ _ _ _ _ _ entry))).
 - intros a b Equal;apply N2Z.inj;exact Equal.
 - exact Roles.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact View.
 - exact(proj1(ordinary_source_view_layout focus)).
 - exact Reach.
 - exact ReleasedSettings.
 - reflexivity.
 - reflexivity.
 - exact BoundContext.
 - reflexivity.
 - exact((worker_numerical_terminal_post (product_cap:=product_cap)) _ _ _ _ _ _ candidate numerical).
 - exact Scope.
 - exact PostModels.
 - exact Tid.
 - exact Lower.
 - exact Batch.
 - exact BatchUpper.
 - exact ColumnBinding.
 - exact ColumnUpper.
 - exact(proj2 SourceRow).
 - exact(proj2 SourceColumn).
 - change(result_ids_disjointb(original_operand_entry_ids(output_original_form _ _ output_source))(runtime_prefix_result_ids(postrelease_prefix _ _ _ _(canonical_dispatch _ _ _ _ _ _ _(phase_candidate_post _ _ _ _ _ _ candidate))))=true).
   exact(eq_rect _ (fun form=>result_ids_disjointb(original_operand_entry_ids form)(runtime_prefix_result_ids(postrelease_prefix _ _ _ _(canonical_dispatch _ _ _ _ _ _ _(phase_candidate_post _ _ _ _ _ _ candidate))))=true)
   ((worker_numerical_guard_readset (product_cap:=product_cap)) _ _ _ _ _ _ candidate numerical) _ (eq_sym OriginalForm)).
 - exact Selected.
 }
 destruct OutputLaw as[raw[Budget Every]];exists raw;split;[exact Budget|].
 intros other_schedule other other_events Other Finished;rewrite SlotIdentity;apply(Every other_schedule other other_events Other Finished).
Qed.
Theorem prepared_tree_compiled_slot_defines_complete_numerical_value {product_cap:half_product_cap}:forall target session bound
 (initialized:compiled_halfdot_initialization target session bound)lanes source
 (entry:(checked_tree_parallel_entry (product_cap:=product_cap)) target session bound initialized lanes source)input invocation slot,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare _ _ _ _(phase_candidate_preparation _ _ _ _ _ _((tree_entry_phase (product_cap:=product_cap)) _ _ _ _ _ _ entry))input=Returned invocation->
 In slot(compiled_nested_context_slots _ _ _ _ bound(session_admission _ session)(initialized_nested_site _ _ _ initialized)input)->

 exists reference source_raw raw budget,
 source_stage_outcome _ _ _ _(SerialSourceStage(session_admission _ session))input reference/\
 evaluate_numerical_recipe(source_context_limit_recipe(SourceDotPolicy DotFP16)(nested_source_context_descriptor(initialized_nested_site _ _ _ initialized)))
 (compiled_nested_context_of _ _ _ _ bound(session_admission _ session)(initialized_nested_site _ _ _ initialized)input slot)=Some budget/\
 floating_slot_value(config_byte_order(source_contract_memory target))reference slot=Some source_raw/\
 floating_budget_equiv Binary16 budget source_raw raw/\
 forall schedule other events,run_trace schedule(prepared_initial invocation)=Returned(other,events)->collective_finished other->
 floating_slot_value(config_byte_order(source_contract_memory target))(collective_memory other)slot=Some raw.
Proof.
 intros target session bound initialized lanes source entry input invocation slot Caller Prepared Member.
 destruct(compiled_nested_context_found_original _ _ _ _ bound(session_admission _ session)(initialized_nested_site _ _ _ initialized)
 (initialized_nested_controls _ _ _ initialized)input slot Caller Member)as[observation[Actual[Address CompiledContext]]].
 destruct Actual as[focus[row[column[Row[Column At]]]]].
 destruct(actual_original_observation_same_frame_numerical_execution _ _ _ _ _ _ _ _
 (initialized_nested_stores _ _ _ initialized)input focus row column observation Row Column At)
 as(local&Binding&frame&source_raw&Upper&Collected&Trace&Indices&Count&Truncate&Value&RawValid&Slot&Resolve&Store&Final).
 destruct((prepared_tree_source_column_defines_complete_numerical_half (product_cap:=product_cap)) target session bound initialized lanes source entry input focus invocation
 row column local frame(nested_observation_samples observation)source_raw Caller Prepared Row Column Binding Collected Trace Truncate RawValid)
 as[raw[Budget Every]].
 exists(ordinary_source_final focus),source_raw,raw,(original_guarded_fp16_budget(nested_observation_samples observation)).
 split;[eapply actual_original_focus_is_complete_serial_outcome;[exact(initialized_nested_stores _ _ _ initialized)|exact Caller]|];split.
 - rewrite CompiledContext;apply original_fp16_recipe_evaluation.
 - split;[rewrite <-Address;exact Final|];split;[exact Budget|].
   intros schedule other events Run Finished;rewrite <-Address,Slot;exact(Every schedule other events Run Finished).
Qed.
