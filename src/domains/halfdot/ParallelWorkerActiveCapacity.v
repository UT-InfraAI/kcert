From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate CheckedParallelWorker CheckedParallelWorkerEntry ParallelPhaseActualCall ParallelWorkerResultArithmetic.
(** Each reached source column selects and constructs an actual active block. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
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
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_local_published_trace := (actual_local_published_trace (product_cap:=product_cap)).
Local Notation local_parallel_lanes_range := (local_parallel_lanes_range (product_cap:=product_cap)).
Section ActiveCapacity.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable phase:checked_parallel_phase_candidate target session bound initialized lanes source.
Variable entry:checked_parallel_worker_entry(product_cap:=product_cap)target session bound initialized lanes source phase.
Let candidate:=phase.
Let worker:=worker_entry_checked _ _ _ _ _ _ phase entry.
Let preparation:=phase_candidate_preparation _ _ _ _ _ _ candidate.
Let shape:=original_parallel_shape target session bound initialized lanes.
Let settings:=baseline_settings target shape.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let site:=initialized_nested_site _ _ _ initialized.
Let controls:=initialized_nested_controls _ _ _ initialized.
Let syntax:=phase_candidate_syntax _ _ _ _ _ _ candidate.
Let checked:=phase_candidate_protocol _ _ _ _ _ _ candidate.
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Let fuel:=N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked).
Variable input:normalized_invocation_input.
Variable focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input.
Variable invocation:prepared_invocation.
Let initial:=prepared_initial invocation.
Theorem prepared_worker_source_column_active_capacity:forall row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column))source_samples,
 serial_source_contract _ _ _ _(session_admission _ session)input->owned_source_prepare _ _ _ _ preparation input=Returned invocation->
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local->
 collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))(nested_dot_form _ _ _ _ site)
 (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (focused_dot_parent frame)(nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)0(source_entry_before column)=Returned source_samples->
 exists(Finite:check_finite_memory(settings_memory settings)(input_caller input)=true)(Global:caller_globalsb(input_caller input)=true),
 let realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global in
 let owner:={|context_block:=Z.to_N(source_entry_index(focused_source_row_entry row)*original_parallel_columns _ _ _ initialized+source_entry_index column);context_thread:=0|}in
 exists schedule waiting events results selected released publication ordered samples,
 initialize_owned_candidate _ _ _ plan(input_caller input)Finite Global(baseline_barriers(selected_contract target))(input_values input)=Returned initial /\
 run_trace schedule initial=Returned(waiting,events) /\map capacity_result_index results=seq 0(length(collective_threads initial)) /\
 Forall(retained_capacity_result_evidence settings declarations(input_caller input)realization(decoded_body(decoded_function_region kernel))
 parameters(session_schema _ session)(ordinary_source_arguments focus)(phase_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes
 (phase_candidate_entry _ _ _ _ _ _ candidate)initial(half_dot_prefix(nested_dot_form _ _ _ _ site))checked fuel)results /\
 retained_capacity_ready settings(baseline_barriers(selected_contract target))initial[]
 (flat_map(retained_capacity_result_claims settings declarations(input_caller input)realization parameters(session_schema _ session)
 (phase_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes(phase_candidate_entry _ _ _ _ _ _ candidate))results)waiting /\
 In selected results /\capacity_result_owner selected=owner /\
 traced_action(ReleaseBlock(capacity_result_index selected))waiting=Returned(released,[PublicationEvent publication]) /\
 reachable_collective initial released /\collective_memory released=collective_memory waiting /\
 nth_error(collective_threads released)(capacity_result_index selected)=Some(nonwaiting_thread
 (thread_context(collective_thread(capacity_result_original selected)))1(ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication selected)FinishThread)) /\
 exact_waiting_word_pool(settings_memory settings)(flat_map(retained_capacity_result_claims settings declarations(input_caller input)realization
 parameters(session_schema _ session)(phase_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes(phase_candidate_entry _ _ _ _ _ _ candidate))results)released /\
 capacity_lane_order results(context_block owner)(Z.to_nat lanes)ordered /\length samples=Z.to_nat lanes /\
 Forall2(actual_local_published_trace(source_contract_index target))samples(map capacity_result_published ordered) /\
 (forall lane bucket,nth_error samples lane=Some bucket->actual_lane_complete_indices(Z.to_nat lanes)(Z.to_nat(ordinary_source_count focus))lane bucket) /\
 Forall(source_half_operand_identity(original_operand_lookup source_samples))samples /\
 map(map actual_half_operand_pair)samples=strided_reduction_terms(Z.to_nat lanes)(immutable_source_values(original_operand_lookup source_samples)(Z.to_nat(ordinary_source_count focus))).
Proof.
 intros row column local frame source_samples Caller Prepared Row Column Binding Collected.
 destruct(prepared_parallel_phase_constructs_actual_call _ _ _ _ _ _ phase input focus invocation Caller Prepared)
 as[Finite Global Contract Attached Initialized Phase Grid Settings Projection Capabilities Roles].
 set(realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global).
 assert(Owned:initialize_owned_invocation _ _ _ realization(baseline_barriers(selected_contract target))
 (decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned initial)by exact Initialized.
 destruct(actual_owned_capacity_initial_metadata _ _ _ _ _ _ _ _ _ Owned)as[Valid InitialMetadata].
 destruct(actual_original_caller_rectangle_within_static_parallel_shape _ _ _ initialized input focus Caller)as[Rows Columns].
 destruct(nested_reached_coordinate_ranges _ _ _ _ _ _ _ _ _ focus row column Row Column)as[SourceRow SourceColumn].
 assert(StaticRow:0<=source_entry_index(focused_source_row_entry row)<original_parallel_rows _ _ _ initialized).
 { split;[exact(proj1 SourceRow)|eapply Z.lt_le_trans;[exact(proj2 SourceRow)|exact(proj2 Rows)]]. }
 assert(StaticColumn:0<=source_entry_index column<original_parallel_columns _ _ _ initialized).
 { split;[exact(proj1 SourceColumn)|eapply Z.lt_le_trans;[exact(proj2 SourceColumn)|exact(proj2 Columns)]]. }
 assert(Lanes:0<lanes<scalar_half(source_contract_index target)Index)
 by exact(local_parallel_lanes_range _ _ _ _ _ _ _ _(worker_local _ _ _ _ _ _ phase worker)).
 set(owner:={|context_block:=Z.to_N(source_entry_index(focused_source_row_entry row)*original_parallel_columns _ _ _ initialized+source_entry_index column);context_thread:=0|}).
 assert(Owner:In owner(collective_owners(collective_threads initial))).
 { eapply complete_rectangle_has_active_lane_zero_owner;[exact Grid|exact(proj1 Lanes)|exact StaticRow|exact StaticColumn]. }
 destruct(actual_owned_retained_capacity_releases_selected_owner settings declarations(owned_candidate_scratch _ _ _ plan)
 (input_caller input)realization(baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))parameters(input_values input)
 (session_schema _ session)(ordinary_source_arguments focus)(phase_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes
 (phase_candidate_entry _ _ _ _ _ _ candidate)initial(half_dot_prefix(nested_dot_form _ _ _ _ site))checked
 (original_input_allocation_ids parameters(input_values input)(half_dot_prefix(nested_dot_form _ _ _ _ site)))
 (view_allocation(ordinary_source_view focus))(fun block=>Z.of_N block)fuel Contract Attached Owned Capabilities ltac:(reflexivity)Roles owner Owner)
 as(schedule&waiting&events&results&selected&released&publication&Run&Indices&Evidence&Ready&Member&SelectedOwner&Release&Reach&Memory&Selected&Claims).
 assert(Originals:forall result,In result results->nth_error(collective_threads initial)(capacity_result_index result)=Some(capacity_result_original result)).
 { intros result Known;exact(proj1(proj2(proj1(Forall_forall _ _)Evidence result Known))). }
 assert(Coverage:forall index,(index<length(collective_threads initial))%nat->In index(map capacity_result_index results)).
 { intros index Range;rewrite Indices;apply in_seq;lia. }
 assert(Block:In(context_block owner)(map context_block(collective_owners(collective_threads initial))))by(apply in_map;exact Owner).
 assert(Extent:Z.of_nat(Z.to_nat lanes)=dimensions_volume(launch_block(settings_shape(collective_settings initial)))).
 { change(Z.of_nat(Z.to_nat lanes)=dimensions_volume(launch_block(settings_shape(collective_settings(prepared_initial invocation))))).
   rewrite Settings;change(Z.of_nat(Z.to_nat lanes)=lanes*1*1);rewrite Z2Nat.id by lia;ring. }
 destruct(actual_covered_capacity_has_lane_order _ _ _(Z.to_nat lanes)Valid Extent Block Coverage Originals)as[ordered[Order OrderedLength]].
 destruct(worker_lane_order_derives_block_arithmetic _ _ _ _ _ _ phase entry input focus Finite Global
 (baseline_barriers(selected_contract target))initial fuel row column local frame source_samples results(context_block owner)ordered
 Caller Initialized Row Column Binding Collected Evidence Order eq_refl Roles)
 as(samples&Length&Traces&Complete&Identity&Partition).
 exists Finite,Global;cbn zeta;exists schedule,waiting,events,results,selected,released,publication,ordered,samples.
 split;[exact Initialized|];split;[exact Run|];split;[exact Indices|];split;[exact Evidence|];split;[exact Ready|];
 split;[exact Member|];split;[exact SelectedOwner|];split;[exact Release|];split;[exact Reach|];split;[exact Memory|];
 split;[exact Selected|];split;[exact Claims|];split;[exact Order|];split;[exact Length|];split;[exact Traces|];split;[exact Complete|];split;assumption.
Qed.
End ActiveCapacity.

End CapacityProductCap.
