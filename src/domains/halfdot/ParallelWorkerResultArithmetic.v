(** Actual retained publications are indexed by the same original source frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext KernelArguments StaticAttributions NormalizedInvocation Invocation Interleaving Barrier ThreadStep Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus mapping.RectangularLaneOwners readonly.ReadonlyPrefixAdmissionFacts admission.MappedCollectiveAdmission correspondence.CanonicalParallelParentAgreement halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport prefix.PurePrefix.
From Kcert.Domains.halfdot Require Import ActualOriginalColumnStores.
From Kcert.Analyses Require Import correspondence.OriginalInputOutputEvents collective.BlockPoolConflicts correspondence.OwnedScratchConstruction.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelLocalChecks OriginalParallelCandidate OriginalParallelEntryFreshness OriginalParallelNumericalChecks ActualOriginalOwnedEntry OriginalParallelCallerBounds OriginalColumnInitialBaseFrame ActualOriginalColumnInputFrames.
From Kcert.Analyses Require Import boolean.OwnedBooleanInitialContext boolean.OwnedBooleanInitialEnvironment boolean.OwnedBooleanDenseViews boolean.OwnedBooleanEntryFactory.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.RetainedCanonicalCapacity.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic ActualOwnedSourcePublicationArithmetic ParallelPhaseCandidate CheckedParallelWorker CheckedParallelWorkerEntry ActualParallelWorkerEntry.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_local_published_trace := (actual_local_published_trace (product_cap:=product_cap)).
Local Notation actual_ordered_capacity_arithmetic := (actual_ordered_capacity_arithmetic (product_cap:=product_cap)).
Local Notation actual_owned_publication_derives_immutable_input_arithmetic := (actual_owned_publication_derives_immutable_input_arithmetic (product_cap:=product_cap)).
Local Notation actual_payload_binds_immutable_local_arithmetic := (actual_payload_binds_immutable_local_arithmetic (product_cap:=product_cap)).
Local Notation capacity_immutable_local_trace := (capacity_immutable_local_trace (product_cap:=product_cap)).
Local Notation local_parallel_lanes_range := (local_parallel_lanes_range (product_cap:=product_cap)).
Local Notation parallel_local_template_source_protocol := (parallel_local_template_source_protocol (product_cap:=product_cap)).
Section ResultArithmetic.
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
Variable input:normalized_invocation_input.
Variable focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input.
Variable Finite:check_finite_memory(settings_memory settings)(input_caller input)=true.
Variable Global:caller_globalsb(input_caller input)=true.
Let realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global.
Let origin:=owned_boolean_origin(ordinary_source_arguments focus)declarations(realized_owned_instances _ _ _ realization).
Variable capabilities:barrier_capabilities.
Variable initial:barrier_state.
Variable fuel:nat.
Let evidence:=retained_capacity_result_evidence settings declarations(input_caller input)realization
 (decoded_body(decoded_function_region kernel))parameters(session_schema _ session)(ordinary_source_arguments focus)
 (phase_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes(phase_candidate_entry _ _ _ _ _ _ candidate)initial
 (half_dot_prefix(nested_dot_form _ _ _ _ site))checked fuel.
Theorem worker_result_derives_immutable_arithmetic:forall row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column))source_samples result,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 initialize_owned_candidate _ _ _ plan(input_caller input)Finite Global capabilities(input_values input)=Returned initial->
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local->
 collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))(nested_dot_form _ _ _ _ site)
 (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (focused_dot_parent frame)(nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)0(source_entry_before column)=Returned source_samples->
 evidence result->
 source_entry_index(focused_source_row_entry row)=gpu_identity_value(thread_context(collective_thread(capacity_result_original result)))GpuBlockId AxisY->
 source_entry_index column=gpu_identity_value(thread_context(collective_thread(capacity_result_original result)))GpuBlockId AxisX->
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters(input_values input)(half_dot_prefix(nested_dot_form _ _ _ _ site)))
 (view_allocation(ordinary_source_view focus))(fun block=>Z.of_N block)current event)->
 exists samples,capacity_immutable_local_trace(source_contract_index target)(Z.to_nat lanes)(Z.to_nat(ordinary_source_count focus))source_samples result samples.
Proof.
 intros row column local frame source_samples result Caller Initialized Row Column Binding Collected Evidence RowCoordinate ColumnCoordinate Roles.
 destruct Evidence as(Reach&OriginalAt&CurrentAt&History&SetupModels&Payload&Published&PublicationModels&SetupFrame&PublicationBindings&Raw&Boolean&Ledger).
 assert(Signature:parameters=decoded_function_parameters(nested_source_kernel _ _ _ _ site))
 by exact(worker_parameters_are_immutable _ _ _ _ _ _ phase).
 assert(Contract:input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)
 (session_schema _ session)(input_values input)(input_caller input)).
 { destruct Caller as(values&entries&Same&Contract&Globals);subst input.
   rewrite Signature.
   rewrite <-(admitted_nested_selected_kernel _ _ _ _ bound(session_admission _ session)site);exact Contract. }
 assert(Attached:attach_arguments parameters(input_values input)=Returned(ordinary_source_arguments focus)).
 { rewrite Signature.
   exact(ordinary_source_attached focus). }
 assert(Owned:initialize_owned_invocation _ _ _ realization capabilities(decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned initial)
 by exact Initialized.
 assert(Member:In(capacity_result_original result)(collective_threads initial))by(eapply nth_error_In;exact OriginalAt).
 destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned Member)
 as(participant&Thread&Owner&Bound&Attributions).
 set(physical:=thread_context(collective_thread(capacity_result_original result))).
 assert(Physical:physical=participant_context participant).
 { unfold physical;rewrite Thread;reflexivity. }
 assert(Seed:capacity_result_original result=start_collective(start_thread{|seed_context:=physical;
 seed_body:=decoded_body(decoded_function_region kernel);seed_environment:=origin physical|})).
 { assert(Origin:origin(participant_context participant)=participant_environment participant)
   by(apply actual_owned_boolean_origin;exact Attributions).
   rewrite Physical,Origin;exact Thread. }
 assert(InitialMember:In(start_collective(start_thread{|seed_context:=physical;
 seed_body:=decoded_body(decoded_function_region kernel);seed_environment:=origin physical|}))(collective_threads initial)).
 { rewrite <-Seed;exact Member. }
 destruct(nested_reached_coordinate_ranges _ _ _ _ _ _ _ _ _ focus row column Row Column)as[SourceRow SourceColumn].
 assert(ColumnRange:0<=gpu_identity_value physical GpuBlockId AxisX<ordinary_source_columns focus).
 { unfold physical;rewrite <-ColumnCoordinate;exact SourceColumn. }
 assert(Offset:output_offset(original_reached_column_slot focus row column)=
 2*(gpu_identity_value physical GpuBlockId AxisY*ordinary_source_columns focus+gpu_identity_value physical GpuBlockId AxisX)).
 { unfold original_reached_column_slot,rectangular_source_slot;cbn[output_offset floating_bytes fst snd];
   unfold physical;rewrite <-RowCoordinate,<-ColumnCoordinate;lia. }
 destruct(worker_setup_derives_source_entry_facts _ _ _ _ _ _ phase entry input focus row column local frame
 Finite Global capabilities initial physical(origin physical)(capacity_result_setup result)(collective_memory(capacity_result_before result))
 Caller Row Column Binding ColumnRange Offset Initialized InitialMember History)as[Models[Agree[Count Parameters]]].
 destruct(worker_initial_member_has_checked_block_coordinates _ _ _ _ _ _ phase input focus Finite Global capabilities
 initial physical(origin physical)Initialized InitialMember)as[Context[RowRange StaticColumnRange]].
 destruct(check_bound_launch_context_sound _ _ _ Bound)as[Shape Valid].
 rewrite <-Physical in Shape.
 assert(Block:dim_x(launch_block(context_launch physical))=Z.of_nat(Z.to_nat lanes)).
 { rewrite Shape;unfold shape,original_parallel_shape;cbn;rewrite Z2Nat.id;
   [reflexivity|pose proof(local_parallel_lanes_range _ _ _ _ _ _ _ _(worker_local _ _ _ _ _ _ phase worker));lia]. }
 assert(Y:dim_y(launch_block(context_launch physical))=1)by(rewrite Shape;reflexivity).
 assert(Z:dim_z(launch_block(context_launch physical))=1)by(rewrite Shape;reflexivity).
 destruct(actual_original_caller_count_within_static_parallel_limit _ _ _ initialized input focus Caller)as[CountRange CountBound].
 assert(NatCount:Z.of_nat(Z.to_nat(ordinary_source_count focus))<=original_parallel_count _ _ _ initialized).
 { pose proof(Z2Nat.id(ordinary_source_count focus)(proj1 CountRange))as Converted;
   pose proof CountBound as Limit;change(ordinary_source_count focus<=original_parallel_count _ _ _ initialized)in Limit.
   change(Z.of_nat(Z.to_nat(ordinary_source_count focus))<=original_parallel_count _ _ _ initialized);lia. }
 destruct(actual_original_column_has_initial_operand_base_frame _ _ _ _ _ _ _ _
 (initialized_nested_stores _ _ _ initialized)input focus row column Row Column)as[Headers Frame].
 assert(Carry:half_dot_carry(half_dot_suffix(nested_dot_form _ _ _ _ site))=nested_dot_carry _ _ _ _ site).
 { exact(proj1(proj2(proj2(describe_half_dot_body_checked _ _ _(nested_dot_described _ _ _ _ site))))). }
 assert(CanonicalCollected:collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))
 (nested_dot_form _ _ _ _ site)(focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)
 (admitted_nested_source_context target)(focused_dot_parent frame)(nested_dot_induction _ _ _ _ site)
 (half_dot_carry(half_dot_suffix(nested_dot_form _ _ _ _ site)))0(source_entry_before column)=Returned source_samples).
 { rewrite Carry;exact Collected. }
 destruct(actual_owned_publication_derives_immutable_input_arithmetic
 (source_contract_index target)(source_contract_memory target)(map snd parameters)(session_schema _ session)
 (input_values input)(input_caller input)parameters
 (parallel_chain_next_facts _ _ _ _ _ _ _ _ _(worker_parent _ _ _ _ _ _ phase worker))
 (nested_dot_induction _ _ _ _ site)(original_parallel_count _ _ _ initialized)(nested_dot_form _ _ _ _ site)(parallel_guard_ids syntax)
 (admitted_source_output_position _ _ _ _ _ _ _ controls)(worker_operands _ _ _ _ _ _ phase worker)
 syntax(nested_dot_upper _ _ _ _ site)(parallel_local_template_source_protocol _ _ _ _ site syntax _ lanes(worker_local _ _ _ _ _ _ phase worker))
 (settings_limits settings)physical(origin physical)(capacity_result_setup result)(focused_dot_parent frame)
 (source_entry_before column)(collective_memory(capacity_result_before result))(admitted_nested_source_context target)
 (focused_dot_fuel frame)source_samples(Z.to_nat(ordinary_source_count focus))fuel
 (boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _(phase_candidate_entry _ _ _ _ _ _ candidate))(realized_owned_instances _ _ _ realization)(context_block(physical_access_context physical)))
 (boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _(phase_candidate_entry _ _ _ _ _ _ candidate))(realized_owned_instances _ _ _ realization)(context_block(physical_access_context physical)))
 (ordinary_source_view focus)(admitted_nested_active_slots focus)(Z.to_nat lanes)
 Contract Parameters
 (actual_region_context_checked _ _ _ _ _ _ _ _ _ _ _(ordinary_source_complete focus))Context Block Y Z History Count Models NatCount
 CanonicalCollected Agree(actual_original_focus_derives_output_argument _ _ _ _ _ _ _ _ _ focus)
 ltac:(intros slot Slot;apply actual_original_active_slot_has_output_allocation;exact Slot)Headers Frame Published
 settings declarations realization capabilities(decoded_body(decoded_function_region kernel))initial(capacity_result_before result)(fun block=>Z.of_N block)
 eq_refl eq_refl eq_refl Global Owned Reach eq_refl Roles)
 as(samples&raw&flag&local_env&waiting&final&Positive&Lane&Trace&Complete&Identity&Partition&BoundLocal&RawValid&Run&PartialWord&FlagWord&FlagBinding&ActualPayload).
 exists samples;unfold capacity_immutable_local_trace;split.
 - eapply actual_payload_binds_immutable_local_arithmetic;[exact Trace|exact ActualPayload|exact Payload].
 - split.
   + unfold capacity_result_owner;rewrite <-N_nat_Z,Nat2Z.id in Complete;exact Complete.
   + split;[exact Identity|]. unfold capacity_result_owner;rewrite <-N_nat_Z,Nat2Z.id in Partition;exact Partition.
Qed.
Theorem worker_lane_order_derives_block_arithmetic:forall row column local
 (frame:focused_half_dot_execution(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (nested_dot_prefix _ _ _ _ site)(nested_dot_lower _ _ _ _ site)(nested_dot_upper _ _ _ _ site)(nested_dot_step _ _ _ _ site)
 (nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)(nested_dot_seed _ _ _ _ site)(nested_dot_result _ _ _ _ site)
 (nested_dot_body _ _ _ _ site)(nested_dot_form _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_postfix _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)(focused_source_column_fuel row)local
 (source_entry_before column)(source_entry_after column))source_samples results block ordered,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 initialize_owned_candidate _ _ _ plan(input_caller input)Finite Global capabilities(input_values input)=Returned initial->
 In row(ordinary_source_foci focus)->In column(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[rectangular_column_induction(rectangular_row(admitted_nested_description site))]
 [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column))]=Returned local->
 collect_original_half_dot_operand_prefixes(Z.to_nat(ordinary_source_count focus))(nested_dot_form _ _ _ _ site)
 (focused_dot_fuel frame)(source_contract_index target)(source_contract_memory target)(admitted_nested_source_context target)
 (focused_dot_parent frame)(nested_dot_induction _ _ _ _ site)(nested_dot_carry _ _ _ _ site)0(source_entry_before column)=Returned source_samples->
 Forall evidence results->capacity_lane_order results block(Z.to_nat lanes)ordered->
 block=Z.to_N(source_entry_index(focused_source_row_entry row)*original_parallel_columns _ _ _ initialized+source_entry_index column)->
 (forall current,reachable_collective initial current->forall selected next events event,
 traced_action(AdvanceThread selected)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters(input_values input)(half_dot_prefix(nested_dot_form _ _ _ _ site)))
 (view_allocation(ordinary_source_view focus))(fun block=>Z.of_N block)current event)->
 exists samples,length samples=Z.to_nat lanes /\
 Forall2((Kcert.Analyses.numerics.ActualLeaderCoupling.actual_local_published_trace (product_cap:=product_cap))(source_contract_index target))samples(map capacity_result_published ordered) /\
 (forall lane bucket,nth_error samples lane=Some bucket->Kcert.Analyses.halfdot.ActualLaneIndices.actual_lane_complete_indices(Z.to_nat lanes)(Z.to_nat(ordinary_source_count focus))lane bucket) /\
 Forall(Kcert.Analyses.halfdot.ActualHalfProductPartition.source_half_operand_identity(Kcert.Analyses.halfdot.OriginalOperandLookup.original_operand_lookup source_samples))samples /\
 map(map Kcert.Analyses.halfdot.ActualHalfProductPartition.actual_half_operand_pair)samples=
 Kcert.Analyses.base.StridedReductionPartition.strided_reduction_terms(Z.to_nat lanes)
 (Kcert.Analyses.halfdot.ImmutablePartitionCorrespondence.immutable_source_values(Kcert.Analyses.halfdot.OriginalOperandLookup.original_operand_lookup source_samples)(Z.to_nat(ordinary_source_count focus))).
Proof.
 intros row column local frame source_samples results block ordered Caller Initialized Row Column Binding Collected Evidence Order Block Roles.
 assert(Signature:parameters=decoded_function_parameters(nested_source_kernel _ _ _ _ site))
 by exact(worker_parameters_are_immutable _ _ _ _ _ _ phase).
 assert(Attached:attach_arguments parameters(input_values input)=Returned(ordinary_source_arguments focus)).
 { rewrite Signature;exact(ordinary_source_attached focus). }
 assert(Owned:initialize_owned_invocation _ _ _ realization capabilities(decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned initial)
 by exact Initialized.
 destruct(actual_original_caller_rectangle_within_static_parallel_shape _ _ _ initialized input focus Caller)as[Rows Columns].
 destruct(nested_reached_coordinate_ranges _ _ _ _ _ _ _ _ _ focus row column Row Column)as[SourceRow SourceColumn].
 eapply actual_ordered_capacity_arithmetic.
 - apply Nat2Z.inj_lt;cbn;rewrite Z2Nat.id;pose proof(local_parallel_lanes_range _ _ _ _ _ _ _ _(worker_local _ _ _ _ _ _ phase worker));lia.
 - exact Order.
 - intros result Result.
   apply In_nth_error in Result as[index At].
   destruct(actual_paired_nth_right _ _ _ _ _ _ _ Order At)as[lane[LaneAt[Member Owner]]].
   pose proof(proj1(Forall_forall _ _)Evidence result Member)as Retained.
   assert(OriginalAt:nth_error(collective_threads initial)(capacity_result_index result)=Some(capacity_result_original result))
   by exact(proj1(proj2 Retained)).
   destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned(nth_error_In _ _ OriginalAt))
   as(participant&Thread&ParticipantOwner&Bound&Attributions).
   assert(Physical:thread_context(collective_thread(capacity_result_original result))=participant_context participant)by(rewrite Thread;reflexivity).
   assert(ActualBlock:context_block(physical_access_context(participant_context participant))=block).
   { unfold capacity_result_owner in Owner;rewrite Physical in Owner;apply(f_equal context_block)in Owner;exact Owner. }
   rewrite Block in ActualBlock.
   assert(StaticRow:0<=source_entry_index(focused_source_row_entry row)<original_parallel_rows _ _ _ initialized).
   { split;[exact(proj1 SourceRow)|eapply Z.lt_le_trans;[exact(proj2 SourceRow)|exact(proj2 Rows)]]. }
   assert(StaticColumn:0<=source_entry_index column<original_parallel_columns _ _ _ initialized).
   { split;[exact(proj1 SourceColumn)|eapply Z.lt_le_trans;[exact(proj2 SourceColumn)|exact(proj2 Columns)]]. }
   destruct(checked_rectangular_block_owner_has_source_coordinates(settings_limits settings)
   (original_parallel_columns _ _ _ initialized)(original_parallel_rows _ _ _ initialized)lanes(participant_context participant)
   (source_entry_index(focused_source_row_entry row))(source_entry_index column)Bound StaticRow StaticColumn ActualBlock)
   as[RowCoordinate ColumnCoordinate].
   eapply worker_result_derives_immutable_arithmetic;
   [exact Caller|exact Initialized|exact Row|exact Column|exact Binding|exact Collected|exact Retained|
   rewrite Physical;symmetry;exact RowCoordinate|rewrite Physical;symmetry;exact ColumnCoordinate|exact Roles].
Qed.
End ResultArithmetic.

End CapacityProductCap.
