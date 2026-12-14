(** Actual retained publications are indexed by the same original source frame. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext KernelArguments StaticAttributions NormalizedInvocation Invocation Interleaving Barrier ThreadStep Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm halfdot.SerialOutputFoldSourceFocus mapping.RectangularLaneOwners admission.MappedCollectiveAdmission correspondence.CanonicalParallelParentAgreement halfdot.FP32LocalTrace.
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
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic ActualOwnedSourcePublicationArithmetic ParallelPhaseCandidate CheckedParallelWorkerEntry ParallelWorkerResultArithmetic.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
From Kcert.Analyses.numerics Require Import ActualLeaderCoupling.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_local_published_trace := (actual_local_published_trace (product_cap:=product_cap)).
Local Notation actual_ordered_capacity_arithmetic := (actual_ordered_capacity_arithmetic (product_cap:=product_cap)).
Local Notation actual_original_based_owned_setup_derives_source_entry_facts := (actual_original_based_owned_setup_derives_source_entry_facts (product_cap:=product_cap)).
Local Notation actual_original_parallel_parameters_are_immutable := (actual_original_parallel_parameters_are_immutable (product_cap:=product_cap)).
Local Notation actual_owned_initial_member_has_checked_block_coordinates := (actual_owned_initial_member_has_checked_block_coordinates (product_cap:=product_cap)).
Local Notation actual_owned_publication_derives_immutable_input_arithmetic := (actual_owned_publication_derives_immutable_input_arithmetic (product_cap:=product_cap)).
Local Notation actual_payload_binds_immutable_local_arithmetic := (actual_payload_binds_immutable_local_arithmetic (product_cap:=product_cap)).
Local Notation capacity_immutable_local_trace := (capacity_immutable_local_trace (product_cap:=product_cap)).
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation local_parallel_lanes_range := (local_parallel_lanes_range (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation parallel_candidate_entry := (parallel_candidate_entry (product_cap:=product_cap)).
Local Notation parallel_candidate_initial_facts := (parallel_candidate_initial_facts (product_cap:=product_cap)).
Local Notation parallel_candidate_local := (parallel_candidate_local (product_cap:=product_cap)).
Local Notation parallel_candidate_operands := (parallel_candidate_operands (product_cap:=product_cap)).
Local Notation parallel_candidate_parent := (parallel_candidate_parent (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation parallel_candidate_protocol := (parallel_candidate_protocol (product_cap:=product_cap)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=product_cap)).
Local Notation parallel_local_template_source_protocol := (parallel_local_template_source_protocol (product_cap:=product_cap)).
Section ResultArithmetic.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable entry:checked_original_parallel_entry target session bound initialized lanes source.
Let candidate:=original_entry_candidate _ _ _ _ _ _ entry.
Let preparation:=parallel_candidate_preparation _ _ _ _ _ _ candidate.
Let shape:=original_parallel_shape target session bound initialized lanes.
Let settings:=baseline_settings target shape.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let site:=initialized_nested_site _ _ _ initialized.
Let controls:=initialized_nested_controls _ _ _ initialized.
Let syntax:=parallel_candidate_syntax _ _ _ _ _ _ candidate.
Let checked:=parallel_candidate_protocol _ _ _ _ _ _ candidate.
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
 (parallel_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes(parallel_candidate_entry _ _ _ _ _ _ candidate)initial
 (half_dot_prefix(nested_dot_form _ _ _ _ site))checked fuel.
Theorem actual_original_parallel_result_derives_immutable_arithmetic:forall row column local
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
 exact (@worker_result_derives_immutable_arithmetic product_cap target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) (original_parallel_worker_entry target session bound initialized lanes source entry) input focus Finite Global capabilities initial fuel).
Qed.
Theorem actual_original_parallel_lane_order_derives_block_arithmetic:forall row column local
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
 exact (@worker_lane_order_derives_block_arithmetic product_cap target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) (original_parallel_worker_entry target session bound initialized lanes source entry) input focus Finite Global capabilities initial fuel).
Qed.
End ResultArithmetic.

End CapacityProductCap.
