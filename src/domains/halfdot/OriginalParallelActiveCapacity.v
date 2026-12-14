From Kcert.Domains.halfdot Require Import ParallelWorkerActiveCapacity ParallelPhaseCandidate CheckedParallelWorkerEntry.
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
Local Notation actual_original_parallel_lane_order_derives_block_arithmetic := (actual_original_parallel_lane_order_derives_block_arithmetic (product_cap:=product_cap)).
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation local_parallel_lanes_range := (local_parallel_lanes_range (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation parallel_candidate_entry := (parallel_candidate_entry (product_cap:=product_cap)).
Local Notation parallel_candidate_initial_facts := (parallel_candidate_initial_facts (product_cap:=product_cap)).
Local Notation parallel_candidate_local := (parallel_candidate_local (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation parallel_candidate_protocol := (parallel_candidate_protocol (product_cap:=product_cap)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=product_cap)).
Local Notation prepared_original_parallel_constructs_actual_call := (prepared_original_parallel_constructs_actual_call (product_cap:=product_cap)).
Section ActiveCapacity.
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
Let fuel:=N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked).
Variable input:normalized_invocation_input.
Variable focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input.
Variable invocation:prepared_invocation.
Let initial:=prepared_initial invocation.
Theorem prepared_original_source_column_constructs_active_capacity:forall row column local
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
 parameters(session_schema _ session)(ordinary_source_arguments focus)(parallel_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes
 (parallel_candidate_entry _ _ _ _ _ _ candidate)initial(half_dot_prefix(nested_dot_form _ _ _ _ site))checked fuel)results /\
 retained_capacity_ready settings(baseline_barriers(selected_contract target))initial[]
 (flat_map(retained_capacity_result_claims settings declarations(input_caller input)realization parameters(session_schema _ session)
 (parallel_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes(parallel_candidate_entry _ _ _ _ _ _ candidate))results)waiting /\
 In selected results /\capacity_result_owner selected=owner /\
 traced_action(ReleaseBlock(capacity_result_index selected))waiting=Returned(released,[PublicationEvent publication]) /\
 reachable_collective initial released /\collective_memory released=collective_memory waiting /\
 nth_error(collective_threads released)(capacity_result_index selected)=Some(nonwaiting_thread
 (thread_context(collective_thread(capacity_result_original selected)))1(ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication selected)FinishThread)) /\
 exact_waiting_word_pool(settings_memory settings)(flat_map(retained_capacity_result_claims settings declarations(input_caller input)realization
 parameters(session_schema _ session)(parallel_candidate_initial_facts _ _ _ _ _ _ candidate)syntax lanes(parallel_candidate_entry _ _ _ _ _ _ candidate))results)released /\
 capacity_lane_order results(context_block owner)(Z.to_nat lanes)ordered /\length samples=Z.to_nat lanes /\
 Forall2(actual_local_published_trace(source_contract_index target))samples(map capacity_result_published ordered) /\
 (forall lane bucket,nth_error samples lane=Some bucket->actual_lane_complete_indices(Z.to_nat lanes)(Z.to_nat(ordinary_source_count focus))lane bucket) /\
 Forall(source_half_operand_identity(original_operand_lookup source_samples))samples /\
 map(map actual_half_operand_pair)samples=strided_reduction_terms(Z.to_nat lanes)(immutable_source_values(original_operand_lookup source_samples)(Z.to_nat(ordinary_source_count focus))).
Proof.
 exact (@prepared_worker_source_column_active_capacity product_cap target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) (original_parallel_worker_entry target session bound initialized lanes source entry) input focus invocation).
Qed.
End ActiveCapacity.

End CapacityProductCap.
