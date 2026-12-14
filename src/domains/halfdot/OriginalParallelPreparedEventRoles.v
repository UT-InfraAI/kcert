From Kcert.Domains.halfdot Require Import ParallelPhasePreparedEvents ParallelPhaseCandidate CheckedParallelWorkerEntry.
(** The finite candidate package constructs the actual owned phase producer.
    The caller supplies the original buffers and values under the same schema. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref KernelArguments StaticAttributions PhaseAdmission NormalizedInvocation Interleaving Barrier Trace Progress.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import halfdot.HalfDotForm correspondence.CanonicalPostSyntax collective.BlockPoolConflicts correspondence.OriginalInputOutputEvents.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourceApi.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization NestedHalfDotSourceAdmission NestedHalfDotSourceFocus.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Domains.halfdot Require Import OwnedBooleanPhaseFactory.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate.
Import ListNotations.
From Kcert.Domains.halfdot Require Import OriginalFiniteOwnedEventRoles.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation checked_original_parallel_candidate := (checked_original_parallel_candidate (product_cap:=product_cap)).
Local Notation parallel_candidate_entry := (parallel_candidate_entry (product_cap:=product_cap)).
Local Notation parallel_candidate_events := (parallel_candidate_events (product_cap:=product_cap)).
Local Notation parallel_candidate_index := (parallel_candidate_index (product_cap:=product_cap)).
Local Notation parallel_candidate_initial_facts := (parallel_candidate_initial_facts (product_cap:=product_cap)).
Local Notation parallel_candidate_left := (parallel_candidate_left (product_cap:=product_cap)).
Local Notation parallel_candidate_post := (parallel_candidate_post (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation parallel_candidate_protocol := (parallel_candidate_protocol (product_cap:=product_cap)).
Local Notation parallel_candidate_right := (parallel_candidate_right (product_cap:=product_cap)).
Local Notation parallel_candidate_signature := (parallel_candidate_signature (product_cap:=product_cap)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=product_cap)).
Local Notation parallel_candidate_writer := (parallel_candidate_writer (product_cap:=product_cap)).
Theorem original_parallel_prepared_phase_and_event_roles:forall target session bound
 (initialized:compiled_halfdot_initialization target session bound)lanes source
 (candidate:checked_original_parallel_candidate target session bound initialized lanes source)input invocation,
 source_stage_callers _ _ _ _(SerialSourceStage(session_admission _ session))input->
 owned_source_prepare target source(session_selector _ session)(original_parallel_shape target session bound initialized lanes)
 (parallel_candidate_preparation _ _ _ _ _ _ candidate)input=Returned invocation->
 phase_source_certificate(prepared_initial invocation)/\exists output,
 argument_view(input_values input)(admitted_source_output_position _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized))=Some output/\
 view_element output=Store16/\view_space output=GlobalSpace/\view_offset output=0/\
 view_extents output=[admitted_source_output_extent _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized)]/\view_strides output=[1]/\
 forall state,reachable_collective(prepared_initial invocation)state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _(parallel_candidate_preparation _ _ _ _ _ _ candidate)))
 (input_values input)(half_dot_prefix(nested_dot_form _ _ _ _(initialized_nested_site _ _ _ initialized))))
 (view_allocation output)(fun block=>Z.of_N block)state event.
Proof.
 intros target session bound initialized lanes source candidate input invocation Caller Prepared.
 exact (@parallel_phase_prepared_events target session bound initialized lanes source (original_parallel_phase_candidate target session bound initialized lanes source candidate) input invocation Caller Prepared).
Qed.

End CapacityProductCap.
