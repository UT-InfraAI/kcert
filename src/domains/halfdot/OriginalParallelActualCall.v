From Kcert.Domains.halfdot Require Import ParallelPhaseActualCall ParallelPhaseCandidate.
(** The prepared invocation supplies all shared launch and event evidence. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref KernelArguments StaticAttributions
 AttributedInvocation NormalizedInvocation Invocation Interleaving Barrier Trace Progress PhaseAdmission LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import halfdot.HalfDotForm correspondence.OwnedScratchConstruction collective.BlockPoolConflicts correspondence.OriginalInputOutputEvents.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelCandidate OriginalParallelEntryFreshness ActualOriginalOwnedEntry ActualOriginalColumnInputFrames OriginalParallelPreparedEventRoles.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity.
Import ListNotations.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation actual_original_parallel_parameters_are_immutable := (actual_original_parallel_parameters_are_immutable (product_cap:=product_cap)).
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation original_parallel_prepared_phase_and_event_roles := (original_parallel_prepared_phase_and_event_roles (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Section ActualCall.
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
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Variable input:normalized_invocation_input.
Variable focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
 (session_admission _ session)site controls input.
Variable invocation:prepared_invocation.
Record original_parallel_actual_call:Prop:={
 original_call_finite:check_finite_memory(settings_memory settings)(input_caller input)=true;
 original_call_globals:caller_globalsb(input_caller input)=true;
 original_call_contract:input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)
 (session_schema _ session)(input_values input)(input_caller input);
 original_call_attached:attach_arguments parameters(input_values input)=Returned(ordinary_source_arguments focus);
 original_call_initialized:initialize_owned_candidate _ _ _ plan(input_caller input)original_call_finite original_call_globals
 (baseline_barriers(selected_contract target))(input_values input)=Returned(prepared_initial invocation);
 original_call_phase:phase_source_certificate(prepared_initial invocation);
 original_call_full_grid:full_grid shape(collective_owners(collective_threads(prepared_initial invocation)));
 original_call_initial_settings:collective_settings(prepared_initial invocation)=settings;
 original_call_initial_projection:forall id,owned_caller_projection(input_caller input)(collective_memory(prepared_initial invocation))id=listed_memory(input_caller input)id;
 original_call_capabilities:barrier_capabilities_check(baseline_barriers(selected_contract target))=true;
 original_call_roles:forall state,reachable_collective(prepared_initial invocation)state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters(input_values input)(half_dot_prefix(nested_dot_form _ _ _ _ site)))
 (view_allocation(ordinary_source_view focus))(fun block=>Z.of_N block)state event
}.
Theorem prepared_original_parallel_constructs_actual_call:
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->original_parallel_actual_call.
Proof.
 intros Caller Prepared.
 pose proof(@prepared_parallel_phase_constructs_actual_call target session bound initialized lanes source
 (original_parallel_phase_candidate target session bound initialized lanes source candidate) input focus invocation Caller Prepared)as Call.
 destruct Call as[Finite Global Contract Attached Initialized Phase Full Settings Projection Capabilities Roles].
 exact{|original_call_finite:=Finite;original_call_globals:=Global;original_call_contract:=Contract;
 original_call_attached:=Attached;original_call_initialized:=Initialized;original_call_phase:=Phase;
 original_call_full_grid:=Full;original_call_initial_settings:=Settings;original_call_initial_projection:=Projection;
 original_call_capabilities:=Capabilities;original_call_roles:=Roles|}.
Qed.
End ActualCall.

End CapacityProductCap.
