(** A checked readonly phase constructs actual event roles and immutable input
    allocations for every reachable owned state, from the caller contract. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory KernelArguments StaticAttributions PhaseAdmission NormalizedInvocation Interleaving Barrier Trace Progress.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.correspondence Require Import CanonicalPostSyntax.
From Kcert.Analyses.collective Require Import BlockPoolConflicts.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.readonly Require Import ReadonlyInputAllocationTransport.
From Kcert.Analyses.correspondence Require Import ActualInputAllocationFrames.
From Kcert.Analyses.memory Require Import DirectParameterReadFraming.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourceApi.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase OriginalFiniteOwnedEventRoles OwnedBooleanEventSourceFactory.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem readonly_output_prepared_events:forall target session coordinates source
 (phase:checked_readonly_output_phase target session coordinates source)input invocation,
 source_stage_callers _ _ _ _(SerialSourceStage(session_admission _ session))input->
 owned_source_prepare target source(session_selector _ session)(readonly_output_shape coordinates)
   (readonly_phase_preparation _ _ _ _ phase)input=Returned invocation->
 phase_source_certificate(prepared_initial invocation)/\exists output,
 argument_view(input_values input)(readonly_output_position coordinates)=Some output/\
 view_element output=owned_output_storage/\view_space output=GlobalSpace/\view_offset output=0/\
 view_extents output=[readonly_output_storage_extent coordinates]/\view_strides output=[1]/\
 (forall state,reachable_collective(prepared_initial invocation)state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids
   (decoded_function_parameters(owned_preparation_kernel _ _ _ _(readonly_phase_preparation _ _ _ _ phase)))
   (input_values input)(readonly_output_input_scope coordinates))(view_allocation output)(fun block=>Z.of_N block)state event)/\
 (forall state,reachable_collective(prepared_initial invocation)state->
 input_allocations_agree(original_input_allocation_ids
   (decoded_function_parameters(owned_preparation_kernel _ _ _ _(readonly_phase_preparation _ _ _ _ phase)))
   (input_values input)(readonly_output_input_scope coordinates))(listed_memory(input_caller input))(collective_memory state)).
Proof.
 intros target session coordinates source phase input invocation Caller Prepared.
 set(preparation:=readonly_phase_preparation _ _ _ _ phase)in *.
 set(shape:=readonly_output_shape coordinates)in *.
 set(plan:=owned_preparation_candidate _ _ _ _ preparation).
 set(kernel:=owned_preparation_kernel _ _ _ _ preparation).
 assert(Domain:owned_source_callers target source(session_selector _ session)shape(session_schema _ session)preparation input).
 { apply(proj1(owned_source_domain_transport target(session_original _ session)(session_selector _ session)(session_schema _ session)
   (SerialSourceStage(session_admission _ session))source(session_selector _ session)shape preparation
   (readonly_phase_signature _ _ _ _ phase)input));exact Caller. }
 destruct(owned_source_prepared_owned_initial target source(session_selector _ session)shape preparation input invocation Prepared)
   as(Finite&Global&Initialized).
 destruct Domain as(values&entries&Input&Contract&Globals);subst input.
 change(input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd(decoded_function_parameters kernel))
   (session_schema _ session)values entries)in Contract.
 cbn[input_values input_caller]in Finite,Global,Initialized.
 assert(Length:length(decoded_function_parameters kernel)=length values).
 { destruct Contract as[Types Rest];pose proof(Forall2_length Types)as Equal;rewrite length_map in Equal;exact Equal. }
 destruct(attach_arguments_complete _ _ Length)as[arguments Attached].
 unfold initialize_owned_candidate in Initialized.
 destruct(finite_owned_boolean_phase_certificate_and_event_roles(baseline_settings target shape)(decoded_function_attributions kernel)
   (owned_candidate_scratch _ _ _ plan)entries(realize_owned_candidate _ _ _ plan entries Finite Global)
   (baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))(decoded_function_parameters kernel)
   values(session_schema _ session)arguments(readonly_phase_initial_facts _ _ _ _ phase)(readonly_phase_syntax _ _ _ _ phase)
   (readonly_output_extent coordinates)(readonly_phase_entry _ _ _ _ phase)(prepared_initial invocation)(readonly_output_input_scope coordinates)
   (readonly_phase_protocol _ _ _ _ phase)(readonly_output_roles coordinates)(readonly_phase_post _ _ _ _ phase)
   (readonly_output_root coordinates)(readonly_output_row coordinates)(readonly_output_row_setup coordinates)(readonly_output_column coordinates)
   (readonly_output_prefix coordinates)(readonly_output_extra coordinates)(readonly_output_index coordinates)(readonly_output_left coordinates)
   (readonly_output_right coordinates)(readonly_output_pitch coordinates)(readonly_output_position coordinates)(readonly_output_storage_extent coordinates)
   (readonly_phase_writer _ _ _ _ phase)(readonly_phase_events _ _ _ _ phase)Contract Attached Initialized)
   as[Phase[output[OutputBinding[Output[Element[OutputGlobal[Offset[Extents[Strides Roles]]]]]]]]].
 split;[exact Phase|];exists output;split;[exact Output|];split;[exact Element|];split;[exact OutputGlobal|];
 split;[exact Offset|];split;[exact Extents|];split;[exact Strides|];split;[exact Roles|].
 intros state Reach.
 eapply actual_owned_reachable_preserves_original_inputs with(settings:=baseline_settings target shape);
   [exact Contract|exact Globals|exact Initialized|exact Output|
    exact(event_source_separated _ _ _ _ _ _ _ _ _ _ _ _(readonly_phase_events _ _ _ _ phase))|exact Roles|exact Reach].
Qed.

End OutputProfile.
