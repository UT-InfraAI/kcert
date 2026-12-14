From Kcert.Domains.halfdot Require Import ParallelPhaseCandidate ActualParallelWorkerEntry.
From Kcert.Domains.halfdot Require Import ParallelPhasePreparedEvents.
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
Section ActualCall.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable phase:checked_parallel_phase_candidate target session bound initialized lanes source.
Let candidate:=phase.
Let preparation:=phase_candidate_preparation _ _ _ _ _ _ candidate.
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
Record parallel_phase_actual_call:Prop:={
 phase_call_finite:check_finite_memory(settings_memory settings)(input_caller input)=true;
 phase_call_globals:caller_globalsb(input_caller input)=true;
 phase_call_contract:input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)
 (session_schema _ session)(input_values input)(input_caller input);
 phase_call_attached:attach_arguments parameters(input_values input)=Returned(ordinary_source_arguments focus);
 phase_call_initialized:initialize_owned_candidate _ _ _ plan(input_caller input)phase_call_finite phase_call_globals
 (baseline_barriers(selected_contract target))(input_values input)=Returned(prepared_initial invocation);
 phase_call_phase:phase_source_certificate(prepared_initial invocation);
 phase_call_full_grid:full_grid shape(collective_owners(collective_threads(prepared_initial invocation)));
 phase_call_initial_settings:collective_settings(prepared_initial invocation)=settings;
 phase_call_initial_projection:forall id,owned_caller_projection(input_caller input)(collective_memory(prepared_initial invocation))id=listed_memory(input_caller input)id;
 phase_call_capabilities:barrier_capabilities_check(baseline_barriers(selected_contract target))=true;
 phase_call_roles:forall state,reachable_collective(prepared_initial invocation)state->forall selected next events event,
 traced_action(AdvanceThread selected)state=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event(original_input_allocation_ids parameters(input_values input)(half_dot_prefix(nested_dot_form _ _ _ _ site)))
 (view_allocation(ordinary_source_view focus))(fun block=>Z.of_N block)state event
}.
Theorem prepared_parallel_phase_constructs_actual_call:
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare _ _ _ _ preparation input=Returned invocation->parallel_phase_actual_call.
Proof.
 intros Caller Prepared.
 destruct(owned_source_prepared_owned_initial _ _ _ _ preparation input invocation Prepared)as(Finite&Global&Initialized).
 assert(Signature:parameters=decoded_function_parameters(nested_source_kernel _ _ _ _ site))
 by exact(worker_parameters_are_immutable _ _ _ _ _ _ phase).
 assert(Contract:input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)
 (session_schema _ session)(input_values input)(input_caller input)).
 { destruct Caller as(values&entries&Same&Contract&Globals);subst input;rewrite Signature.
   rewrite <-(admitted_nested_selected_kernel _ _ _ _ bound(session_admission _ session)site);exact Contract. }
 assert(Attached:attach_arguments parameters(input_values input)=Returned(ordinary_source_arguments focus)).
 { rewrite Signature;exact(ordinary_source_attached focus). }
 assert(Owned:initialize_owned_invocation _ _ _(realize_owned_candidate _ _ _ plan(input_caller input)Finite Global)
 (baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned(prepared_initial invocation))
 by exact Initialized.
 destruct(parallel_phase_prepared_events _ _ _ initialized lanes source candidate input invocation Caller Prepared)
 as[Phase[output[Output[Element[OutputGlobal[Offset[Extents[Strides Roles]]]]]]]].
 assert(Argument:argument_view(input_values input)(admitted_source_output_position _ _ _ _ _ _ _ controls)=Some(ordinary_source_view focus))
 by apply actual_original_focus_derives_output_argument.
 change(argument_view(input_values input)(admitted_source_output_position _ _ _ _ _ _ _ controls)=Some output)in Output.
 rewrite Argument in Output;injection Output as Same;subst output.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Owned)as[_[_[_[_[arguments[participants[Arguments[Checked[Participants Full]]]]]]]]].
 destruct(initialize_full_launch_sound _ _ _ _ _ _ Full)as[Valid Grid].
 destruct(actual_owned_capacity_initial_metadata _ _ _ _ _ _ _ _ _ Owned)as[InitialValid[Settings Rest]].
 destruct(owned_preparation_static_facts _ _ _ _ preparation)as[Unique[Types[Target[Static Other]]]].
 repeat rewrite andb_true_iff in Static;destruct Static as[[Capabilities Region]Sites].
 refine{|phase_call_finite:=Finite;phase_call_globals:=Global;phase_call_contract:=Contract;
 phase_call_attached:=Attached;phase_call_initialized:=Initialized;phase_call_phase:=Phase;
 phase_call_full_grid:=_;phase_call_initial_settings:=Settings;phase_call_initial_projection:=_;
 phase_call_capabilities:=Capabilities;phase_call_roles:=Roles|}.
 - rewrite Settings in Grid;exact Grid.
 - intros id;exact(actual_owned_initial_is_exact_original_caller _ _ _ _ _ _ _ _ _ id Owned).
Qed.
End ActualCall.
