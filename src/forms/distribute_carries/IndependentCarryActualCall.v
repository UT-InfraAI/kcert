(** Original caller admission and the prepared owned invocation provide the
    contract, arguments, and initializer used by the collective construction. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments StaticAttributions AttributedInvocation NormalizedInvocation Invocation Interleaving Barrier LaunchCoverage.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourceLaunch.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarryCandidateCoordinates IndependentCarryCandidate.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CanonicalBooleanCapacity.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActualCall.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let shape:=readonly_output_shape(independent_front_coordinates _ _ _ _ _ _ _ front).
Let preparation:=readonly_phase_preparation _ _ _ _ phase.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let parameters:=decoded_function_parameters kernel.
Variable input:normalized_invocation_input.
Variable focus:independent_source_focus target session bound rows columns site input.
Variable invocation:prepared_invocation.
Record independent_actual_call:Prop:={
 independent_call_finite:check_finite_memory(source_contract_memory target)(input_caller input)=true;
 independent_call_globals:caller_globalsb(input_caller input)=true;
 independent_call_contract:input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)
   (session_schema _ session)(input_values input)(input_caller input);
 independent_call_attached:attach_arguments parameters(input_values input)=Returned(independent_source_arguments _ _ _ _ _ _ _ focus);
 independent_call_initialized:initialize_owned_candidate _ _ _ plan(input_caller input)independent_call_finite independent_call_globals
   (baseline_barriers(selected_contract target))(input_values input)=Returned(prepared_initial invocation);
 independent_call_capabilities:barrier_capabilities_check(baseline_barriers(selected_contract target))=true;
 independent_call_full_grid:full_grid shape(collective_owners(collective_threads(prepared_initial invocation)));
 independent_call_settings:collective_settings(prepared_initial invocation)=baseline_settings target shape;
 independent_call_projection:forall id,owned_caller_projection(input_caller input)(collective_memory(prepared_initial invocation))id=
   listed_memory(input_caller input)id
}.
Theorem prepared_independent_constructs_actual_call:
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare target source(session_selector _ session)shape preparation input=Returned invocation->independent_actual_call.
Proof.
 intros Caller Prepared.
 destruct(owned_source_prepared_owned_initial _ _ _ _ preparation input invocation Prepared)as(Finite&Global&Initialized).
 assert(Signature:parameters=decoded_function_parameters(carry_current_kernel target session))by exact(readonly_phase_signature _ _ _ _ phase).
 assert(Contract:input_contract_valid(source_contract_index target)(source_contract_memory target)(map snd parameters)
   (session_schema _ session)(input_values input)(input_caller input)).
 { rewrite Signature;destruct Caller as(values&entries&Same&Contract&Globals);subst input;exact Contract. }
 assert(Attached:attach_arguments parameters(input_values input)=Returned(independent_source_arguments _ _ _ _ _ _ _ focus)).
 { rewrite Signature;exact(independent_source_attached _ _ _ _ _ _ _ focus). }
 destruct(owned_preparation_static_facts _ _ _ _ preparation)as[Unique[Types[Target[Static Other]]]].
 repeat rewrite andb_true_iff in Static;destruct Static as[[Capabilities Region]Sites].
 assert(Owned:initialize_owned_invocation _ _ _(realize_owned_candidate _ _ _ plan(input_caller input)Finite Global)
   (baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned(prepared_initial invocation))
   by exact Initialized.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Owned)as[_[_[_[_[arguments[participants[Arguments[Checked[Participants Full]]]]]]]]].
 destruct(initialize_full_launch_sound _ _ _ _ _ _ Full)as[Valid Grid].
 destruct(actual_owned_capacity_initial_metadata _ _ _ _ _ _ _ _ _ Owned)as[InitialValid[Settings Rest]].
 refine{|independent_call_finite:=Finite;independent_call_globals:=Global;independent_call_contract:=Contract;
   independent_call_attached:=Attached;independent_call_initialized:=Initialized;independent_call_capabilities:=Capabilities;
   independent_call_full_grid:=_;independent_call_settings:=Settings;independent_call_projection:=_|}.
 - rewrite Settings in Grid;exact Grid.
 - intros id;exact(actual_owned_initial_is_exact_original_caller _ _ _ _ _ _ _ _ _ id Owned).
Qed.
End ActualCall.

End OutputProfile.
