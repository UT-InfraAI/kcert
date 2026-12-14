(** A result retained by the constructed collective publication schedule has
    the source column's exact carry bits and a true validity word. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext StaticAttributions StaticScratch AttributedInvocation Interleaving Barrier Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Analyses.admission Require Import PrimitivePrefixAdmissionControl.
From Kcert.Analyses.correspondence Require Import OwnedScratchConstruction.
From Kcert.Analyses.execution Require Import StructuredControlFrame.
From Kcert.Analyses.admission Require Import MappedCollectiveAdmission OwnedAttributionAdmission.
From Kcert.Analyses.mapping Require Import RectangularLaneOwners.
From Kcert.Analyses.publication Require Import PublicationBindingFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourceLaunch.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryActualCall IndependentCarryActualPublication IndependentCarrySetupOrigin.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanOrdinaryPublication OwnedBooleanCapacityStep CanonicalBooleanCapacity RetainedCanonicalCapacity OwnedBooleanInitialContext OwnedBooleanInitialEnvironment OwnedBooleanEntryFactory.
From Kcert.Analyses.publication Require Import ActualSetupPublicationBindings.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActualCapacity.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let coordinates:=independent_front_coordinates _ _ _ _ _ _ _ front.
Let shape:=readonly_output_shape coordinates.
Let settings:=baseline_settings target shape.
Let preparation:=readonly_phase_preparation _ _ _ _ phase.
Let plan:=owned_preparation_candidate _ _ _ _ preparation.
Let kernel:=owned_preparation_kernel _ _ _ _ preparation.
Let parameters:=decoded_function_parameters kernel.
Let declarations:=decoded_function_attributions kernel.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let initial_facts:=readonly_phase_initial_facts _ _ _ _ phase.
Let checked:=readonly_phase_protocol _ _ _ _ phase.
Let entry:=readonly_phase_entry _ _ _ _ phase.
Let extent:=readonly_output_extent coordinates.
Variable input:normalized_invocation_input.
Variable focus:independent_source_focus target session bound rows columns site input.
Variable invocation:prepared_invocation.
Variable call:independent_actual_call target session bound rows columns site source candidate input focus invocation.
Let Finite:=independent_call_finite _ _ _ _ _ _ _ _ _ _ _ call.
Let Global:=independent_call_globals _ _ _ _ _ _ _ _ _ _ _ call.
Let realization:=realize_owned_candidate _ _ _ plan(input_caller input)Finite Global.
Let origin:=owned_boolean_origin(independent_source_arguments _ _ _ _ _ _ _ focus)declarations(realized_owned_instances _ _ _ realization).
Variable fuel:nat.
Definition independent_retained_evidence:=retained_capacity_result_evidence settings declarations(input_caller input)realization
 (decoded_body(decoded_function_region kernel))parameters(session_schema _ session)(independent_source_arguments _ _ _ _ _ _ _ focus)
 initial_facts syntax extent entry(prepared_initial invocation)(readonly_output_input_scope coordinates)checked fuel.

Theorem actual_independent_retained_result:forall row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry)result,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare target source(session_selector _ session)shape preparation input=Returned invocation->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 independent_retained_evidence result->
 let physical:=thread_context(collective_thread(capacity_result_original result))in
 source_entry_index(focused_source_row_entry row)=gpu_identity_value physical GpuBlockId AxisY->
 source_entry_index column_entry=gpu_identity_value physical GpuBlockId AxisX->
 let lane:=Z.to_nat(Z.of_N(context_thread(physical_access_context physical)))in
 let tail_count:=length(proposed_carry_tail_results(decoded_carry_column_proposal _ _ _(carry_site_column _ _ _ _ _ site)))in
 nth_error(independent_observation_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation++
   skipn tail_count(independent_observation_full _ _ _ _ _ _ _ _ _ _ _ _ _ observation))lane=
   Some(FloatingBinding(FloatBits Binary32(capacity_result_raw result)))/\capacity_result_flag result=1.
Proof.
 intros row column_entry observation result Caller Prepared Row Column Evidence physical RowCoordinate ColumnCoordinate lane tail_count.
 destruct Evidence as(Reach&OriginalAt&CurrentAt&History&SetupModels&Payload&Publication&PublicationModels&SetupFrame&PublicationBindings&Raw&Boolean&Ledger).
 pose proof(independent_call_contract _ _ _ _ _ _ _ _ _ _ _ call)as Contract.
 pose proof(independent_call_attached _ _ _ _ _ _ _ _ _ _ _ call)as Attached.
 pose proof(independent_call_initialized _ _ _ _ _ _ _ _ _ _ _ call)as Initialized.
 assert(Owned:initialize_owned_invocation _ _ _ realization(baseline_barriers(selected_contract target))
   (decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned(prepared_initial invocation))by exact Initialized.
 pose proof(nth_error_In _ _ OriginalAt)as Member.
 destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned Member)
   as(participant&Thread&Owner&Bound&Binding).
 assert(Physical:physical=participant_context participant)by(unfold physical;rewrite Thread;reflexivity).
 assert(Origin:origin physical=participant_environment participant).
 { unfold origin;rewrite Physical;eapply actual_owned_boolean_origin;exact Binding. }
 assert(OriginBinding:bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations
   (realized_owned_instances _ _ _ realization)(physical_access_context physical)=Returned(origin physical)).
 { rewrite Origin,Physical;exact Binding. }
 assert(OriginModels:admission_environment_models(source_contract_index target)(source_contract_memory target)(physical_access_context physical)
   (collective_memory(prepared_initial invocation))initial_facts(origin physical)).
 { assert(ParticipantMember:In(start_collective(start_thread{|seed_context:=participant_context participant;
     seed_body:=decoded_body(decoded_function_region kernel);seed_environment:=participant_environment participant|}))
     (collective_threads(prepared_initial invocation)))by(rewrite <-Thread;exact Member).
   pose proof(proj1(initialized_owned_invocation_member_models settings declarations(owned_candidate_scratch _ _ _ plan)
     (input_caller input)realization(baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))parameters(input_values input)
     (session_schema _ session)(independent_source_arguments _ _ _ _ _ _ _ focus)(owned_boolean_parameter_facts _ _ _ _ _ _ _ entry)initial_facts
     (prepared_initial invocation)(participant_context participant)(participant_environment participant)Contract Attached
     (owned_boolean_parameters_derived _ _ _ _ _ _ _ entry)(owned_boolean_attributions_derived _ _ _ _ _ _ _ entry)Owned ParticipantMember))as Modeled.
   rewrite <-Physical,<-Origin in Modeled;exact Modeled. }
 pose proof(actual_owned_boolean_static_contexts settings declarations(owned_candidate_scratch _ _ _ plan)(input_caller input)realization
   (baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))parameters(input_values input)(session_schema _ session)
   (independent_source_arguments _ _ _ _ _ _ _ focus)initial_facts syntax extent entry(prepared_initial invocation)Attached Owned)as Statics.
 destruct(proj1(Forall_forall _ _)Statics(capacity_result_original result)Member)
   as[ContextBound[Scope[Y[Z[Stable[Views[PartialDense[FlagDense[Different[PartialSpace[FlagSpace Range]]]]]]]]]]].
 assert(Extent:extent=Z.of_nat(carry_site_lanes _ _ _ _ _ site))by(exact(independent_candidate_extent_origin target session bound rows columns site _ _ _
   (independent_front_coordinate_origin _ _ _ _ _ _ _ front))).
 change(0<=Z.of_N(context_thread(physical_access_context physical))<extent)in Range;rewrite Extent in Range.
 assert(Lane:(lane<carry_site_lanes _ _ _ _ _ site)%nat)by(unfold lane;lia).
 assert(LaneIdentity:Z.of_nat lane=Z.of_N(context_thread(physical_access_context physical)))by(unfold lane;rewrite Z2Nat.id;lia).
 pose proof(actual_owned_member_setup_has_publication_bindings settings declarations(owned_candidate_scratch _ _ _ plan)(input_caller input)realization
   (baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))parameters(input_values input)(session_schema _ session)
   (independent_source_arguments _ _ _ _ _ _ _ focus)initial_facts syntax extent entry(prepared_initial invocation)(readonly_output_input_scope coordinates)
   checked(capacity_result_original result)(capacity_result_setup result)Attached Owned Member History SetupModels)as Bindings.
 destruct Bindings as[PartialBinding[FlagBinding Tid]].
 fold physical in Tid,Publication.
 change(capacity_result_setup result(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index(Z.of_N(context_thread(physical_access_context physical))))))in Tid.
 rewrite <-LaneIdentity in Tid,Publication.
 destruct(actual_independent_publication_words target session bound rows columns site source candidate names input focus row column_entry observation
   invocation(capacity_result_before result)(settings_limits settings)physical(realized_owned_instances _ _ _ realization)(origin physical)(capacity_result_setup result)
   lane fuel _ _ Caller Row Column Prepared Reach RowCoordinate ColumnCoordinate Scope(bound_context_execution _ _ _ ContextBound)OriginBinding
   OriginModels SetupModels Lane Tid History Publication)
   as(raw&waiting&final&Lookup&Reduction&At&SourcePayload&Published&InitializedWords&PartialWord&FlagWord&Waiting).
 destruct(actual_boolean_local_result_payload_unique _ _ _ _ _ _ _ _ _ _ _ SourcePayload Payload)as[Same Flag].
 rewrite Same in At;split;[exact At|symmetry;exact Flag].
Qed.

Theorem actual_independent_retained_block_result:forall row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry)result,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare target source(session_selector _ session)shape preparation input=Returned invocation->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 independent_retained_evidence result->
 let physical:=thread_context(collective_thread(capacity_result_original result))in
 context_block(physical_access_context physical)=Z.to_N(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry)->
 let lane:=Z.to_nat(Z.of_N(context_thread(physical_access_context physical)))in
 let tail_count:=length(proposed_carry_tail_results(decoded_carry_column_proposal _ _ _(carry_site_column _ _ _ _ _ site)))in
 nth_error(independent_observation_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation++
   skipn tail_count(independent_observation_full _ _ _ _ _ _ _ _ _ _ _ _ _ observation))lane=
   Some(FloatingBinding(FloatBits Binary32(capacity_result_raw result)))/\capacity_result_flag result=1.
Proof.
 intros row column_entry observation result Caller Prepared Row Column Evidence physical Owner.
 pose proof Evidence as(Reach&OriginalAt&Rest).
 pose proof(independent_call_attached _ _ _ _ _ _ _ _ _ _ _ call)as Attached.
 pose proof(independent_call_initialized _ _ _ _ _ _ _ _ _ _ _ call)as Initialized.
 assert(Owned:initialize_owned_invocation _ _ _ realization(baseline_barriers(selected_contract target))
   (decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned(prepared_initial invocation))by exact Initialized.
 destruct(actual_owned_member_context_and_binding _ _ _ realization _ _ _ _ _ _ _ Attached Owned(nth_error_In _ _ OriginalAt))
   as(participant&Thread&ParticipantOwner&Bound&Binding).
 assert(Physical:physical=participant_context participant)by(unfold physical;rewrite Thread;reflexivity).
 rewrite <-Physical in Bound.
 destruct(independent_candidate_coordinate_origin target session bound rows columns site _ _ _
   (independent_front_coordinate_origin _ _ _ _ _ _ _ front))as(_&_&_&_&_&_&Shape).
 change(shape=independent_candidate_shape(carry_site_lanes _ _ _ _ _ site)rows columns)in Shape.
 change(check_bound_launch_context(settings_limits settings)shape physical=Returned tt)in Bound;rewrite Shape in Bound.
 destruct(independent_source_reached_ranges target session bound rows columns site input focus row column_entry Row Column)as[RowRange ColumnRange].
 pose proof(independent_source_row_range _ _ _ _ _ _ _ focus)as Rows.
 destruct(checked_rectangular_block_owner_has_source_coordinates _ columns rows(Z.of_nat(carry_site_lanes _ _ _ _ _ site))physical
   (source_entry_index(focused_source_row_entry row))(source_entry_index column_entry)Bound ltac:(lia)ColumnRange Owner)as[RowCoordinate ColumnCoordinate].
 eapply actual_independent_retained_result;[exact Caller|exact Prepared|exact Row|exact Column|exact Evidence|
   symmetry;exact RowCoordinate|symmetry;exact ColumnCoordinate].
Qed.
End ActualCapacity.

End OutputProfile.
