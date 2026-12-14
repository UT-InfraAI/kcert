(** The constructed source-equivalent leader store determines the output
    half in every complete candidate schedule. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMemoryTotality RuntimeBinding RuntimeMemory RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext LaunchCoverage StaticAttributions StaticScratch AttributedInvocation ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress PhaseAdmission OperationalConfluence.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses.collective Require Import IterationCollective.
From Kcert.Analyses.execution Require Import NoMemoryExecution.
From Kcert.Analyses.correspondence Require Import CanonicalPostCompletion.
From Kcert.Forms.distribute_carries Require Import IndependentCarryPublicationReads.
From Kcert.Domains.halfdot Require Import LaneCaptureInference.
From Kcert.Analyses.prefix Require Import PrefixExecution PrimitivePrefixControl PurePrefixHistory.
From Kcert.Analyses.correspondence Require Import CanonicalPostFactory OwnedPostDispatch.
From Kcert.Analyses.contextual Require Import ContextualValuePrefix ContextualValueControlAdmission.
From Kcert.Domains.halfdot Require Import CanonicalOutputExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Analyses.admission Require Import PrimitivePrefixAdmissionControl.
From Kcert.Analyses.correspondence Require Import OwnedScratchConstruction.
From Kcert.Analyses.execution Require Import StructuredControlFrame.
From Kcert.Analyses.admission Require Import MappedCollectiveAdmission OwnedAttributionAdmission.
From Kcert.Analyses.mapping Require Import RectangularLaneOwners.
From Kcert.Analyses.publication Require Import WaitingPublishedWords BlockWordPublication.
From Kcert.Analyses.collective Require Import BlockPoolConflicts.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.collective Require Import CollectiveInitializationFrame CollectivePostReplay.
From Kcert.Analyses.publication Require Import PublicationBindingFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourceLaunch.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryActualCall IndependentCarryActualPublication IndependentCarryActualCapacity IndependentCarryPublishedReads IndependentCarryReleasedVector IndependentCarrySetupOrigin IndependentCarryConstructedRelease IndependentCarryPostEntry IndependentCarryLeaderExecution IndependentCarryStoreOperands IndependentCarryReduction IndependentCarryReductionEntry.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarryConstructedLeader.
From Kcert.Analyses.correspondence Require Import ActualOrdinaryHalfCompletion ActualOwnedHalfStoreAddress.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol CheckedBooleanOrdinaryPublication OwnedBooleanCapacityStep CanonicalBooleanCapacity CanonicalCapacityWords.
From Kcert.Domains.halfdot Require Import OrderedCapacityArithmetic.
From Kcert.Analyses.boolean Require Import RetainedCanonicalCapacity OwnedBooleanInitialContext OwnedBooleanInitialEnvironment OwnedBooleanEntryFactory OwnedBooleanDenseViews.
From Kcert.Analyses.publication Require Import OwnedPublishedWordArray ActualSetupPublicationBindings.
From Kcert.Domains.halfdot Require Import ReadonlyPreparedEvents.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section CompleteOutput.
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
Let fuel:=N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked).
Let evidence:=independent_retained_evidence target session bound rows columns site source candidate input focus invocation call fuel.
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization).
Let data:=independent_front_reduction _ _ _ _ _ _ _ front.
Let post_checked:=readonly_phase_post _ _ _ _ phase.
Let dispatch:=canonical_dispatch _ _ _ _ _ _ _ post_checked.
Variable reduction_entry:checked_independent_reduction_entry target session bound rows columns site source candidate names.

Theorem actual_independent_every_complete_output:forall row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry),
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare target source(session_selector _ session)shape preparation input=Returned invocation->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 exists view arguments raw offset,
 argument_view(input_values input)(readonly_output_position coordinates)=Some view/\
 floating_raw_valid owned_output_format raw/\
 resolve_memref_access(source_contract_index target)view arguments=Returned offset/\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (source_entry_before column_entry)(FloatingMemrefBinding owned_output_format view)arguments(FloatingBinding(FloatBits owned_output_format raw))=
   Returned(source_entry_after column_entry)/\
 offset=owned_output_bytes*(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry)/\
 forall schedule other events,run_trace schedule(prepared_initial invocation)=Returned(other,events)->collective_finished other->
 floating_slot_value(config_byte_order(source_contract_memory target))(collective_memory other)
   {|output_format:=owned_output_format;output_allocation:=view_allocation view;
     output_offset:=owned_output_bytes*(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry)|}=Some raw.
Proof.
 intros row column_entry observation Caller Prepared Row Column.
 destruct(actual_independent_source_block_reaches_store target session bound rows columns site source candidate names input focus invocation call reduction_entry
   row column_entry observation Caller Prepared Row Column)
   as(schedule&waiting&events&selected&released&publication&parent&store_parent&final&view&arguments&raw&offset&store_remaining&
      Run&Release&Reach&Owner&Bound&Thread&Prefix&Argument&Element&View&Half&Arguments&Valid&Resolved&Stored&Literal&Step&Finish).
 destruct(readonly_output_prepared_events target session coordinates source phase input invocation Caller Prepared)
   as[Phase[output[Output[Width[GlobalOutput[Offset[Extents[Strides[Roles Inputs]]]]]]]]].
 assert(OutputSame:output=view).
 { change(argument_view(input_values input)(readonly_output_position coordinates)=Some view)in Argument.
   change(argument_view(input_values input)(readonly_output_position coordinates)=Some output)in Output.
   congruence. }
 subst output.
 assert(Settings:collective_settings released=settings).
 { rewrite(reachable_collective_settings _ _ Reach);exact(independent_call_settings _ _ _ _ _ _ _ _ _ _ _ call). }
 destruct(actual_ordinary_half_store_defines_complete_output(prepared_initial invocation)(phase_operational _ Phase)
   (original_input_allocation_ids parameters(input_values input)(readonly_output_input_scope coordinates))(view_allocation view)(fun block=>Z.of_N block)
   ltac:(intros a b Equal;apply N2Z.inj;exact Equal)Roles settings(collective_capabilities released)released(capacity_result_index selected)
   (thread_context(collective_thread(capacity_result_original selected)))1
   (ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication selected)FinishThread)(collective_memory released)YieldExit[]
   (independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data)(RegionEnd YieldExit[])store_parent
   (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)parent)FinishThread)
   (collective_memory released)
   (ThreadRunning YieldExit[](RegionEnd YieldExit[])store_parent
     (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)parent)FinishThread))final view raw
   Reach Settings eq_refl eq_refl Bound Thread Prefix View Half Element (or_intror GlobalOutput) Step Finish)
   as(post_schedule&post_events&middle&completion&complete&completion_events&Post&Complete&Finished&All).
 assert(Block:context_block(physical_access_context(thread_context(collective_thread(capacity_result_original selected))))=
   Z.to_N(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry)).
 { change(context_block(capacity_result_owner selected)=Z.to_N(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry)).
   rewrite Owner;reflexivity. }
 assert(Nonnegative:0<=source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry).
 { destruct(independent_source_reached_ranges target session bound rows columns site input focus row column_entry Row Column)as[RowRange ColumnRange];nia. }
 pose proof(actual_owned_half_store_byte_offset(prepared_initial invocation)
   (original_input_allocation_ids parameters(input_values input)(readonly_output_input_scope coordinates))(view_allocation view)(fun block=>Z.of_N block)
   Roles settings(collective_capabilities released)released(capacity_result_index selected)
   (thread_context(collective_thread(capacity_result_original selected)))1
   (ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication selected)FinishThread)(collective_memory released)YieldExit[]
   (independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data)(RegionEnd YieldExit[])store_parent
   (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)parent)FinishThread)
   (collective_memory released)
   (ThreadRunning YieldExit[](RegionEnd YieldExit[])store_parent
     (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)parent)FinishThread))final view raw arguments offset
   Reach Settings eq_refl eq_refl Bound Thread Prefix View Half Element (or_intror GlobalOutput) Arguments Resolved Step)as ByteOffset.
 rewrite Block,Z2N.id in ByteOffset by exact Nonnegative.
 exists view,arguments,raw,offset;split;[exact Argument|];split;[exact Valid|];split;[exact Resolved|];split;[exact Stored|];split;[exact ByteOffset|].
 intros other_schedule other other_events Other OtherFinished.
 specialize(All _ _ _ Other OtherFinished).
 rewrite Block,Z2N.id in All by exact Nonnegative;exact All.
Qed.
End CompleteOutput.


End OutputProfile.
