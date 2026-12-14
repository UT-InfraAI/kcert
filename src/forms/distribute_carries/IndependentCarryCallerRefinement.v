(** Exact end-to-end caller-memory equivalence for every complete schedule
    of the checked independent-carry candidate. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMemoryTotality RuntimeBinding RuntimeMemory RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import MemoryEquivalence ByteMemory ByteEncoding Memref FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext LaunchCoverage StaticAttributions StaticScratch AttributedInvocation ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress PhaseAdmission OperationalConfluence.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Domains.halfdot Require Import OriginalSerialOutcomeBridge.
From Kcert.Analyses.base Require Import ExactFloatingSlots.
From Kcert.Analyses.collective Require Import CollectiveOutputCoverage.
From Kcert.Analyses.correspondence Require Import CallerProjectionTraceFrames.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Analyses.correspondence Require Import ActualOutputEventValues.
From Kcert.Domains.halfdot Require Import ActualFinalHalfSlotCoupling.
From Kcert.Analyses.memory Require Import NumericalOutputStore.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement SourcePrefixAffine.
From Kcert.Domains.halfdot Require Import SourceEntryMemoryChain.
From Kcert.Analyses.correspondence Require Import ActualFloatingStoreFrames.
From Kcert.Analyses.mapping Require Import RectangularOwnership SerialRectangularForm SerialOutputFoldForm.
From Kcert.Analyses.readonly Require Import ReadonlySetup ReadonlyRegion.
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
From Kcert.Framework Require Import LaunchRefinement SourceApi SourceFamily SourceInputContract SourceLaunch.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryActualCall IndependentCarryActualPublication IndependentCarryActualCapacity IndependentCarryPublishedReads IndependentCarryReleasedVector IndependentCarrySetupOrigin IndependentCarryConstructedRelease IndependentCarryPostEntry IndependentCarryLeaderExecution IndependentCarryStoreOperands IndependentCarryReduction IndependentCarryReductionEntry.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarryConstructedLeader.
From Kcert.Analyses.correspondence Require Import ActualOrdinaryHalfCompletion ActualOwnedHalfStoreAddress.
From Kcert.Forms.distribute_carries Require Import IndependentCarryCompleteOutput IndependentCarrySourceFinal IndependentCarryActiveCoverage.
From Kcert.Domains.halfdot Require Import RectangularSourceSlots ReadonlyOutputPhase.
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
Section CallerRefinement.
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
Let owned_entry:=readonly_phase_entry _ _ _ _ phase.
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
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ owned_entry)(realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ owned_entry)(realized_owned_instances _ _ _ realization).
Let data:=independent_front_reduction _ _ _ _ _ _ _ front.
Let post_checked:=readonly_phase_post _ _ _ _ phase.
Let dispatch:=canonical_dispatch _ _ _ _ _ _ _ post_checked.
Variable reduction_entry:checked_independent_reduction_entry target session bound rows columns site source candidate names.
Hypothesis Caller:serial_source_contract _ _ _ _(session_admission _ session)input.
Hypothesis Prepared:owned_source_prepare target source(session_selector _ session)shape preparation input=Returned invocation.
Variable output:memref_descriptor.
Hypothesis Output:argument_view(input_values input)(readonly_output_position coordinates)=Some output.
Let active_slots:=rectangular_source_slots owned_output_format(view_allocation output)0(independent_source_rows _ _ _ _ _ _ _ focus)columns.
Let reached_slot row column:=rectangular_source_slot owned_output_format(view_allocation output)0 columns
 (source_entry_index(focused_source_row_entry row),source_entry_index column).
Let description:=serial_output_fold_data _ _(carry_site_rectangular _ _ _ _ _ site).
Let row_form:=rectangular_row description.

Theorem actual_independent_candidate_headers_frame:forall schedule final events,
 run_trace schedule(prepared_initial invocation)=Returned(final,events)->
 memory_headers_equiv(listed_memory(input_caller input))(owned_caller_projection(input_caller input)(collective_memory final))/\
 memory_framing active_slots(listed_memory(input_caller input))(owned_caller_projection(input_caller input)(collective_memory final)).
Proof.
 intros schedule final events Run.
 assert(Coverage:Forall(machine_event_output_coverage active_slots)events).
 { eapply actual_collective_run_output_coverage;[|apply ReachInitial|exact Run].
   intros state Reach selected next observed event Step Member.
   eapply(actual_independent_active_event_coverage target session bound rows columns site source candidate input focus invocation call
     output Caller Prepared Output);[exact Reach|exact Step|exact Member]. }
 pose proof(run_trace_reference_memory _ _ _ _ Run)as Trace.
 pose proof(independent_call_settings _ _ _ _ _ _ _ _ _ _ _ call)as Settings;rewrite Settings in Trace.
 assert(CallerGlobal:caller_global_memory(input_caller input)(collective_memory(prepared_initial invocation))).
 { eapply caller_global_memory_from_original_projection;[exact(independent_call_globals _ _ _ _ _ _ _ _ _ _ _ call)|].
   intros id;rewrite(independent_call_projection _ _ _ _ _ _ _ _ _ _ _ call),original_caller_projection_listed_identity;reflexivity. }
 destruct(actual_reference_trace_caller_projection_headers_and_frame _ _ _ _ _ _ _ CallerGlobal Trace Coverage)as[Headers Frame].
 destruct(pointwise_memory_headers_frame active_slots _ _(independent_call_projection _ _ _ _ _ _ _ _ _ _ _ call))as[InitialHeaders InitialFrame].
 split.
 - eapply memory_headers_equiv_trans;[apply memory_headers_equiv_sym;exact InitialHeaders|exact Headers].
 - eapply memory_framing_trans;[apply memory_framing_sym;exact InitialFrame|exact Frame].
Qed.

Theorem actual_independent_complete_slot_values:forall schedule final events,
 run_trace schedule(prepared_initial invocation)=Returned(final,events)->collective_finished final->
 forall slot,In slot active_slots->exists raw,
 floating_slot_value(config_byte_order(source_contract_memory target))(independent_source_final _ _ _ _ _ _ _ focus)slot=Some raw/\
 floating_slot_value(config_byte_order(source_contract_memory target))(owned_caller_projection(input_caller input)(collective_memory final))slot=Some raw.
Proof.
 intros schedule final events Run Finished slot Member.
 unfold active_slots,rectangular_source_slots in Member;apply in_map_iff in Member as[[row_index column_index][Slot Coordinate]].
 rewrite <-(independent_source_coordinates _ _ _ _ _ _ _ focus)in Coordinate.
 destruct(source_rectangular_coordinate_focus _ _ _ Coordinate)as[row[column_entry[Row[Column[RowIndex ColumnIndex]]]]].
 assert(SlotShape:slot=reached_slot row column_entry).
 { rewrite <-Slot;unfold reached_slot;rewrite RowIndex,ColumnIndex;reflexivity. }
 destruct(actual_independent_source_observation target session bound rows columns site source candidate names input focus row column_entry Row Column)as[observation _].
 destruct(actual_independent_every_complete_output target session bound rows columns site source candidate names input focus invocation call reduction_entry
   row column_entry observation Caller Prepared Row Column)as[view[arguments[raw[offset[Argument[Valid[Resolved[Store[Offset All]]]]]]]]].
 assert(Same:view=output).
 { change(argument_view(input_values input)(readonly_output_position coordinates)=Some view)in Argument;congruence. }
 subst view.
 assert(Source:floating_slot_value(config_byte_order(source_contract_memory target))(independent_source_final _ _ _ _ _ _ _ focus)slot=Some raw).
 { rewrite SlotShape;eapply(actual_independent_stored_half_is_final target session bound rows columns site source candidate names input focus invocation call reduction_entry
     Caller Prepared output Output row column_entry arguments raw);[exact Row|exact Column|exact Valid| |exact Store].
   change(resolve_memref_access(source_contract_index target)output arguments=
     Returned(owned_output_bytes*(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry))).
   rewrite Offset in Resolved;exact Resolved. }
 assert(Candidate:floating_slot_value(config_byte_order(source_contract_memory target))(collective_memory final)slot=Some raw).
 { rewrite SlotShape;unfold reached_slot,rectangular_source_slot;cbn[output_format output_allocation output_offset fst snd floating_bytes];rewrite Z.add_0_l.
   exact(All _ _ _ Run Finished). }
 assert(Identity:caller_identityb(input_caller input)(output_allocation slot)=true).
 { eapply original_observed_slot_is_original_caller_identity;
   [exact(proj1(actual_independent_source_final_headers_frame target session bound rows columns site source candidate names input focus invocation call reduction_entry Caller Prepared output Output))|
    exact Source]. }
 exists raw;split;[exact Source|rewrite(projected_floating_slot_is_actual _ _ _ _ Identity);exact Candidate].
Qed.

Theorem actual_independent_complete_caller_bytes:forall schedule final events,
 run_trace schedule(prepared_initial invocation)=Returned(final,events)->collective_finished final->
 byte_memory_equiv(independent_source_final _ _ _ _ _ _ _ focus)(owned_caller_projection(input_caller input)(collective_memory final)).
Proof.
 intros schedule final events Run Finished.
 destruct(actual_independent_source_final_headers_frame target session bound rows columns site source candidate names input focus invocation call reduction_entry
   Caller Prepared output Output)as[SourceHeaders SourceFrame].
 destruct(actual_independent_candidate_headers_frame _ _ _ Run)as[CandidateHeaders CandidateFrame].
 eapply(exact_floating_slots_and_frame(config_byte_order(source_contract_memory target))active_slots).
 - eapply memory_headers_equiv_trans;[apply memory_headers_equiv_sym;exact SourceHeaders|exact CandidateHeaders].
 - eapply memory_framing_trans;[apply memory_framing_sym;exact SourceFrame|exact CandidateFrame].
 - eapply actual_independent_complete_slot_values;[exact Run|exact Finished].
Qed.
Theorem actual_independent_final_is_source_outcome:
 source_stage_outcome _ _ _ _(SerialSourceStage(session_admission _ session))input(independent_source_final _ _ _ _ _ _ _ focus).
Proof.
 destruct(source_stage_outcome_exists _ _ _ _(SerialSourceStage(session_admission _ session))input Caller)as[memory Outcome].
 assert(Equal:byte_memory_equiv(independent_source_final _ _ _ _ _ _ _ focus)memory).
 { eapply byte_memory_equiv_trans.
   - eapply original_headers_make_caller_projection_exact.
     exact(proj1(actual_independent_source_final_headers_frame target session bound rows columns site source candidate names input focus invocation call reduction_entry Caller Prepared output Output)).
   - pose proof Caller as Contract;destruct Contract as[values[entries[Input[Contract Globals]]]];subst input.
     eapply serial_stage_outcome_matches_evaluation;
       [exact Contract|exact Globals|exact(independent_source_attached _ _ _ _ _ _ _ focus)|
        exact(independent_source_complete _ _ _ _ _ _ _ focus)|exact Outcome]. }
 eapply source_stage_outcome_stable;[apply byte_memory_equiv_sym;exact Equal|exact Outcome].
Qed.
End CallerRefinement.


End OutputProfile.
