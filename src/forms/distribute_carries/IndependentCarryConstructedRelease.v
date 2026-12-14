(** Starting from the original caller and the actual prepared candidate,
    construct all worker publications, release the selected block, and retain
    the exact source carry vector in dense readable scratch. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMemoryTotality RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext LaunchCoverage StaticAttributions StaticScratch AttributedInvocation ThreadStep Interleaving Barrier Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract.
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
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceResults IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryActualCall IndependentCarryActualPublication IndependentCarryActualCapacity IndependentCarryPublishedReads IndependentCarryReleasedVector IndependentCarrySetupOrigin.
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
Section ConstructedRelease.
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
Let evidence:=independent_retained_evidence target session bound rows columns site source candidate input focus invocation call fuel.
Let partial:=boolean_owned_block_view(owned_boolean_partial_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization).
Let flag:=boolean_owned_block_view(owned_boolean_flag_declaration _ _ _ _ _ _ _ entry)(realized_owned_instances _ _ _ realization).
Theorem actual_independent_source_block_releases:forall row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry),
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare target source(session_selector _ session)shape preparation input=Returned invocation->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 (N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked)<=fuel)%nat->
 let block:=Z.to_N(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry)in
 let owner:={|context_block:=block;context_thread:=0%N|}in
 let tail_count:=length(proposed_carry_tail_results(decoded_carry_column_proposal _ _ _(carry_site_column _ _ _ _ _ site)))in
 let source_values:=independent_observation_tail _ _ _ _ _ _ _ _ _ _ _ _ _ observation++
   skipn tail_count(independent_observation_full _ _ _ _ _ _ _ _ _ _ _ _ _ observation)in
 exists schedule waiting events results selected released publication ordered raws,
 run_trace schedule(prepared_initial invocation)=Returned(waiting,events)/\
 traced_action(ReleaseBlock(capacity_result_index selected))waiting=Returned(released,[PublicationEvent publication])/\
 Forall evidence results/\map capacity_result_index results=seq 0(length(collective_threads(prepared_initial invocation)))/\
 In selected results/\capacity_result_owner selected=owner/\reachable_collective(prepared_initial invocation)released/\
 nth_error(collective_threads released)(capacity_result_index selected)=Some(nonwaiting_thread
   (thread_context(collective_thread(capacity_result_original selected)))1
   (ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication selected)FinishThread))/\
 capacity_lane_order results block(carry_site_lanes _ _ _ _ _ site) ordered/\length raws=(carry_site_lanes _ _ _ _ _ site)/\independent_fp32_bindings raws=source_values/\
 dense_owned_word_access(source_contract_index target)(source_contract_memory target)owner(collective_memory released)(partial block)(Z.of_nat(carry_site_lanes _ _ _ _ _ site))/\
 dense_owned_word_access(source_contract_index target)(source_contract_memory target)owner(collective_memory released)(flag block)(Z.of_nat(carry_site_lanes _ _ _ _ _ site))/\
 (forall lane raw,nth_error raws lane=Some raw->
   initialized_word(source_contract_memory target)(collective_memory released)(view_allocation(partial block))(4*Z.of_nat lane)raw/\
   value_well_formed(source_contract_index target)(Bits(Integer W32)raw))/\
 (forall lane,(lane<(carry_site_lanes _ _ _ _ _ site))%nat->initialized_word(source_contract_memory target)(collective_memory released)
   (view_allocation(flag block))(4*Z.of_nat lane)1).
Proof.
 intros row column_entry observation Caller Prepared Row Column Budget block owner tail_count source_values.
 pose proof(independent_call_contract _ _ _ _ _ _ _ _ _ _ _ call)as Contract.
 pose proof(independent_call_attached _ _ _ _ _ _ _ _ _ _ _ call)as Attached.
 pose proof(independent_call_initialized _ _ _ _ _ _ _ _ _ _ _ call)as Initialized.
 pose proof(independent_call_capabilities _ _ _ _ _ _ _ _ _ _ _ call)as Capabilities.
 assert(Owned:initialize_owned_invocation _ _ _ realization(baseline_barriers(selected_contract target))
   (decoded_body(decoded_function_region kernel))parameters(input_values input)=Returned(prepared_initial invocation))by exact Initialized.
 destruct(readonly_output_prepared_events target session coordinates source phase input invocation Caller Prepared)
   as[Phase[output[Output[Element[GlobalOutput[Offset[Extents[Strides[Roles Inputs]]]]]]]]].
 pose proof(independent_call_full_grid _ _ _ _ _ _ _ _ _ _ _ call)as Grid.
 destruct(independent_candidate_coordinate_origin target session bound rows columns site _ _ _
   (independent_front_coordinate_origin _ _ _ _ _ _ _ front))as(_&_&_&_&_&_&Shape).
 change(shape=independent_candidate_shape(carry_site_lanes _ _ _ _ _ site)rows columns)in Shape;change(full_grid shape(collective_owners(collective_threads(prepared_initial invocation))))in Grid.
 rewrite Shape in Grid.
 destruct(independent_source_reached_ranges target session bound rows columns site input focus row column_entry Row Column)as[RowRange ColumnRange].
 pose proof(independent_source_row_range _ _ _ _ _ _ _ focus)as RowBounds.
 assert(OwnerMember:In owner(collective_owners(collective_threads(prepared_initial invocation)))) .
 { pose proof(carry_site_lanes_range _ _ _ _ _ site).
   eapply complete_rectangle_has_active_lane_zero_owner;[exact Grid|lia|lia|exact ColumnRange]. }
 destruct(actual_owned_retained_capacity_releases_selected_owner settings declarations(owned_candidate_scratch _ _ _ plan)(input_caller input)realization
   (baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))parameters(input_values input)(session_schema _ session)
   (independent_source_arguments _ _ _ _ _ _ _ focus)initial_facts syntax extent entry(prepared_initial invocation)
   (readonly_output_input_scope coordinates)checked
   (original_input_allocation_ids parameters(input_values input)(readonly_output_input_scope coordinates))(view_allocation output)(fun block=>Z.of_N block)fuel
   Contract Attached Owned Capabilities Budget Roles owner OwnerMember)
   as(schedule&waiting&events&results&selected&released&publication&Run&Indices&Evidence&Ready&Selected&SelectedOwner&Release&Reach&Memory&Thread&Claims).
 assert(Extent:extent=Z.of_nat(carry_site_lanes _ _ _ _ _ site))by(exact(independent_candidate_extent_origin target session bound rows columns site _ _ _
   (independent_front_coordinate_origin _ _ _ _ _ _ _ front))).
 destruct(actual_owned_capacity_initial_metadata _ _ _ _ _ _ _ _ _ Owned)as[Valid[Settings Rest]].
 assert(Width:Z.of_nat(carry_site_lanes _ _ _ _ _ site)=dimensions_volume(launch_block(settings_shape(collective_settings(prepared_initial invocation))))).
 { rewrite Settings;change(Z.of_nat(carry_site_lanes _ _ _ _ _ site)=dimensions_volume(launch_block shape));rewrite Shape;unfold independent_candidate_shape,dimensions_volume;cbn[launch_block dim_x dim_y dim_z];lia. }
 assert(Block:In block(map context_block(collective_owners(collective_threads(prepared_initial invocation))))).
 { change(In(context_block owner)(map context_block(collective_owners(collective_threads(prepared_initial invocation)))));apply in_map;exact OwnerMember. }
 assert(Originals:forall result,In result results->nth_error(collective_threads(prepared_initial invocation))(capacity_result_index result)=Some(capacity_result_original result)).
 { intros result Member;exact(proj1(proj2(proj1(Forall_forall _ _)Evidence result Member))). }
 destruct(actual_covered_capacity_has_lane_order(prepared_initial invocation)results block(carry_site_lanes _ _ _ _ _ site) Valid Width Block
   ltac:(intros index Range;rewrite Indices;apply in_seq;lia)Originals)as[ordered[Order Count]].
 destruct(actual_independent_released_block_words target session bound rows columns site source candidate names input focus invocation call fuel
   row column_entry observation results ordered released partial flag Caller Prepared Row Column Evidence Order Claims)
   as[raws[Raws[Values[PartialWords FlagWords]]]].
 pose proof(actual_owned_boolean_static_contexts settings declarations(owned_candidate_scratch _ _ _ plan)(input_caller input)realization
   (baseline_barriers(selected_contract target))(decoded_body(decoded_function_region kernel))parameters(input_values input)(session_schema _ session)
   (independent_source_arguments _ _ _ _ _ _ _ focus)initial_facts syntax extent entry(prepared_initial invocation)Attached Owned)as Statics.
 destruct(proj1(Forall_forall _ _)Statics(capacity_result_original selected)(nth_error_In _ _(Originals selected Selected)))
   as[Bound[Scope[Y[Z[Stable[Views[PartialDense[FlagDense More]]]]]]]].
 change(dense_owned_word_access(source_contract_index target)(source_contract_memory target)(capacity_result_owner selected)
   (collective_memory(prepared_initial invocation))(partial(context_block(capacity_result_owner selected)))extent)in PartialDense.
 change(dense_owned_word_access(source_contract_index target)(source_contract_memory target)(capacity_result_owner selected)
   (collective_memory(prepared_initial invocation))(flag(context_block(capacity_result_owner selected)))extent)in FlagDense.
 change(capacity_result_owner selected=owner)in SelectedOwner.
 rewrite SelectedOwner,Extent in PartialDense,FlagDense.
 pose proof(actual_collective_reachable_initialized_extension _ _ Reach)as Extension.
 exists schedule,waiting,events,results,selected,released,publication,ordered,raws.
 split;[exact Run|];split;[exact Release|];split;[exact Evidence|];split;[exact Indices|];split;[exact Selected|];split;[exact SelectedOwner|];
 split;[exact Reach|];split;[exact Thread|];split;[exact Order|];split;[exact Raws|];split;[exact Values|];split.
 - eapply dense_owned_word_access_initialized_extension;[exact PartialDense|exact Extension].
 - split;[eapply dense_owned_word_access_initialized_extension;[exact FlagDense|exact Extension]|split;[exact PartialWords|exact FlagWords]].
Qed.
End ConstructedRelease.

End OutputProfile.
