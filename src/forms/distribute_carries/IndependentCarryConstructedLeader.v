(** Construct an actual active block all the way to the literal output store.
    Exact caller view, FP16 bits, and address arguments come from the source. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMemoryTotality RuntimeBinding RuntimeMemory RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext LaunchCoverage StaticAttributions StaticScratch AttributedInvocation ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import InputContract.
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
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus ReadonlyOutputPhase.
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
Section ConstructedLeader.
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

Lemma independent_exact_array_published:forall lanes iw cfg memory view raws,
 length raws=lanes->
 (forall lane raw,nth_error raws lane=Some raw->initialized_word cfg memory(view_allocation view)(4*Z.of_nat lane)raw/\
   value_well_formed iw(Bits(Integer W32)raw))->
 published_dense_word_array iw cfg memory view(Z.of_nat lanes).
Proof.
 intros lanes iw cfg memory view raws Count Words index Range.
 assert(Bound:(Z.to_nat index<length raws)%nat)by(rewrite Count;lia).
 destruct(nth_error raws(Z.to_nat index))as[raw|]eqn:Raw.
 - destruct(Words _ _ Raw)as[Word Valid];exists raw;split;[rewrite Z2Nat.id in Word by lia;exact Word|exact Valid].
 - apply nth_error_None in Raw;lia.
Qed.
Lemma independent_one_array_published:forall lanes iw cfg memory view,
 (forall lane,(lane<lanes)%nat->initialized_word cfg memory(view_allocation view)(4*Z.of_nat lane)1)->
 published_dense_word_array iw cfg memory view(Z.of_nat lanes).
Proof.
 intros lanes iw cfg memory view Words index Range;exists 1;split.
 - specialize(Words(Z.to_nat index)ltac:(lia));rewrite Z2Nat.id in Words by lia;exact Words.
 - destruct iw;vm_compute;intuition discriminate.
Qed.

Lemma independent_partial_reads_primitive:forall ids view fresh index,
 forallb primitive_instruction(independent_partial_read_program view fresh index ids)=true.
Proof.
 induction ids as[|id following IH];intros view fresh index;
   cbn[independent_partial_read_program forallb capture_index_constant primitive_instruction];[reflexivity|apply IH].
Qed.

Theorem actual_independent_source_block_reaches_store:forall row column_entry
 (observation:independent_source_column_observation target session bound rows columns site source candidate names input focus row column_entry),
 serial_source_contract _ _ _ _(session_admission _ session)input->
 owned_source_prepare target source(session_selector _ session)shape preparation input=Returned invocation->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 exists schedule waiting events selected released publication parent store_parent final view arguments raw offset store_remaining,
 run_trace schedule(prepared_initial invocation)=Returned(waiting,events)/\
 traced_action(ReleaseBlock(capacity_result_index selected))waiting=Returned(released,[PublicationEvent publication])/\
 reachable_collective(prepared_initial invocation)released/\
 let physical:=thread_context(collective_thread(capacity_result_original selected))in
 let continuation:=ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)parent)FinishThread in
 capacity_result_owner selected={|context_block:=Z.to_N(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry);context_thread:=0%N|}/\
 check_bound_launch_context(settings_limits settings)shape physical=Returned tt/\
 nth_error(collective_threads released)(capacity_result_index selected)=Some(nonwaiting_thread physical 1
   (ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication selected)FinishThread))/\
 thread_execution(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
   (ThreadRunning ReturnExit[](protocol_post syntax)(capacity_result_publication selected)FinishThread)(collective_memory released)
   (ThreadRunning YieldExit[](RegionDo(StoreInstruction(independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data))
      (RegionEnd YieldExit[]))store_parent continuation)(collective_memory released)/\
 argument_view(input_values input)(readonly_output_position coordinates)=Some view/\
 view_element view=owned_output_storage/\
 store_parent(independent_reduction_view data)=Some(FloatingMemrefBinding owned_output_format view)/\
 store_parent(independent_reduction_value data)=Some(FloatingBinding(FloatBits owned_output_format raw))/\
 lookup_scalars store_parent(independent_reduction_indices data)=Returned arguments/\
 floating_raw_valid owned_output_format raw/\
 resolve_memref_access(source_contract_index target)view arguments=Returned offset/\
 eval_runtime_memref_store(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (source_entry_before column_entry)(FloatingMemrefBinding owned_output_format view)arguments(FloatingBinding(FloatBits owned_output_format raw))=
   Returned(source_entry_after column_entry)/\
 eval_region_in_context store_remaining(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
   YieldExit[](RegionDo(StoreInstruction(independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data))
     (RegionEnd YieldExit[]))store_parent(collective_memory released)=Returned([],final)/\
 step_thread(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
   (ThreadRunning YieldExit[](RegionDo(StoreInstruction(independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data))
     (RegionEnd YieldExit[]))store_parent continuation)(collective_memory released)=
   Returned(ThreadRunning YieldExit[](RegionEnd YieldExit[])store_parent continuation,final)/\
 thread_execution(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
   (ThreadRunning YieldExit[](RegionEnd YieldExit[])store_parent continuation)final ThreadFinished final.
Proof.
 intros row column_entry observation Caller Prepared Row Column.
 destruct(actual_independent_source_block_releases target session bound rows columns site source candidate names input focus invocation call fuel
   row column_entry observation Caller Prepared Row Column(Nat.le_refl _))
   as(schedule&waiting&events&results&selected&released&publication&ordered&raws&Run&Release&Evidence&Indices&Selected&Owner&Reach&Thread&Order&
      Count&Values&PartialDense&FlagDense&Words&Flags).
 pose(physical:=thread_context(collective_thread(capacity_result_original selected))).
 pose(block:=Z.to_N(source_entry_index(focused_source_row_entry row)*columns+source_entry_index column_entry)).
 assert(SelectedEvidence:evidence selected)by(rewrite Forall_forall in Evidence;apply Evidence;exact Selected).
 destruct(actual_independent_retained_context target session bound rows columns site source candidate input focus invocation call fuel selected SelectedEvidence)
   as[Bound[Scope Context]].
 assert(PartialAccess:dense_owned_word_access(source_contract_index target)(source_contract_memory target)(physical_access_context physical)
   (collective_memory released)(partial block)(Z.of_nat(carry_site_lanes _ _ _ _ _ site))).
 { change(dense_owned_word_access(source_contract_index target)(source_contract_memory target)(capacity_result_owner selected)
     (collective_memory released)(partial block)(Z.of_nat(carry_site_lanes _ _ _ _ _ site)));rewrite Owner;exact PartialDense. }
 assert(FlagAccess:dense_owned_word_access(source_contract_index target)(source_contract_memory target)(physical_access_context physical)
   (collective_memory released)(flag block)(Z.of_nat(carry_site_lanes _ _ _ _ _ site))).
 { change(dense_owned_word_access(source_contract_index target)(source_contract_memory target)(capacity_result_owner selected)
     (collective_memory released)(flag block)(Z.of_nat(carry_site_lanes _ _ _ _ _ site)));rewrite Owner;exact FlagDense. }
 pose(guard_fuel:=N.to_nat(contextual_prefix_budget _ _ _ _(postrelease_prefix_certificate _ _ _ _ dispatch))).
 destruct(actual_independent_post_entry target session bound rows columns site source candidate names input focus invocation call fuel
   row column_entry observation selected released guard_fuel Row Column SelectedEvidence Owner Reach PartialAccess
   (independent_exact_array_published _ _ _ _ _ _ Count Words)FlagAccess
   (independent_one_array_published _ _ _ _ _ Flags)(Nat.le_refl _))
   as[guard_remaining[parent[Guard[Model[Shared[View Entry]]]]]].
 destruct(actual_independent_leader_reduction target session bound rows columns site source candidate names input focus reduction_entry
   row column_entry observation(settings_limits settings)physical parent(collective_memory released)(partial block)raws
   Scope Context Model Shared View PartialAccess Count Values Words)
   as(leader_fuel&final&read_remaining&loaded&worker_remaining&worker_parent&source_remaining&source_parent&
      Leader&Reads&Loaded&WorkerPrefix&WorkerStore&SourcePrefix&SourceStore&ValueEqual&IndexEqual&Initialized).
 destruct(actual_independent_store_operands target session bound rows columns site source candidate names input focus row column_entry observation
   (PhysicalContext(settings_limits settings)physical)parent(collective_memory released)leader_fuel read_remaining loaded worker_remaining worker_parent source_remaining source_parent
   Caller Row Column Shared Reads WorkerPrefix SourcePrefix SourceStore ValueEqual IndexEqual)
   as(view&arguments&raw&offset&Argument&Element&SourceView&WorkerView&SourceValue&WorkerValue&SourceIndices&WorkerIndices&Valid&Resolved&Stored).
 exists schedule,waiting,events,selected,released,publication,parent,worker_parent,final,view,arguments,raw,offset,worker_remaining.
 split;[exact Run|];split;[exact Release|];split;[exact Reach|];split;[exact Owner|];split;[exact Bound|];split;[exact Thread|];split.
 - eapply thread_execution_trans;[exact Entry|].
   unfold independent_expected_leader.
   eapply thread_execution_trans.
   + eapply actual_primitive_prefix_control;[|exact Context|exact Reads].
     unfold independent_leader_partial_reads;apply independent_partial_reads_primitive.
   + pose proof(independent_front_reduction_checked _ _ _ _ _ _ _ front)as Checked.
     rewrite(independent_reduction_syntax _ _ _ Checked);unfold independent_reduction_source.
     eapply actual_primitive_prefix_control;[|exact Context|exact WorkerPrefix].
     apply forallb_forall;intros instruction Member.
     apply pure_history_instruction_is_primitive.
     pose proof(independent_reduction_pure _ _ _ Checked)as Pure;apply forallb_forall with(x:=instruction)in Pure;assumption.
 - split;[exact Argument|];split;[exact Element|];split;[exact WorkerView|];split;[exact WorkerValue|];split;[exact WorkerIndices|].
   split;[exact Valid|];split;[exact Resolved|];split;[exact Stored|];split;[exact WorkerStore|];split.
   + destruct(actual_region_instruction_then_tail _ _ _ _ _ _ _ _ _ _ _ _ WorkerStore)
       as(rest&stored&written&Fuel&Store&End).
     assert(Same:stored=worker_parent)by(eapply successful_source_store_environment;exact Store);subst stored.
     assert(Memory:written=final).
     { symmetry;eapply actual_no_memory_void_region_execution with(root:=RegionEnd YieldExit[]);[reflexivity|exact End]. }
     subst written.
     change(eval_instruction_in_context(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
       rest(eval_region_in_context rest(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical))
       (StoreInstruction(independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data))
       worker_parent(collective_memory released)=Returned(worker_parent,final))in Store.
     change(step_thread(source_contract_index target)(source_contract_memory target)(PhysicalContext(settings_limits settings)physical)
       (ThreadRunning YieldExit[](RegionDo(StoreInstruction(independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data))
         (RegionEnd YieldExit[]))worker_parent
         (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)parent)FinishThread))
       (collective_memory released)=Returned(ThreadRunning YieldExit[](RegionEnd YieldExit[])worker_parent
         (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)parent)FinishThread),final)).
     rewrite(step_thread_primitive_correspondence(source_contract_index target)(source_contract_memory target)
       (PhysicalContext(settings_limits settings)physical)YieldExit[]
       (StoreInstruction(independent_reduction_view data)(independent_reduction_value data)(independent_reduction_indices data))
       (RegionEnd YieldExit[])worker_parent
       (ResumeBranch(contextual_value_parent ReturnExit[][](postrelease_following _ _ _ _ dispatch)parent)FinishThread)
       (collective_memory released)rest(eval_region_in_context rest(source_contract_index target)(source_contract_memory target)
         (PhysicalContext(settings_limits settings)physical))eq_refl Context),Store;reflexivity.
   + eapply actual_canonical_post_following_finishes;[exact Scope|exact Context|exact Model|exact Initialized].
Qed.
End ConstructedLeader.

End OutputProfile.
