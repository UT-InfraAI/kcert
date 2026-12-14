(** Operational admission follows from shared launch laws and original caller facts. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory Memref LaunchContext ThreadStep Interleaving Barrier Trace AccessEvents
 Progress CollectiveRank OperationalConfluence OperationalFork PhaseAdmission Ordering MemoryTotality.
From Kcert.Analyses Require Import memory.InferredWriteOrigins execution.InferredReadWriteFrames prefix.InferredPrefixCursor readonly.ReadonlyViewInference execution.IterationControl prefix.PendingPrefixInitialization scheduling.PendingOwnerQueue scheduling.ThreadFragmentContext.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredReadWriteFramesRegression InferredPrefixCursorRegression
 PendingReleaseFrameRegression PrefixTrailQueueRegression BarrierCutAdmissionRegression PendingPrefixInitializationRegression.
From Kcert.Analyses Require Import fusion.FusedLaunchAdmission fusion.FusedParticipantAccess fusion.FusedExecutionInitialization fusion.FusedExecutionRelation execution.InferredReadEvents correspondence.CallerEventHeaders fusion.FusedLaunchParticipants collective.SourceAlignedPrefixPool.
From Kcert.Test.ir Require Import FusedLaunchParticipantsRegression FusedExecutionRelationRegression FramedFusionLaunchRegression.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module C:=InferredPrefixCursorRegression.
Module R:=PendingReleaseFrameRegression.
Module Q:=PrefixTrailQueueRegression.
Module A:=BarrierCutAdmissionRegression.
Module J:=PendingPrefixInitializationRegression.
Module T:=FusedLaunchParticipantsRegression.
Module E:=FusedExecutionRelationRegression.
Module M:=FramedFusionLaunchRegression.
Definition shared_candidate_admission(certificate:phase_source_certificate T.candidate_state):operational_source_certificate T.candidate_state.
Proof.
 eapply checked_fused_operational_admission with(parameters:=I.io_parameters)(schema:=I.io_schema)(values:=I.io_values)
 (entries:=I.io_entries)(owned:=[1]%nat)(root:=Q.single_publication_root)(origin:=C.cursor_origin)(settings:=R.release_settings)
 (initial_memory:=I.io_owned_memory)(cut:=T.source_state)(source_events:=[Q.single_publication_event])(initial:=T.candidate_state)
 (before:=T.candidate_state)(prefix:=[AdvanceThread 1])(full_root:=E.candidate_root).
 - exact certificate.
 - constructor.
 - exact E.original_prefix_run.
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - exact E.initial_cut_uniform.
 - exact E.initial_cut_heads.
 - reflexivity.
 - reflexivity.
 - exact E.complete_candidate_control_frames.
 - reflexivity.
 - reflexivity.
 - exists T.source_state,[Q.single_publication_event];exact E.complete_initial_relation.
 - exact(source_positive _ (phase_operational _ certificate)).
 - exact(source_valid _ (phase_operational _ certificate)).
Defined.
Example every_reachable_frontier_is_derived_from_source_admission:
 forall(certificate:phase_source_certificate T.candidate_state)state,
 reachable_collective T.candidate_state state->frontier_nonconflicting state.
Proof. intros certificate state Reach;exact(source_independent_frontier _ (shared_candidate_admission certificate)state Reach). Qed.
Example candidate_completion_uses_the_constructed_admission:
 forall(certificate:phase_source_certificate T.candidate_state)schedule state events,
 maximal_finite_execution T.candidate_state schedule state events->collective_finished state.
Proof. intros certificate;eapply admitted_maximal_run_finished;exact(shared_candidate_admission certificate). Qed.
Example a_prefix_store_is_classified_as_a_pending_source_event:
 (T.prefix_source=T.prefix_candidate/\pending_owner_queue(participant_owner T.prefix_candidate)[Q.single_publication_event]=[])\/
 inferred_read_event_origin I.io_parameters I.io_values[]Q.single_publication_event\/
 (In Q.single_publication_event[Q.single_publication_event]/\event_mode Q.single_publication_event=WriteAccess).
Proof.
 eapply fused_participant_access_class with(parameters:=I.io_parameters)(schema:=I.io_schema)(values:=I.io_values)(entries:=I.io_entries)
 (owned:=[1]%nat)(root:=Q.single_publication_root)(origin:=C.cursor_origin)(settings:=R.release_settings)(initial:=I.io_owned_memory)
 (memory:=I.io_owned_memory).
 - exact I.io_contract_valid.
 - exact C.cursor_parameters.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - exact T.actual_store_prefix_belongs_to_the_common_relation.
 - split;[apply memory_initialized_extension_refl|apply ReadonlyFixedViews.fixed_views_memory_agree_refl].
 - vm_compute;reflexivity.
Qed.
Definition caller_read_event:=access_event F.fusion_owner ReadAccess 0(F.fusion_allocation GlobalDomain 7)0 Store32(Bits(Integer W32)7)[7;0;0;0].
Lemma actual_caller_read:traced_runtime_memref_load Index64 F.fusion_config F.fusion_owner I.io_owned_memory
 (MemrefBinding(F.fusion_view 0 GlobalSpace))[Bits Index 0]=Returned(ScalarBinding(Bits(Integer W32)7),caller_read_event).
Proof. vm_compute;reflexivity. Qed.
Lemma actual_caller_read_origin:inferred_read_event_origin I.io_parameters I.io_values[0]%nat caller_read_event.
Proof.
 eapply checked_traced_read_event_origin with(schema:=I.io_schema)(entries:=I.io_entries)(environment:=I.io_environment)(id:=0%nat)
 (iw:=Index64)(cfg:=F.fusion_config)(memory:=I.io_owned_memory)(context:=F.fusion_owner).
 - exact I.io_contract_valid.
 - exact I.io_parameter_environment.
 - reflexivity.
 - left;reflexivity.
 - reflexivity.
 - exact actual_caller_read.
Qed.
Example actual_caller_read_and_global_write_use_checked_allocation_ranges:~byte_conflict caller_read_event I.io_global_event.
Proof.
 eapply checked_original_caller_read_write_nonconflicting with(iw:=Index64)(cfg:=F.fusion_config)(parameters:=I.io_parameters)
 (schema:=I.io_schema)(values:=I.io_values)(entries:=I.io_entries)(reads:=[0]%nat)(writes:=[6]%nat)
 (initial:=I.io_owned_memory)(first_memory:=I.io_owned_memory)(second_memory:=I.io_owned_memory).
 - exact I.io_contract_valid.
 - reflexivity.
 - reflexivity.
 - exact I.io_owned_caller_allocations_present.
 - apply memory_initialized_extension_refl.
 - apply memory_initialized_extension_refl.
 - exact(proj1(traced_runtime_load_faithful _ _ _ _ _ _ _ _ actual_caller_read)).
 - exact(proj1(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ I.mixed_trace_global_store_completes)).
 - exact actual_caller_read_origin.
 - right;exists 6%nat,1%nat,(F.fusion_view 2 GlobalSpace);repeat split;try reflexivity;left;reflexivity.
Qed.
Example writes_to_the_read_parameter_fail_the_finite_checker:
 inferred_read_write_separationb I.io_parameters I.io_schema[0]%nat[0]%nat=false.
Proof. reflexivity. Qed.
Example completed_two_block_paths_construct_the_complete_initial_relation:exists trails schedule cut,
 run_trace schedule A.cut_initial=Returned(cut,map MemoryEvent(concat trails))/\
 fused_execution_relation I.io_parameters I.io_values[1]%nat C.cursor_root C.cursor_origin R.release_settings A.cut_memory cut(concat trails)
 cut(initial_pending_publications trails)A.cut_initial.
Proof.
 destruct J.actual_prefixes_supply_the_initialization_paths as[trails Paths].
 assert(Equal:prefix_store_trails_equal trails trails).
 { clear Paths;induction trails;constructor;auto. }
 destruct(checked_fused_execution_initialization I.io_parameters I.io_schema I.io_values I.io_entries[1]%nat C.cursor_root C.cursor_origin
  R.release_settings A.cut_memory M.retained_frame(R.release_context 0)M.framed_plans M.framed_plans J.initialization_final_memory
  trails trails A.cut_initial A.cut_initial I.io_contract_valid C.cursor_parameters(proj1 C.cursor_finite_checks)
  (proj1(proj2 C.cursor_finite_checks))(proj2(proj2 C.cursor_finite_checks))M.framed_memory_contains_the_original_callers Paths Paths Equal
  M.framed_physical_entries M.framed_physical_entries(proj1 M.framed_live_boundaries)(proj1 M.framed_live_boundaries)
  (proj2 M.framed_live_boundaries)M.actual_participant_frames J.physical_prefix_owners_are_distinct
  eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)as[schedule[cut[Shape[Run[Relation Inputs]]]]].
 exists trails,schedule,cut;split;assumption.
Qed.
