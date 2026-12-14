(** Every completed candidate run has a completed source run with exact caller bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory MemoryEquivalence KernelArguments LaunchContext ThreadStep Interleaving Barrier
 StaticScratch StaticAttributions AttributedInvocation NormalizedInvocation Invocation LaunchCoverage Progress OperationalConfluence Trace.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedWholePool coalesce.CoalescedMemoryRelation.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoalescedOwnedPreparation CoalescedPreparedPool.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedCallerProjection.
From Kcert.Framework Require Import CoalescedPreparedSimulation.
Import ListNotations.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable groups:Z.
Variable preparation:checked_coalesced_owned_preparation target source selector shape before groups.
Let after:=cwp_prepared _ _ _ _ _ _ preparation.
Theorem coalesced_prepared_completed_output:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 config_alignment(source_contract_memory target)Store32=4->operational_source_certificate(prepared_initial original_invocation)->
 forall schedule final events,run_trace schedule(prepared_initial parent_invocation)=Returned(final,events)->collective_finished final->
 exists original_schedule original_final original_events,
 run_trace original_schedule(prepared_initial original_invocation)=Returned(original_final,original_events) /\collective_finished original_final /\
 byte_memory_equiv(caller_result input(collective_memory original_final))(caller_result input(collective_memory final)).
Proof.
 intros input original_invocation parent_invocation Original Parent Alignment Certificate schedule final events Run Finished.
 destruct(coalesced_prepared_reachable_simulation _ _ _ _ _ _ preparation _ _ _ Original Parent Alignment Certificate)
 as[pairs[Collected[Layout Simulation]]].
 destruct(Simulation final ltac:(eapply run_trace_reachable;[constructor|exact Run]))as[original_final[Reach[Related Memory]]].
 destruct(reachable_collective_has_trace _ _ Reach)as[original_schedule[original_events OriginalRun]].
 exists original_schedule,original_final,original_events;split;[exact OriginalRun|];split.
 - apply(proj2(coalesced_whole_pool_finished _ _ _ _ _ _ _(cwp_launch _ _ _ _ _ _ preparation)_ _ Related));exact Finished.
 - eapply coalesced_related_caller_result;exact Memory.
Qed.
Theorem coalesced_prepared_retired_output:forall input original_invocation parent_invocation,
 owned_source_prepare _ _ _ _ before input=Returned original_invocation->
 owned_source_prepare _ _ _ _ after input=Returned parent_invocation->
 config_alignment(source_contract_memory target)Store32=4->operational_source_certificate(prepared_initial original_invocation)->
 forall schedule final events,run_trace schedule(prepared_initial parent_invocation)=Returned(final,events)->collective_finished final->
 exists original_schedule original_final original_events,
 run_trace original_schedule(prepared_initial original_invocation)=Returned(original_final,original_events) /\collective_finished original_final /\
 byte_memory_equiv
 (caller_result input(retire_scratch(collective_memory original_final)(invocation_reservations(input_instances(owned_source_input _ _ _ _ before input)))))
 (caller_result input(retire_scratch(collective_memory final)(invocation_reservations(input_instances(owned_source_input _ _ _ _ after input))))).
Proof.
 intros input original_invocation parent_invocation Original Parent Alignment Certificate schedule final events Run Finished.
 destruct(coalesced_prepared_completed_output _ _ _ Original Parent Alignment Certificate _ _ _ Run Finished)
 as[original_schedule[original_final[original_events[OriginalRun[OriginalFinished Equal]]]]].
 exists original_schedule,original_final,original_events;split;[exact OriginalRun|];split;[exact OriginalFinished|];intro id.
 rewrite(owned_source_retirement_caller_projection _ _ _ _ _ _ _ _ _ Original),
 (owned_source_retirement_caller_projection _ _ _ _ _ _ _ _ _ Parent);apply Equal.
Qed.
End Preparation.
