(** * Bind common numerical candidates to actual modeled resources and execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Barrier CollectiveRank NormalizedInvocation Trace AttributedInvocation Progress.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation BaselineSource.
From Kcert.Framework Require Import SourceFamily SourceLaunch OwnedStageRepresentation OwnedStageProgram.
From Kcert.Core Require Import OwnedStageApi.
From Kcert.Framework Require Import NumericalExecutionPass.
From Kcert.Framework Require Import NumericalExecutionRecipe.
Import ListNotations.

Definition numerical_execution_program premise order slots target original selector schema initial
  (candidate:numerical_execution_candidate premise order slots target original selector schema initial) digest receipt :=
  execution_stage_program _ _ _ _ (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ candidate) digest receipt.

Theorem numerical_execution_program_acceptance : forall premise order slots target original selector schema initial
  (candidate:numerical_execution_candidate premise order slots target original selector schema initial) limit digest receipt,
  numerical_execution_candidate_within_limit _ _ _ _ _ _ _ _ candidate limit ->
  execution_stage_request _ _ _ _ (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ candidate) digest receipt=true ->
  forall input actual,source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->
  premise input ->
  extended_program_outcome (numerical_execution_program _ _ _ _ _ _ _ _ candidate digest receipt) input actual ->
  exists reference,source_stage_outcome _ _ _ _ (SerialSourceStage initial) input reference /\
    budgeted_memory_observation order (slots input) (limit input) reference actual.
Proof.
  intros premise order slots target original selector schema initial candidate limit digest receipt Fits Resources input actual Caller Premise Outcome.
  eapply numerical_execution_candidate_acceptance;[exact Fits|exact Caller|exact Premise|].
  apply (proj1 (execution_stage_bind_outcome _ _ _ _ _ digest receipt input actual Resources));exact Outcome.
Qed.

Theorem numerical_execution_program_complete : forall premise order slots target original selector schema initial
  (candidate:numerical_execution_candidate premise order slots target original selector schema initial) digest receipt,
  execution_stage_request _ _ _ _ (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ candidate) digest receipt=true ->
  forall input,source_stage_callers _ _ _ _ (SerialSourceStage initial) input ->
  exists invocation schedule final events,
    extended_program_prepare (numerical_execution_program _ _ _ _ _ _ _ _ candidate digest receipt) input=Returned invocation /\
    extended_program_execute (numerical_execution_program _ _ _ _ _ _ _ _ candidate digest receipt) input
      (collective_variant(prepared_initial invocation))=
      Returned(schedule,(retire_invocation final(input_instances(extended_program_input
        (numerical_execution_program _ _ _ _ _ _ _ _ candidate digest receipt) input)),events)) /\
    collective_finished final.
Proof.
  intros premise order slots target original selector schema initial candidate digest receipt Resources input Caller.
  assert (Current:execution_stage_callers _ _ _ _ (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ candidate) input).
  { apply (proj1 (execution_stage_same_signature _ _ _ _ _
      (ExistingExecutionStage (SerialSourceStage initial))
      (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ candidate)
      (numerical_execution_candidate_parameters _ _ _ _ _ _ _ _ candidate) input));exact Caller. }
  destruct (extended_program_complete_execution _ _
    (execution_stage_bind_family _ _ _ _ _ digest receipt Resources) input Current)
    as [invocation [schedule [final [events [Prepare [Execute [Finished Outcome]]]]]]].
  exists invocation,schedule,final,events;repeat split;assumption.
Qed.

Theorem numerical_execution_api_acceptance : forall premise order slots target original selector schema initial
  (candidate:numerical_execution_candidate premise order slots target original selector schema initial) limit values entries final,
  numerical_execution_candidate_within_limit _ _ _ _ _ _ _ _ candidate limit ->
  premise (serial_input values entries) ->
  execution_stage_api_execute _ _ _ _ (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ candidate)
    values entries=Returned([],final) ->
  exists reference,source_stage_outcome _ _ _ _ (SerialSourceStage initial) (serial_input values entries) reference /\
    budgeted_memory_observation order (slots(serial_input values entries)) (limit(serial_input values entries))
      reference (caller_result(serial_input values entries)final).
Proof.
  intros premise order slots target original selector schema initial candidate limit values entries final Fits Premise Execute.
  assert (Current:execution_stage_callers _ _ _ _ (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ candidate)
    (serial_input values entries)).
  { eapply execution_stage_checked_caller.
    unfold execution_stage_api_execute in Execute.
    destruct(execution_stage_api_input_check _ _ _ _ _ values entries)eqn:Checked;
      [reflexivity|discriminate]. }
  assert (Original:execution_stage_callers _ _ _ _ (ExistingExecutionStage (SerialSourceStage initial))
    (serial_input values entries)).
  { apply (proj2 (execution_stage_same_signature _ _ _ _ _
      (ExistingExecutionStage (SerialSourceStage initial))
      (numerical_execution_candidate_checked _ _ _ _ _ _ _ _ candidate)
      (numerical_execution_candidate_parameters _ _ _ _ _ _ _ _ candidate) (serial_input values entries)));
    exact Current. }
  eapply numerical_execution_candidate_acceptance;[exact Fits|exact Original|exact Premise|].
  eapply execution_stage_api_outcome;exact Execute.
Qed.
