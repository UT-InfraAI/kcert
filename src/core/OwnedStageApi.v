(** * Shared caller checking and execution for explicit stage variants. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence Invocation Progress NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourceStageApi.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import OwnedSourceStage.
From Kcert.Framework Require Import OwnedStageProgram.
From Kcert.Framework Require Import OwnedStageRepresentation.
Import ListNotations.

Definition execution_stage_api_input_check target source selector schema
  (stage:checked_execution_stage target source selector schema)values entries :=
  check_input_contract(source_contract_index target)(source_contract_memory target)
    (map snd(execution_stage_parameters _ _ _ _ stage))schema values entries &&caller_globalsb entries.
Definition execution_stage_api_execute target source selector schema
  (stage:checked_execution_stage target source selector schema)values entries :=
  if execution_stage_api_input_check _ _ _ _ stage values entries
    then execution_stage_api_run _ _ _ _ stage values entries else Unsupported "source caller contract".

Theorem execution_stage_input_check_existing : forall target source selector schema previous values entries,
  execution_stage_api_input_check target source selector schema(ExistingExecutionStage previous)values entries=
    source_stage_api_input_check _ _ _ _ previous values entries.
Proof. reflexivity. Qed.
Theorem execution_stage_execute_existing : forall target source selector schema previous values entries,
  execution_stage_api_execute target source selector schema(ExistingExecutionStage previous)values entries=
    source_stage_api_execute _ _ _ _ previous values entries.
Proof. reflexivity. Qed.

Theorem execution_stage_input_check_owned : forall target original original_selector schema previous source selector shape owned values entries,
  execution_stage_api_input_check target source selector schema(OwnedExecutionStage original original_selector previous shape owned)values entries=
    source_stage_api_input_check _ _ _ _ previous values entries.
Proof.
  intros;unfold execution_stage_api_input_check;cbn[execution_stage_parameters];
    rewrite(owned_stage_parameter_preservation _ _ _ _ _ _ _ _ owned);reflexivity.
Qed.

Theorem execution_stage_checked_caller : forall target source selector schema stage values entries,
  execution_stage_api_input_check target source selector schema stage values entries=true ->
  execution_stage_callers _ _ _ _ stage(serial_input values entries).
Proof.
  intros target source selector schema[previous|original original_selector previous shape owned]values entries Check.
  - rewrite execution_stage_input_check_existing in Check.
    destruct(source_stage_api_checked_input_contract _ _ _ _ previous _ _ Check)as[Contract Globals].
    exists values,entries;split;[reflexivity|split;assumption].
  - rewrite execution_stage_input_check_owned in Check.
    destruct(source_stage_api_checked_input_contract _ _ _ _ previous _ _ Check)as[Contract Globals].
    exists values,entries;split;[reflexivity|split;assumption].
Qed.

Theorem execution_stage_api_total : forall target source selector schema stage values entries,
  execution_stage_api_input_check target source selector schema stage values entries=true ->
  exists memory,execution_stage_api_execute _ _ _ _ stage values entries=Returned([],memory).
Proof.
  intros target source selector schema[previous|original original_selector previous shape owned]values entries Check.
  - rewrite execution_stage_execute_existing;apply source_stage_api_execute_total.
    rewrite <-execution_stage_input_check_existing;exact Check.
  - pose proof(execution_stage_checked_caller _ _ _ _(OwnedExecutionStage original original_selector previous shape owned)
      _ _ Check)as Caller.
    unfold execution_stage_api_execute;rewrite Check;apply execute_owned_stage_total;exact Caller.
Qed.

Lemma caller_result_idempotent_equiv : forall input memory,
  byte_memory_equiv(caller_result input memory)(caller_result input(caller_result input memory)).
Proof. intros input memory id;unfold caller_result;destruct(existsb _ _);[apply(byte_memory_equiv_refl memory id)|exact I]. Qed.

Theorem execution_stage_api_outcome : forall target source selector schema stage values entries memory,
  execution_stage_api_execute target source selector schema stage values entries=Returned([],memory) ->
  execution_stage_outcome _ _ _ _ stage(serial_input values entries)(caller_result(serial_input values entries)memory).
Proof.
  intros target source selector schema[previous|original original_selector previous shape owned]values entries memory Executed.
  - rewrite execution_stage_execute_existing in Executed;apply source_stage_api_execute_outcome;exact Executed.
  - unfold execution_stage_api_execute in Executed;
    destruct(execution_stage_api_input_check _ _ _ _ _ _ _);[|discriminate].
    cbn[execution_stage_api_run]in Executed.
    pose proof(execute_owned_stage_outcome _ _ _ _ _ _ _ _ owned _ _ Executed)as Outcome.
    unfold execute_owned_stage in Executed;
    destruct(owned_stage_prepare _ _ _ _ _ _ _ _ owned(serial_input values entries))as[invocation|r| |r|r]eqn:Initialized;
      cbn[bind_execution]in Executed;try discriminate.
    destruct(BinaryPhaseSchedule.run_binary_phase_schedule _ _)as[[schedule[final events]]|r| |r|r]eqn:Run;
      cbn[bind_execution]in Executed;try discriminate.
    destruct(collective_finishedb final);[|discriminate];inversion Executed;subst memory.
    unfold owned_stage_result_memory in *;eapply owned_stage_outcome_stable;
      [apply caller_result_idempotent_equiv|exact Outcome].
Qed.
