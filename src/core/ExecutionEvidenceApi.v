(** Evidence-backed execution for both existing and compiler-owned stages.
    Initialization evidence is checked data. Bounded reference execution keeps
    the existing fuel behavior and uses the proved owned execution scheduler. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory Invocation NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import base.ContractInitialization base.InitializationEvidence.
From Kcert.Framework Require Import SourceAdmission SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi SourceStageApi OwnedSourceStage OwnedStageProgram OwnedStageRepresentation.
From Kcert.Core Require Import OwnedStageApi.
From Kcert.Framework Require Import SourceNumericalPolicy NumericalBudgetRecipe SourceNumericalContext NumericalExecutionHandle.
From Kcert.Core Require Import NumericalExecutionApi.
Import ListNotations.
Unset Implicit Arguments.

Definition execution_stage_api_input_check_evidence target source selector schema
 (stage:checked_execution_stage target source selector schema) values entries evidence :=
 check_input_contract_evidence (source_contract_index target) (source_contract_memory target)
  (map snd (execution_stage_parameters _ _ _ _ stage)) schema values entries evidence && caller_globalsb entries.
Theorem execution_stage_evidence_checked_caller : forall target source selector schema stage values entries evidence,
 execution_stage_api_input_check_evidence target source selector schema stage values entries evidence=true ->
 execution_stage_api_input_check target source selector schema stage values entries=true.
Proof.
 intros target source selector schema stage values entries evidence Checked.
 unfold execution_stage_api_input_check_evidence in Checked;apply andb_true_iff in Checked as [Input Globals].
 unfold execution_stage_api_input_check;apply andb_true_iff;split;[|exact Globals].
 apply check_input_contract_spec;eapply checked_input_contract_evidence;exact Input.
Qed.
Definition execution_stage_api_execute_evidence target source selector schema stage values entries evidence :=
 if execution_stage_api_input_check_evidence target source selector schema stage values entries evidence
 then execution_stage_api_run target source selector schema stage values entries else Unsupported "source caller contract".
Theorem execution_stage_evidence_execute_bridge : forall target source selector schema stage values entries evidence final,
 execution_stage_api_execute_evidence target source selector schema stage values entries evidence=Returned([],final) ->
 execution_stage_api_execute target source selector schema stage values entries=Returned([],final).
Proof.
 intros target source selector schema stage values entries evidence final Executed.
 unfold execution_stage_api_execute_evidence in Executed.
 destruct (execution_stage_api_input_check_evidence _ _ _ _ _ _ _ _) eqn:Checked;[|discriminate].
 unfold execution_stage_api_execute;rewrite (execution_stage_evidence_checked_caller _ _ _ _ _ _ _ _ Checked);exact Executed.
Qed.
Theorem execution_stage_evidence_execute_outcome : forall target source selector schema stage values entries evidence final,
 execution_stage_api_execute_evidence target source selector schema stage values entries evidence=Returned([],final) ->
 execution_stage_outcome target source selector schema stage (serial_input values entries)
  (caller_result (serial_input values entries) final).
Proof. intros;eapply execution_stage_api_outcome;eapply execution_stage_evidence_execute_bridge;exact H. Qed.
Definition execution_stage_api_execute_bounded target source selector schema
 (stage:checked_execution_stage target source selector schema) values entries evidence fuel :=match stage with
 | ExistingExecutionStage previous=>source_stage_api_execute_bounded _ _ _ _ previous values entries evidence fuel
 | OwnedExecutionStage _ _ _ _ _=>execution_stage_api_execute_evidence target source selector schema stage values entries evidence
 end.
Theorem execution_stage_existing_evidence_check : forall target source selector schema previous values entries evidence,
 execution_stage_api_input_check_evidence target source selector schema (ExistingExecutionStage previous) values entries evidence=
 source_stage_api_input_check_evidence target source selector schema previous values entries evidence.
Proof. reflexivity. Qed.
Theorem execution_stage_existing_bounded_execute : forall target source selector schema previous values entries evidence fuel,
 execution_stage_api_execute_bounded target source selector schema (ExistingExecutionStage previous) values entries evidence fuel=
 source_stage_api_execute_bounded target source selector schema previous values entries evidence fuel.
Proof. reflexivity. Qed.
Theorem execution_stage_bounded_execute_outcome : forall target source selector schema stage values entries evidence fuel final,
 execution_stage_api_execute_bounded target source selector schema stage values entries evidence fuel=Returned([],final) ->
 execution_stage_outcome target source selector schema stage (serial_input values entries)
  (caller_result (serial_input values entries) final).
Proof.
 intros target source selector schema [previous|original original_selector previous shape owned] values entries evidence fuel final Executed.
 - apply source_stage_api_bounded_outcome with (evidence:=evidence)(fuel:=fuel);exact Executed.
 - apply execution_stage_evidence_execute_outcome with (evidence:=evidence);exact Executed.
Qed.

Section Numerical.
Context {target:Kcert.Spec.target.Baseline.baseline_target} {session:source_session target}
 {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
  (session_schema _ session) (session_admission _ session)}
 {relations:source_numerical_context_relations} (context:source_numerical_context target session policy relations).
Definition numerical_execution_api_input_check_evidence (handle:numerical_execution_handle context) values entries evidence :=
 execution_stage_api_input_check_evidence target (execution_handle_source context handle) (session_selector _ session) (session_schema _ session)
  (execution_handle_checked context handle) values entries evidence.
Definition numerical_execution_api_execute_evidence (handle:numerical_execution_handle context) values entries evidence :=
 execution_stage_api_execute_evidence target (execution_handle_source context handle) (session_selector _ session) (session_schema _ session)
  (execution_handle_checked context handle) values entries evidence.
Definition numerical_execution_api_execute_bounded (handle:numerical_execution_handle context) values entries evidence fuel :=
 execution_stage_api_execute_bounded target (execution_handle_source context handle) (session_selector _ session) (session_schema _ session)
  (execution_handle_checked context handle) values entries evidence fuel.
Theorem numerical_execution_api_evidence_checked_caller : forall handle values entries evidence,
 numerical_execution_api_input_check_evidence handle values entries evidence=true ->
 execution_stage_callers _ _ _ _ (ExistingExecutionStage(SerialSourceStage(session_admission _ session))) (serial_input values entries).
Proof.
 intros handle values entries evidence Checked.
 apply numerical_execution_api_checked_original_caller with (handle:=handle).
 apply execution_stage_evidence_checked_caller with (evidence:=evidence);exact Checked.
Qed.
Theorem numerical_execution_api_evidence_execute_outcome : forall handle values entries evidence final,
 numerical_execution_api_execute_evidence handle values entries evidence=Returned([],final) ->
 execution_stage_outcome _ _ _ _ (execution_handle_checked context handle) (serial_input values entries)
  (caller_result(serial_input values entries)final).
Proof. intros;eapply execution_stage_evidence_execute_outcome;exact H. Qed.
Theorem numerical_execution_api_bounded_execute_outcome : forall handle values entries evidence fuel final,
 numerical_execution_api_execute_bounded handle values entries evidence fuel=Returned([],final) ->
 execution_stage_outcome _ _ _ _ (execution_handle_checked context handle) (serial_input values entries)
  (caller_result(serial_input values entries)final).
Proof. intros;eapply execution_stage_bounded_execute_outcome;exact H. Qed.
Theorem numerical_execution_api_evidence_model_acceptance : forall handle values entries evidence fuel final,
 numerical_execution_api_input_check_evidence handle values entries evidence=true ->
 source_context_premise context (serial_input values entries) ->
 numerical_execution_api_execute_bounded handle values entries evidence fuel=Returned([],final) ->
 exists reference,execution_stage_outcome _ _ _ _ (ExistingExecutionStage(SerialSourceStage(session_admission _ session)))
  (serial_input values entries)reference /\
  Kcert.Spec.problem.NumericalObservation.budgeted_memory_observation (source_context_order context)
   (source_context_slots context (serial_input values entries))
   (fun slot=>numerical_recipe_value (source_context_limit context) (source_context_of context(serial_input values entries)slot))
   reference (caller_result(serial_input values entries)final).
Proof.
 intros handle values entries evidence fuel final Checked Premise Executed.
 apply numerical_execution_api_acceptance with (handle:=handle).
 - apply numerical_execution_api_evidence_checked_caller with (handle:=handle)(evidence:=evidence);exact Checked.
 - exact Premise.
 - apply numerical_execution_api_bounded_execute_outcome with (evidence:=evidence)(fuel:=fuel);exact Executed.
Qed.
End Numerical.
