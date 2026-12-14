(** Opaque handle adapters project existing data and derive exact metadata from evidence. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceApi SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle.
From Kcert.Core Require Import NumericalExecutionApi ExecutionEvidenceApi.
From Kcert.Framework Require Import TrackedExecutionHistory.
Unset Implicit Arguments.
Section TrackedFacade.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition tracked_execution_is_exact(handle:tracked_execution_handle context):=
 match tracked_execution_exact context handle with Some _=>true|None=>false end.
Definition tracked_execution_source(handle:tracked_execution_handle context):=execution_handle_source context(tracked_execution_core context handle).
Definition tracked_execution_checked(handle:tracked_execution_handle context):=execution_handle_checked context(tracked_execution_core context handle).
Definition tracked_execution_generation(handle:tracked_execution_handle context):=execution_handle_generation context(tracked_execution_core context handle).
Definition tracked_execution_recipe(handle:tracked_execution_handle context):=execution_handle_recipe context(tracked_execution_core context handle).
Definition tracked_execution_api_emit(handle:tracked_execution_handle context):=numerical_execution_api_emit context(tracked_execution_core context handle).
Definition tracked_execution_api_plan(handle:tracked_execution_handle context):=numerical_execution_api_plan context(tracked_execution_core context handle).
Definition tracked_execution_api_input_check_evidence(handle:tracked_execution_handle context)values entries evidence:=
 numerical_execution_api_input_check_evidence context(tracked_execution_core context handle)values entries evidence.
Definition tracked_execution_api_execute_bounded(handle:tracked_execution_handle context)values entries evidence fuel:=
 numerical_execution_api_execute_bounded context(tracked_execution_core context handle)values entries evidence fuel.
Definition tracked_execution_api_resource_check(handle:tracked_execution_handle context)digest receipt:=
 numerical_execution_api_resource_check context(tracked_execution_core context handle)digest receipt.
Definition tracked_execution_api_program(handle:tracked_execution_handle context)digest receipt:=
 numerical_execution_api_program context(tracked_execution_core context handle)digest receipt.
Theorem tracked_exact_metadata_has_semantic_evidence:forall handle,
 tracked_execution_is_exact handle=true ->exists history,tracked_execution_exact context handle=Some history.
Proof. intros handle Exact;unfold tracked_execution_is_exact in Exact;destruct(tracked_execution_exact context handle)as[history|]eqn:Known;
 [exists history;reflexivity|discriminate]. Qed.
Theorem tracked_exact_metadata_after_source:forall current,
 tracked_execution_is_exact(tracked_from_exact_source context current)=true.
Proof. reflexivity. Qed.
Theorem tracked_exact_metadata_after_numerical:forall current transition,
 tracked_execution_is_exact(tracked_numerical_transition context current transition)=false.
Proof. reflexivity. Qed.
Theorem tracked_exact_metadata_after_actual_exact_step:forall current step,
 tracked_execution_is_exact(tracked_exact_transition context current step)=tracked_execution_is_exact current.
Proof. intros;unfold tracked_execution_is_exact;cbn[tracked_exact_transition tracked_execution_exact];destruct(tracked_execution_exact context current);reflexivity. Qed.
Theorem tracked_facade_emission_is_existing_emission:forall handle,
 tracked_execution_api_emit handle=numerical_execution_api_emit context(tracked_execution_core context handle).
Proof. reflexivity. Qed.
Theorem tracked_facade_plan_is_existing_plan:forall handle,
 tracked_execution_api_plan handle=numerical_execution_api_plan context(tracked_execution_core context handle).
Proof. reflexivity. Qed.
Theorem tracked_facade_input_check_is_existing_check:forall handle values entries evidence,
 tracked_execution_api_input_check_evidence handle values entries evidence=
 numerical_execution_api_input_check_evidence context(tracked_execution_core context handle)values entries evidence.
Proof. reflexivity. Qed.
Theorem tracked_facade_bounded_execution_is_existing_execution:forall handle values entries evidence fuel,
 tracked_execution_api_execute_bounded handle values entries evidence fuel=
 numerical_execution_api_execute_bounded context(tracked_execution_core context handle)values entries evidence fuel.
Proof. reflexivity. Qed.
Theorem tracked_facade_resource_check_is_existing_check:forall handle digest receipt,
 tracked_execution_api_resource_check handle digest receipt=numerical_execution_api_resource_check context(tracked_execution_core context handle)digest receipt.
Proof. reflexivity. Qed.
End TrackedFacade.
