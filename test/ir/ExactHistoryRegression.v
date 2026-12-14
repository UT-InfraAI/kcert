(** Zero numerical budget and actual exact-stage evidence are separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget FloatingResult.
From Kcert.Spec.problem Require Import PassInterface NumericalObservation.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceProposal.
From Kcert.Framework Require Import SourcePass SourceFamily SourceLaunch SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe SourceNumericalHandle OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression.
From Kcert.Framework Require Import SerialOutcomeUniqueness.
From Kcert.Framework Require Import ExactStageOutcomeTransport.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import TrackedOriginalPolicyStep.
From Kcert.Framework Require Import TrackedExecutionCatalog.
From Kcert.Framework Require Import GuardedFP16ExecutionAssembly.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Example zero_budget_allows_distinct_signed_zero_bits:floating_budget_equivb Binary16 0 0 32768=true.
Proof. vm_compute;reflexivity. Qed.
Example signed_zero_bits_have_different_exact_results:floating_result_equivb Binary16 0 32768=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_budget_allows_distinct_nan_payloads:floating_budget_equivb Binary16 0 32256 32257=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_original_has_retained_exact_tag:=match awq_intake with
 |Some(existT _ session current)=>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1"with
 |Some initialized=>let context:=initialized_halfdot_context awq_target session 64 initialized in
 match tracked_execution_exact context(tracked_from_exact_source context current)with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Example actual_compiler_exact_source_creates_semantic_tag:actual_original_has_retained_exact_tag=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_original_tracked_generation:=match awq_intake with
 |Some(existT _ session current)=>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1"with
 |Some initialized=>let context:=initialized_halfdot_context awq_target session 64 initialized in
 Some(execution_handle_generation context(tracked_execution_core context(tracked_from_exact_source context current)))
 |None=>None end|None=>None end.
Example tag_does_not_change_actual_public_generation:actual_original_tracked_generation=Some 0%nat.
Proof. vm_compute;reflexivity. Qed.
Definition no_pass_parameters:pass_parameters:={|parameter_sites:=[];parameter_integers:=[];parameter_strings:=[]|}.
Definition no_pass_request:pass_request:={|requested_pass:="missing";requested_version:=1;requested_stage:=NormalizedGpuStage;requested_parameters:=no_pass_parameters|}.
Section TypedIdentity.
Context {target:Kcert.Spec.target.Baseline.baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition exact_identity_step(handle:numerical_execution_handle context):exact_execution_step
 (execution_handle_source context handle)(execution_handle_checked context handle):=
 {|exact_execution_source:=execution_handle_source context handle;exact_execution_checked:=execution_handle_checked context handle;
 exact_execution_parameters:=eq_refl;exact_execution_refinement:=execution_stage_refines_refl _ _ _ _(execution_handle_checked context handle)|}.
Example exact_identity_keeps_real_exact_evidence:forall current history,
 tracked_execution_exact context current=Some history ->exists next,
 tracked_execution_exact context(tracked_exact_transition context current(exact_identity_step(tracked_execution_core context current)))=Some next.
Proof. intros current history Tagged;destruct(tracked_exact_transition_retains_real_refinement context current
 (exact_identity_step(tracked_execution_core context current))history Tagged)as[next[Next Exact]];exists next;exact Next. Qed.
Example a_numerical_transition_drops_even_an_existing_exact_tag:forall current,
 tracked_execution_exact context(tracked_numerical_transition context current
 (exact_execution_transition context(tracked_execution_core context current)(exact_identity_step(tracked_execution_core context current))))=None.
Proof. reflexivity. Qed.
Example empty_catalog_refuses_unknown_request:forall current generation,
 apply_tracked_execution_catalog context[]current{|source_proposal_generation:=generation;source_proposal_request:=no_pass_request|}=ExtensionRejected UnknownPass.
Proof. reflexivity. Qed.
Example empty_replay_keeps_initial_handle:
 replay_tracked_execution_catalog context[](initial_tracked_execution_handle context)[]=ExtensionAccepted(initial_tracked_execution_handle context).
Proof. reflexivity. Qed.
End TypedIdentity.
