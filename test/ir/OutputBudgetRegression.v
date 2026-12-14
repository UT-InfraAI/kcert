From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.machine Require Import CompactMemory.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Analyses Require Import base.InitializationEvidence.
From Kcert.Framework Require Import SourceApi SourcePass.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Framework Require Import NumericalExecutionHandle.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression ExecutionEvidenceRegression.
From Kcert.Numerics.registry Require Import NestedExecutionGateway.
From Kcert.Core Require Import OutputBudgetApi.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope list_scope.
Definition actual_projected_budget values entries evidence :=match awq_intake with
 |Some(existT _ session current)=>
 match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>let context:=initialized_halfdot_context _ _ _ initialized in
 match numerical_execution_api_output_budgets context
 (initialized_exact_execution_handle _ _ _ initialized current)values entries evidence with
 |Some budgets=>Some(map(fun b=>(output_budget_contribution b,output_budget_limit b))budgets)
 |None=>None end|None=>None end|None=>None end.
Example zero_reduction_projects_every_active_output :
 actual_projected_budget evidence_active_values evidence_entries evidence_caller=Some(repeat(0,0)16).
Proof. vm_compute;reflexivity. Qed.
Example empty_batch_projects_no_output :
 actual_projected_budget awq_values evidence_entries evidence_caller=Some[].
Proof. vm_compute;reflexivity. Qed.
Example exact_stage_budget_uses_original_count_and_norm :
 actual_projected_budget(firstn 5 awq_values++[ScalarBinding(Bits Index 1);ScalarBinding(Bits Index 1)])
 evidence_entries evidence_caller=Some(repeat(0,dot_output_budget DotFP16 1 0)16).
Proof. vm_compute;reflexivity. Qed.
Example missing_original_input_bytes_refuse_projection :
 actual_projected_budget evidence_active_values(compact_entries evidence_missing_input_compact)
 (compact_initialization_evidence evidence_missing_input_compact)=None.
Proof. vm_compute;reflexivity. Qed.
Example out_of_domain_caller_refuses_projection :
 actual_projected_budget(firstn 5 awq_values++[ScalarBinding(Bits Index 257);ScalarBinding(Bits Index 1)])
 evidence_entries evidence_caller=None.
Proof. vm_compute;reflexivity. Qed.
