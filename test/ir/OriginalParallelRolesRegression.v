(** Actual initialization confirms the finite producer's premises at the
    original caller boundaries, including inactive outputs and full K. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome.
From Kcert.Spec.machine Require Import Interleaving Barrier NormalizedInvocation.
From Kcert.Framework Require Import SourceApi SourceFamily OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Domains.halfdot Require Import OriginalFiniteOwnedEventRoles.
From Kcert.Domains.halfdot Require Import OriginalParallelPreparedEventRoles.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=ProductCap128)).
Local Notation prepare_original_parallel_candidate := (prepare_original_parallel_candidate (product_cap:=ProductCap128)).
Definition actual_prepared_original_parallel_threads count vectors lanes:=match awq_intake with
 |Some(existT _ session _)=>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate awq_target session 64 initialized lanes with
 |Some(existT _ source candidate)=>let values:=List.app(firstn 5 awq_values)[ScalarBinding(Bits Index count);ScalarBinding(Bits Index vectors)]in
 match owned_source_prepare awq_target source(session_selector _ session)(original_parallel_shape _ _ _ initialized lanes)
 (parallel_candidate_preparation _ _ _ _ _ _ candidate)(serial_input values awq_entries)with
 |Returned invocation=>Some(List.length(collective_threads(prepared_initial invocation)))|_=>None end
 |None=>None end|None=>None end|None=>None end.
Example actual_zero_count_and_inactive_caller_has_complete_owned_pool:
 actual_prepared_original_parallel_threads 0 0 32=Some 512%nat.
Proof. vm_compute;reflexivity. Qed.
Example actual_maximum_original_count_caller_has_complete_owned_pool:
 actual_prepared_original_parallel_threads 256 1 32=Some 512%nat.
Proof. vm_compute;reflexivity. Qed.
Example actual_one_lane_original_caller_has_complete_owned_pool:
 actual_prepared_original_parallel_threads 256 1 1=Some 16%nat.
Proof. vm_compute;reflexivity. Qed.
