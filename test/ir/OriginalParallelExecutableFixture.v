(** The full finite constructor accepts the actual retained AWQ source. It
    rejects malformed proposals and preserves the original caller signature. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import StaticAttributions.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization NestedHalfDotSourceFocus.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Framework Require Import OwnedStageRepresentation.
From Kcert.Test.ir Require Import NestedHalfDotContextInitializationRegression.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate.
From Kcert.Domains.halfdot Require Import OriginalParallelOwnedStage.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=ProductCap128)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=ProductCap128)).
Local Notation prepare_original_parallel_candidate := (prepare_original_parallel_candidate (product_cap:=ProductCap128)).
Definition actual_parallel_acceptsb lanes:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate awq_target session 64 initialized lanes with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Definition actual_parallel_static_summary:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>match prepare_original_parallel_candidate awq_target session 64 initialized 32 with
 |Some(existT _ source candidate)=>let syntax:=parallel_candidate_syntax _ _ _ _ _ _ candidate in
 Some(original_parallel_rows _ _ _ initialized,original_parallel_columns _ _ _ initialized,original_parallel_count _ _ _ initialized,
 [protocol_partial_view_id syntax;protocol_flag_view_id syntax;protocol_tid_id syntax;protocol_induction_id syntax;protocol_partial_argument syntax;protocol_validity_argument syntax;protocol_upper_id syntax;protocol_stride_id syntax],
 map(fun declaration=>(attribution_identity declaration,attribution_extents declaration))
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _(parallel_candidate_preparation _ _ _ _ _ _ candidate))))
 |None=>None end|None=>None end|None=>None end.
