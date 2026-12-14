(** Native emission of a stage [contraction.tf32_mma_gemm_epilogue [grid, W]] produced (#1343): the guard-free
    single-pass TF32 GEMM epilogue kernel with GroupNorm moment partials (emit/Tf32MmaGemmPartialsPlan.v,
    selected by emit/Tf32MmaGemmPartialsPlan.v). The stage keeps its serial two-nest source, so the request's
    [grid] and [W] are passed here; the plan exists only when the source is the checked two-nest source at width [W],
    the value premises cover A and B, and the contract separates P from every other pointer argument. Every other
    stage keeps its emission. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.plans Require Import Tf32MmaGemmPartialsPlan.
From Kcert.Emit Require Import NormalizedPrinter Tf32MmaCompositePrinter Tf32MmaEpilogueCompositePrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy
 SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata.
Import ListNotations.

(** The requested width, when it is admitted. *)
Definition tmp_request_width_nat (width:Z) : nat :=
  if (Z.eqb width 16 || Z.eqb width 32 || Z.eqb width 64)%bool then Z.to_nat width else 0%nat.

Definition source_api_emit_native_bounds_tf32_mma_gemm_partials target session (handle:source_handle target session)
  include_noalias (premises:list value_premise) (grid width:Z) : tmc_label * option string :=
  print_contract_bounds_module_checked_with_tf32_partials_composite premises (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (source_contract_index target) include_noalias (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle))
    (session_schema _ session) grid (tmp_request_width_nat width) (stage_source _ _ _ _ _ handle).

Theorem tpc_emit_proved : forall target session handle include_noalias premises grid width out,
  source_api_emit_native_bounds_tf32_mma_gemm_partials target session handle include_noalias premises grid width = (TmcAsyncSyncProved, out) ->
  exists function pplan header body c text,
    tmc_one_function (stage_source _ _ _ _ _ handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tmpc_cfg_of pplan (normalized_block_arguments header) = Some c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (stage_source _ _ _ _ _ handle).
Proof.
  intros target session handle include_noalias premises grid width out H.
  destruct (print_contract_bounds_module_checked_with_tf32_partials_composite_proved _ _ _ _ _ _ _ _ _ _ _ H)
    as (function & pplan & header & body & c & text & One & Fb & Cfg & Gate & Out & _).
  exists function, pplan, header, body, c, text; repeat split; assumption.
Qed.

Section Partials.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition tracked_emit_native_bounds_tf32_mma_gemm_partials (handle:tracked_execution_handle context) include_noalias
  (premises:list value_premise) (grid width:Z) : tmc_label * option string :=
  print_contract_bounds_module_checked_with_tf32_partials_composite premises (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (source_contract_index target) include_noalias (tracked_native_parameters context handle)
    (session_schema _ session) grid (tmp_request_width_nat width) (tracked_execution_source context handle).

Theorem tracked_tpc_emit_proved : forall handle include_noalias premises grid width out,
  tracked_emit_native_bounds_tf32_mma_gemm_partials handle include_noalias premises grid width = (TmcAsyncSyncProved, out) ->
  exists function pplan header body c text,
    tmc_one_function (tracked_execution_source context handle) = Some function /\
    function_body function = NormalizedRegion header body /\
    tmpc_cfg_of pplan (normalized_block_arguments header) = Some c /\
    tmc_gateb c (Tf32MmaComposite.tc_kernel c) = true /\
    out = print_normalized_module_scoped_packets_using_function (fun _ => Some text) (tracked_execution_source context handle).
Proof.
  intros handle include_noalias premises grid width out H.
  destruct (print_contract_bounds_module_checked_with_tf32_partials_composite_proved _ _ _ _ _ _ _ _ _ _ _ H)
    as (function & pplan & header & body & c & text & One & Fb & Cfg & Gate & Out & _).
  exists function, pplan, header, body, c, text; repeat split; assumption.
Qed.
End Partials.
