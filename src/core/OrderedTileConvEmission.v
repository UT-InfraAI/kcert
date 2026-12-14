(** Native emission for handles produced by [contraction.ordered_fp32_conv]
    (#434). Stages stay exact; native emission may select the implicit-GEMM
    FP32 convolution kernel for the requested tile, whose refinement is
    exact. For the 5-integer phase request (#453) it may select the exact
    phase-convolution kernel (emit/OrderedPhaseConvPrinter.v), also exact.
    For the 3-integer Winograd request (#466) it may select the fused FP32
    Winograd F(2x2, 3x3) kernel (emit/WinogradConvPrinter.v), also exact.
    For the 2-integer transpose request (#470) it may select the exact
    NCHW -> NHWC transpose kernel (emit/TransposeTilesPrinter.v).
    Every stage no recipe matches keeps the Winograd selection, the phase
    selection, the tiled GEMM selection and then the existing native emission
    ([tt_print_contract_other], [wq_print_contract_other], [xq_print_contract_other]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Emit Require Import TargetMacroPrinter.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy
 SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata.
Import ListNotations.
Open Scope string_scope.

Definition source_ordered_conv_pass_name : string := "contraction.ordered_fp32_conv".
Definition source_ordered_conv_epilogue_pass_name : string := "contraction.ordered_fp32_conv_epilogue".
Definition source_ordered_conv_tail_pass_name : string := "contraction.ordered_fp32_conv_tail".

Section Tiles.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition tracked_emit_native_bounds_conv_tiles (handle:tracked_execution_handle context) include_noalias (integers:list Z) :=
  print_contract_bounds_module_checked_with_native_origin (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (baseline_vector_transport (selected_contract target)) (baseline_floating (selected_contract target)) (source_contract_index target)
    include_noalias (tracked_native_parameters context handle) (session_schema _ session) (tracked_execution_source context handle).
End Tiles.

Definition source_api_emit_native_bounds_conv_tiles target session (handle:source_handle target session) include_noalias
  (integers:list Z) :=
  print_contract_bounds_module_checked_with_native_origin (Some (source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (baseline_vector_transport (selected_contract target)) (baseline_floating (selected_contract target)) (source_contract_index target)
    include_noalias (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) (stage_source _ _ _ _ _ handle).
