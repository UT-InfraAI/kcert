(** Native emission of TF32 sessions whose caller contract carries value premises, under the input-range
    precondition (tf32-input-precondition): the selection of [Tf32PremisedEmission] with the guard-free single-pass
    GEMM and phase-convolution kernels in front (emit/Tf32InputRangePrinter.v; the single-pass GEMM prints its
    composite or nothing, #1706 Wave 1). The epilogue and scheduled GEMM entries of the retired
    emit/Tf32MmaGemmPremisedPrinter.v are gone: core/Tf32MmaEpilogueCompositeEmission.v and
    core/Tf32MmaScheduleCompositeEmission.v print those stages. In front of that
    selection, a [contraction.tf32_phase_blocktap] stage with a block-tap plan prints the block-tap kernel
    (emit/Tf32PhaseBlockTapPrinter.v). Sessions without premises keep their emission entries unchanged
    ([print_contract_bounds_module_checked_with_tf32_blocktap_nil]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Emit Require Import Tf32Dispatch.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata SplitTf32SourcePlan.
Import ListNotations.

Section Tf32InputRange.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition tracked_emit_native_bounds_tf32_input_range(handle:tracked_execution_handle context)include_noalias(premises:list value_premise):=
 print_contract_bounds_module_checked_with_tf32_blocktap (t3_targetb target) premises(Some(source_api_native_origin target session))
 (match config_address_width(source_contract_memory target)GlobalDomain with Index32=>32|Index64=>64 end%Z)
 (baseline_vector_transport(selected_contract target))(baseline_floating(selected_contract target))(source_contract_index target)include_noalias
 (tracked_native_parameters context handle)(session_schema _ session)(tracked_execution_source context handle).
End Tf32InputRange.
Definition source_api_emit_native_bounds_tf32_input_range target session (handle:source_handle target session) include_noalias
  (premises:list value_premise) :=
  print_contract_bounds_module_checked_with_tf32_blocktap (t3_targetb target) premises (Some(source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (baseline_vector_transport (selected_contract target))(baseline_floating(selected_contract target)) (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) (stage_source _ _ _ _ _ handle).
