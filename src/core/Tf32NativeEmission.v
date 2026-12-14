(** Native emission for sessions bound to the TF32 policy [a100-tf32-mma/v1]
    (#366). Stages stay exact; only native emission may select the TF32
    tensor-core kernel, whose numerical refinement carries the explicit device
    premise [a100_mma_tf32_numerical_conformance]. The split-TF32 GEMM recipe
    (#433, emit/SplitTf32GemmPrinter.v) is tried after the strided transposed
    (phase) convolution recipe (#442, emit/Tf32PhaseConvPrinter.v), then the
    Conv1d recipe (#366), then the 2D/3D convolution recipe
    (emit/Tf32ConvPrinter.v); every stage no recipe matches keeps the existing
    native emission. On a target with the [wgmma] capability (#581) the TF32
    [wgmma] GEMM recipe (emit/WgmmaTf32GemmPrinter.v) is tried first, and
    with the TMA capabilities the wide [wgmma] kernels before it
    (emit/WgmmaWideGemmPrinter.v, #598), and the pre-split [wgmma] kernel
    before those (emit/WgmmaPresplitGemmPrinter.v, #798), and the direct
    [wgmma] convolution kernel before that (emit/WgmmaConvPrinter.v), and its im2col form with a fused scalar
    epilogue after the plain one (emit/WgmmaConvEpiloguePrinter.v, a stage with an epilogue recipe), and its
    guard-free form with the channel minimum folded into its store after that (emit/WgmmaConvFoldPrinter.v, a stage
    with a fold plan; every other stage prints as before, [wcm_print_module_other]), and the
    pre-split kernel with a fused scalar epilogue before all of them (emit/WgmmaPresplitEpiloguePrinter.v, a stage with
    a pre-split epilogue recipe, which no other kernel selects; #1013); on every
    other target, every A100 target among them, the emission is exactly the
    earlier one ([source_api_emit_native_bounds_tf32_without_wgmma]). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.target Require Import Capabilities Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.plans Require Import Tf32PhaseConvPlan.
From Kcert.Emit Require Import Tf32ConvPlan Tf32Dispatch WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaPresplitGemmPrinter WgmmaConvPrinter WgmmaConvEpiloguePrinter WgmmaConvFoldPrinter WgmmaPresplitEpiloguePrinter WgmmaPhaseStorePrinter WgmmaConvMomentsPlan WgmmaVolumePhaseSlicePrinter.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import TrackedExecutionFacade ExecutionNativeMetadata SplitTf32SourcePlan.
Import ListNotations.
Open Scope string_scope.

Definition source_tf32_mma_policy_name : string := "a100-tf32-mma/v1".
(** TMA staging of the [wgmma] kernel (#585) needs [cp.async.bulk.tensor] and [mbarrier]. *)
Definition source_tf32_wgmma_tma_targetb target :=
  target_capableb capability_tma_bulk_tensor target && target_capableb capability_mbarrier target.
(** The policy binds on a target that declares the TF32 m16n8k8 instruction
    for its architecture and the selected profile among its MMA policy
    profiles (#561). On the A100 contracts this is the former check of the
    profile ["a100-core-scalar-fp/v1"] and the architecture ["sm_80"]. *)
Definition source_tf32_mma_policy_targetb target :=
  target_mma_policy_profileb target && target_capableb capability_tf32_mma_m16n8k8 target.

Section Tf32.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition tracked_emit_native_bounds_tf32(handle:tracked_execution_handle context)include_noalias:=
 if t3_module_requestedb (tracked_execution_source context handle) then None else
 print_contract_bounds_module_checked_with_tf32_wgmma_wide(target_capableb capability_wgmma target)(source_tf32_wgmma_tma_targetb target)(Some(source_api_native_origin target session))
 (match config_address_width(source_contract_memory target)GlobalDomain with Index32=>32|Index64=>64 end%Z)
 (baseline_vector_transport(selected_contract target))(baseline_floating(selected_contract target))(source_contract_index target)include_noalias
 (tracked_native_parameters context handle)(session_schema _ session)(tracked_execution_source context handle).
(** The tensor maps of the direct [wgmma] convolution kernel that [tracked_emit_native_bounds_tf32] prints. *)
Definition tracked_tf32_wgmma_conv_tma_maps(handle:tracked_execution_handle context):=
 contract_bounds_tf32_wgmma_conv_fold_tma_maps(target_capableb capability_wgmma target)(source_tf32_wgmma_tma_targetb target)
 (Some(source_api_native_origin target session))
 (match config_address_width(source_contract_memory target)GlobalDomain with Index32=>32|Index64=>64 end%Z)
 (source_contract_index target)(tracked_native_parameters context handle)(session_schema _ session)(tracked_execution_source context handle).
(** The tensor maps of the TF32 [wgmma] kernel with TMA staging (#585) that
    [tracked_emit_native_bounds_tf32] prints with the contract noalias mask
    (the facts recipe); empty for every other stage and target. *)
Definition tracked_tf32_wgmma_tma_maps(handle:tracked_execution_handle context):=
 contract_bounds_tf32_wgmma_presplit_epilogue_tma_maps(target_capableb capability_wgmma target)(source_tf32_wgmma_tma_targetb target)
 (Some(source_api_native_origin target session))
 (match config_address_width(source_contract_memory target)GlobalDomain with Index32=>32|Index64=>64 end%Z)
 (source_contract_index target)(tracked_native_parameters context handle)(session_schema _ session)(tracked_execution_source context handle).
End Tf32.
Definition source_api_emit_native_bounds_tf32 target session (handle:source_handle target session) include_noalias :=
  if t3_module_requestedb (stage_source _ _ _ _ _ handle) then None else
  print_contract_bounds_module_checked_with_tf32_wgmma_wide(target_capableb capability_wgmma target)(source_tf32_wgmma_tma_targetb target)(Some(source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (baseline_vector_transport (selected_contract target))(baseline_floating(selected_contract target)) (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) (stage_source _ _ _ _ _ handle).

Definition source_api_tf32_wgmma_tma_maps target session (handle:source_handle target session) :=
  contract_bounds_tf32_wgmma_presplit_epilogue_tma_maps(target_capableb capability_wgmma target)(source_tf32_wgmma_tma_targetb target)
    (Some(source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (source_contract_index target)
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) (stage_source _ _ _ _ _ handle).
Definition source_api_tf32_wgmma_conv_tma_maps target session (handle:source_handle target session) :=
  contract_bounds_tf32_wgmma_conv_fold_tma_maps(target_capableb capability_wgmma target)(source_tf32_wgmma_tma_targetb target)
    (Some(source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (source_contract_index target)
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) (stage_source _ _ _ _ _ handle).
Theorem source_api_tf32_wgmma_conv_tma_maps_without_wgmma : forall target session handle,
  target_capableb capability_wgmma target=false -> source_api_tf32_wgmma_conv_tma_maps target session handle=[].
Proof.
  intros target session handle Incapable;unfold source_api_tf32_wgmma_conv_tma_maps;rewrite Incapable;
    apply wcm_tma_maps_without_capabilities;reflexivity.
Qed.
(** Without the [wgmma] capability there are no tensor maps (#585). *)
Theorem source_api_tf32_wgmma_tma_maps_without_wgmma : forall target session handle,
  target_capableb capability_wgmma target=false -> source_api_tf32_wgmma_tma_maps target session handle=[].
Proof. intros target session handle Incapable;unfold source_api_tf32_wgmma_tma_maps;rewrite Incapable;apply wpe_tma_maps_without_capabilities;reflexivity. Qed.
(** Without the [wgmma] capability the TF32 emission is the earlier one (#581). *)
Theorem source_api_emit_native_bounds_tf32_without_wgmma : forall target session handle include_noalias,
  target_capableb capability_wgmma target=false ->
  source_api_emit_native_bounds_tf32 target session handle include_noalias=
  if t3_module_requestedb (stage_source _ _ _ _ _ handle) then None else
  print_contract_bounds_module_checked_with_tf32_phase(Some(source_api_native_origin target session))
    (match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32 | Index64=>64 end%Z)
    (baseline_vector_transport (selected_contract target))(baseline_floating(selected_contract target)) (source_contract_index target) include_noalias
    (checked_parameters _ _ _ _ (stage_checked _ _ _ _ _ handle)) (session_schema _ session) (stage_source _ _ _ _ _ handle).
Proof.
  intros target session handle include_noalias Incapable;unfold source_api_emit_native_bounds_tf32;rewrite Incapable.
  rewrite ww_print_without_capabilities by reflexivity;reflexivity.
Qed.


Definition wci_targetb target := target_capableb capability_wgmma target && source_tf32_wgmma_tma_targetb target.
Definition wci_address_bits target := match config_address_width (source_contract_memory target) GlobalDomain with
  | Index32=>32 | Index64=>64 end%Z.

Definition wci_source_dimensions target session source request :=
  let original:=source_api_native_origin target session in let parameters:=subgroup_origin_parameters original in
  if wci_targetb target then match wci_request_dimensions request with
  | Some dims=>match wci_module_plan (Some original) (wci_address_bits target) (source_contract_index target)
      parameters (session_schema _ session) dims source with Some _=>Some dims | None=>
    let volume:=match parameter_strings request with
      | [mode]=>if String.eqb mode "conv-premised" then
          vps_module_plan (Some original) (wci_address_bits target) (source_contract_index target)
            parameters (session_schema _ session) dims source else None
      | _=>None end in
    match volume with Some _=>Some dims | None=>
      match wcmm_module_plan (Some original) (wci_address_bits target) (source_contract_index target)
        parameters (session_schema _ session) dims source with Some _=>Some dims | None=>None end end end
  | None=>None end else None.

Definition wci_source_maps target session source dims :=
  let original:=source_api_native_origin target session in
  if wci_targetb target then match wci_module_plan (Some original) (wci_address_bits target) (source_contract_index target)
    (subgroup_origin_parameters original) (session_schema _ session) dims source with
  | Some (_,_,plan,recipe)=>wci_tma_maps plan recipe
  | None=>match vps_module_plan (Some original) (wci_address_bits target) (source_contract_index target)
      (subgroup_origin_parameters original) (session_schema _ session) dims source with
    | Some (_,_,plan,_)=>wc_tma_maps (wcep_conv plan)
    | None=>wcmm_module_maps (Some original) (wci_address_bits target) (source_contract_index target)
      (subgroup_origin_parameters original) (session_schema _ session) dims source end end else [].
