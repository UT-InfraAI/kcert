(** * Selected tpu_v5e core integer and scalar floating-point contract assembly.
    Assembles [tpu_v5e_default_target] and [tpu_v5e_floating_default_target]
    with [no_target_capabilities "tpu_v5e"] (preventing any CUDA emitter
    activation) plus conservative initial BF16 MXU and VPU approximation
    envelopes. *)

From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMode FloatingCompute FloatingUnary.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Trace Ordering ReadFrom.
From Kcert.Spec.target Require Import Launch Barrier MemoryLayout Visibility Resources Floating
  Capabilities Baseline MmaEnvelope TpuVpuApprox.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Limits Launch Resources Capabilities.
Open Scope string_scope.

Definition tpu_v5e_memory_layout : memory_layout :=
  {| layout_index_width := Index64;
     layout_byte_order := LittleEndian;
     layout_global_pointer_width := Index64;
     layout_workgroup_pointer_width := Index64;
     layout_private_pointer_width := Index64;
     layout_alignment := fun width => Z.of_nat (storage_bytes width) |}.

Theorem tpu_v5e_memory_layout_valid : layout_valid tpu_v5e_memory_layout.
Proof. apply check_memory_layout_spec. vm_compute. reflexivity. Qed.

Definition tpu_v5e_memory_layout_contract : memory_layout_contract :=
  {| contract_layout := tpu_v5e_memory_layout;
     contract_layout_valid := tpu_v5e_memory_layout_valid |}.

Theorem tpu_v5e_layout_index_matches_launch :
  layout_index_width tpu_v5e_memory_layout = launch_index_width tpu_v5e_launch_limits.
Proof. reflexivity. Qed.

Definition tpu_v5e_barrier_capabilities : barrier_capabilities :=
  {| block_barrier_supported := true;
     barrier_workgroup_visibility := true;
     barrier_global_visibility := true |}.

Theorem tpu_v5e_barrier_capabilities_consistent :
  barrier_capabilities_satisfy tpu_v5e_barrier_capabilities.
Proof. repeat split; reflexivity. Qed.

Definition tpu_v5e_visibility_contract : visibility_contract.
Proof.
  refine {| admitted_visibility := causal_visibility |}.
  - intros. assumption.
  - apply sequential_visibility_causal.
Defined.

Definition tpu_v5e_floating_rounding rounding : bool :=
  match rounding with
  | NearestEven => true
  | _ => false
  end.

Definition tpu_v5e_floating_arithmetic_mode format rounding : bool :=
  match format with
  | Binary32 | BFloat16 => tpu_v5e_floating_rounding rounding
  | Binary16 | Float8E5M2 | Float8E4M3FN => false
  end.

Definition tpu_v5e_floating_conversion_width width : bool :=
  match width with W1 => false | _ => true end.

Definition tpu_v5e_floating_unary_mode
    format (_ : floating_compute_unary_operation) mode : bool :=
  match format, mode with
  | Binary32, NearestEven => true
  | _, _ => false
  end.

Definition tpu_v5e_floating_capabilities : floating_capabilities :=
  {| floating_format_supported := fun format =>
       match format with
       | Binary32 | BFloat16 => true
       | Binary16 | Float8E5M2 | Float8E4M3FN => false
       end;
     floating_arithmetic_mode_supported := tpu_v5e_floating_arithmetic_mode;
     floating_narrowing_mode_supported := tpu_v5e_floating_rounding;
     floating_integer_mode_supported := fun format mode =>
       negb (floating_format_eqb format BFloat16) && tpu_v5e_floating_rounding mode;
     floating_conversion_width_supported := tpu_v5e_floating_conversion_width;
     floating_unary_mode_supported := tpu_v5e_floating_unary_mode;
     floating_packed_half_supported := false;
     floating_bf16_binary_supported := true;
     floating_bf16_fma_supported := true;
     floating_bf16_conversion_supported := true;
     floating_fp8_extend_supported := false;
     floating_fp8_truncate_supported := false;
     floating_hardware_approx_supported := false;
     floating_hopper_unary_supported := false |}.

Definition tpu_v5e_baseline_contract : baseline_contract :=
  {| baseline_floating := None;
     baseline_vector_transport := None;
     baseline_launch := tpu_v5e_launch_limits;
     baseline_launch_valid := tpu_v5e_launch_limits_well_formed;
     baseline_layout := tpu_v5e_memory_layout_contract;
     baseline_index_matches := tpu_v5e_layout_index_matches_launch;
     baseline_barriers := tpu_v5e_barrier_capabilities;
     baseline_barriers_valid := tpu_v5e_barrier_capabilities_consistent;
     baseline_visibility := tpu_v5e_visibility_contract;
     baseline_resources := tpu_v5e_resource_limits;
     baseline_resource_limits_valid := tpu_v5e_resource_limits_valid;
     baseline_capabilities := tpu_v5e_capabilities |}.

Definition tpu_v5e_floating_baseline_contract : baseline_contract :=
  {| baseline_floating := Some tpu_v5e_floating_capabilities;
     baseline_vector_transport := None;
     baseline_launch := tpu_v5e_launch_limits;
     baseline_launch_valid := tpu_v5e_launch_limits_well_formed;
     baseline_layout := tpu_v5e_memory_layout_contract;
     baseline_index_matches := tpu_v5e_layout_index_matches_launch;
     baseline_barriers := tpu_v5e_barrier_capabilities;
     baseline_barriers_valid := tpu_v5e_barrier_capabilities_consistent;
     baseline_visibility := tpu_v5e_visibility_contract;
     baseline_resources := tpu_v5e_resource_limits;
     baseline_resource_limits_valid := tpu_v5e_resource_limits_valid;
     baseline_capabilities := tpu_v5e_capabilities |}.

Definition tpu_v5e_selection (device : string) : target_selection :=
  {| selection_fragment := "gpu-core-int/v1";
     selection_profile := "tpu_v5e-core-int/v1";
     selection_architecture := "tpu_v5e";
     selection_device := device;
     selection_backend := "mosaic-tpu";
     selection_abi := "mosaic-mlir/v1";
     selection_recipe := "xla-mosaic-tpu/v1" |}.

Definition tpu_v5e_floating_selection (device : string) : target_selection :=
  {| selection_fragment := "gpu-core-scalar-fp/v1";
     selection_profile := "tpu_v5e-core-scalar-fp/v1";
     selection_architecture := "tpu_v5e";
     selection_device := device;
     selection_backend := "mosaic-tpu";
     selection_abi := "mosaic-mlir/v1";
     selection_recipe := "xla-mosaic-tpu/v1" |}.

Lemma tpu_v5e_resource_restriction_reflexive :
  resource_restriction tpu_v5e_resource_limits tpu_v5e_resource_limits.
Proof. repeat split; apply Z.le_refl. Qed.

Definition tpu_v5e_default_target (device : string) : baseline_target :=
  {| selected_identity := tpu_v5e_selection device;
     selected_contract := tpu_v5e_baseline_contract;
     selected_device_resources := tpu_v5e_resource_limits;
     selected_device_resources_valid := tpu_v5e_resource_limits_valid;
     selected_device_restricts := tpu_v5e_resource_restriction_reflexive |}.

Definition tpu_v5e_floating_default_target (device : string) : baseline_target :=
  {| selected_identity := tpu_v5e_floating_selection device;
     selected_contract := tpu_v5e_floating_baseline_contract;
     selected_device_resources := tpu_v5e_resource_limits;
     selected_device_resources_valid := tpu_v5e_resource_limits_valid;
     selected_device_restricts := tpu_v5e_resource_restriction_reflexive |}.

(** Conservative initial BF16 -> FP32 systolic MXU envelope for TPU v5e
    (128x128 MXU, 130 rounding allowances, FP32 min-normal flush noise). *)
Definition tpu_v5e_bf16_mxu_params : mma_envelope_parameters.
Proof.
  refine {| mma_inner_dimension := 128%nat;
            mma_denominator := (2^23)%Z;
            mma_flush_noise := (2^140)%Z;
            mma_rounding_allowances := 130%nat |};
    vm_compute; discriminate || reflexivity.
Defined.

(** Conservative initial VPU approximation domain & relative error envelopes
    for TPU v5e/v6e. *)
Definition tpu_vpu_params : tpu_vpu_profile_params :=
  fun op =>
    match op with
    | TpuVpuExp =>
        {| tpu_lo_num := (-88)%Z; tpu_lo_den := 1%Z;
           tpu_hi_num := 88%Z; tpu_hi_den := 1%Z;
           tpu_rel_err_num := 1%Z; tpu_rel_err_den := 1024%Z |}
    | TpuVpuTanh =>
        {| tpu_lo_num := (-16)%Z; tpu_lo_den := 1%Z;
           tpu_hi_num := 16%Z; tpu_hi_den := 1%Z;
           tpu_rel_err_num := 1%Z; tpu_rel_err_den := 1024%Z |}
    | TpuVpuRsqrt =>
        {| tpu_lo_num := 1%Z; tpu_lo_den := 1000000%Z;
           tpu_hi_num := 1000000%Z; tpu_hi_den := 1%Z;
           tpu_rel_err_num := 1%Z; tpu_rel_err_den := 1024%Z |}
    | TpuVpuRecip =>
        {| tpu_lo_num := 1%Z; tpu_lo_den := 1000000%Z;
           tpu_hi_num := 1000000%Z; tpu_hi_den := 1%Z;
           tpu_rel_err_num := 1%Z; tpu_rel_err_den := 1024%Z |}
    end.

Theorem tpu_vpu_params_valid : forall op, tpu_domain_validb (tpu_vpu_params op) = true.
Proof. destruct op; vm_compute; reflexivity. Qed.

Theorem tpu_v5e_default_target_identity : forall device,
  selection_architecture (selected_identity (tpu_v5e_default_target device)) = "tpu_v5e" /\
  selection_backend (selected_identity (tpu_v5e_default_target device)) = "mosaic-tpu" /\
  selection_abi (selected_identity (tpu_v5e_default_target device)) = "mosaic-mlir/v1" /\
  selection_recipe (selected_identity (tpu_v5e_default_target device)) = "xla-mosaic-tpu/v1".
Proof. intros; repeat split; reflexivity. Qed.
