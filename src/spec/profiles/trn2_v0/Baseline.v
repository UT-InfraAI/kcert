(** * Selected trn2 (NeuronCore-v3) core integer and scalar floating-point contract assembly.
    Assembles [trn2_default_target] and [trn2_floating_default_target] with
    [no_target_capabilities "nc_v3"] (preventing any CUDA emitter activation)
    plus conservative BF16, OCP FP8 [double_row], and LUT activation envelopes. *)

From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMode FloatingCompute FloatingUnary.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Trace Ordering ReadFrom.
From Kcert.Spec.target Require Import Launch Barrier MemoryLayout Visibility Resources Floating
  Capabilities Baseline MmaEnvelope TrnVectorActivation.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits Launch Resources Capabilities.
Open Scope string_scope.

Definition trn2_memory_layout : memory_layout :=
  {| layout_index_width := Index64;
     layout_byte_order := LittleEndian;
     layout_global_pointer_width := Index64;
     layout_workgroup_pointer_width := Index64;
     layout_private_pointer_width := Index64;
     layout_alignment := fun width => Z.of_nat (storage_bytes width) |}.

Theorem trn2_memory_layout_valid : layout_valid trn2_memory_layout.
Proof. apply check_memory_layout_spec. vm_compute. reflexivity. Qed.

Definition trn2_memory_layout_contract : memory_layout_contract :=
  {| contract_layout := trn2_memory_layout;
     contract_layout_valid := trn2_memory_layout_valid |}.

Theorem trn2_layout_index_matches_launch :
  layout_index_width trn2_memory_layout = launch_index_width trn2_launch_limits.
Proof. reflexivity. Qed.

Definition trn2_barrier_capabilities : barrier_capabilities :=
  {| block_barrier_supported := true;
     barrier_workgroup_visibility := true;
     barrier_global_visibility := true |}.

Theorem trn2_barrier_capabilities_consistent :
  barrier_capabilities_satisfy trn2_barrier_capabilities.
Proof. repeat split; reflexivity. Qed.

Definition trn2_visibility_contract : visibility_contract.
Proof.
  refine {| admitted_visibility := causal_visibility |}.
  - intros. assumption.
  - apply sequential_visibility_causal.
Defined.

Definition trn2_floating_rounding rounding : bool :=
  match rounding with
  | NearestEven => true
  | _ => false
  end.

Definition trn2_floating_arithmetic_mode format rounding : bool :=
  match format with
  | Binary32 | Binary16 | BFloat16 => trn2_floating_rounding rounding
  | Float8E5M2 | Float8E4M3FN => false
  end.

Definition trn2_floating_conversion_width width : bool :=
  match width with W1 => false | _ => true end.

Definition trn2_floating_unary_mode
    format (_ : floating_compute_unary_operation) mode : bool :=
  match format, mode with
  | Binary32, NearestEven => true
  | _, _ => false
  end.

Definition trn2_floating_capabilities : floating_capabilities :=
  {| floating_format_supported := fun format =>
       match format with
       | Binary32 | Binary16 | BFloat16 | Float8E4M3FN | Float8E5M2 => true
       end;
     floating_arithmetic_mode_supported := trn2_floating_arithmetic_mode;
     floating_narrowing_mode_supported := trn2_floating_rounding;
     floating_integer_mode_supported := fun format mode =>
       negb (floating_format_eqb format BFloat16) &&
       negb (floating_format_eqb format Float8E4M3FN) &&
       negb (floating_format_eqb format Float8E5M2) &&
       trn2_floating_rounding mode;
     floating_conversion_width_supported := trn2_floating_conversion_width;
     floating_unary_mode_supported := trn2_floating_unary_mode;
     floating_packed_half_supported := false;
     floating_bf16_binary_supported := true;
     floating_bf16_fma_supported := true;
     floating_bf16_conversion_supported := true;
     floating_fp8_extend_supported := true;
     floating_fp8_truncate_supported := true;
     floating_hardware_approx_supported := false;
     floating_hopper_unary_supported := false |}.

Definition trn2_baseline_contract : baseline_contract :=
  {| baseline_floating := None;
     baseline_vector_transport := None;
     baseline_launch := trn2_launch_limits;
     baseline_launch_valid := trn2_launch_limits_well_formed;
     baseline_layout := trn2_memory_layout_contract;
     baseline_index_matches := trn2_layout_index_matches_launch;
     baseline_barriers := trn2_barrier_capabilities;
     baseline_barriers_valid := trn2_barrier_capabilities_consistent;
     baseline_visibility := trn2_visibility_contract;
     baseline_resources := trn2_resource_limits;
     baseline_resource_limits_valid := trn2_resource_limits_valid;
     baseline_capabilities := trn2_capabilities |}.

Definition trn2_floating_baseline_contract : baseline_contract :=
  {| baseline_floating := Some trn2_floating_capabilities;
     baseline_vector_transport := None;
     baseline_launch := trn2_launch_limits;
     baseline_launch_valid := trn2_launch_limits_well_formed;
     baseline_layout := trn2_memory_layout_contract;
     baseline_index_matches := trn2_layout_index_matches_launch;
     baseline_barriers := trn2_barrier_capabilities;
     baseline_barriers_valid := trn2_barrier_capabilities_consistent;
     baseline_visibility := trn2_visibility_contract;
     baseline_resources := trn2_resource_limits;
     baseline_resource_limits_valid := trn2_resource_limits_valid;
     baseline_capabilities := trn2_capabilities |}.

Definition trn2_selection (device : string) : target_selection :=
  {| selection_fragment := "gpu-core-int/v1";
     selection_profile := "trn2-core-int/v1";
     selection_architecture := "nc_v3";
     selection_device := device;
     selection_backend := "neuron-nki";
     selection_abi := "nki-beta2/v1";
     selection_recipe := "neuronx-cc-auto-cast-none/v1" |}.

Definition trn2_floating_selection (device : string) : target_selection :=
  {| selection_fragment := "gpu-core-scalar-fp/v1";
     selection_profile := "trn2-core-scalar-fp/v1";
     selection_architecture := "nc_v3";
     selection_device := device;
     selection_backend := "neuron-nki";
     selection_abi := "nki-beta2/v1";
     selection_recipe := "neuronx-cc-auto-cast-none/v1" |}.

Lemma trn2_resource_restriction_reflexive :
  resource_restriction trn2_resource_limits trn2_resource_limits.
Proof. repeat split; apply Z.le_refl. Qed.

Definition trn2_default_target (device : string) : baseline_target :=
  {| selected_identity := trn2_selection device;
     selected_contract := trn2_baseline_contract;
     selected_device_resources := trn2_resource_limits;
     selected_device_resources_valid := trn2_resource_limits_valid;
     selected_device_restricts := trn2_resource_restriction_reflexive |}.

Definition trn2_floating_default_target (device : string) : baseline_target :=
  {| selected_identity := trn2_floating_selection device;
     selected_contract := trn2_floating_baseline_contract;
     selected_device_resources := trn2_resource_limits;
     selected_device_resources_valid := trn2_resource_limits_valid;
     selected_device_restricts := trn2_resource_restriction_reflexive |}.

(** Conservative initial BF16 -> FP32 systolic matmul envelope for trn2. *)
Definition trn2_bf16_matmul_params : mma_envelope_parameters.
Proof.
  refine {| mma_inner_dimension := 128%nat;
            mma_denominator := (2^23)%Z;
            mma_flush_noise := (2^140)%Z;
            mma_rounding_allowances := 130%nat |};
    vm_compute; discriminate || reflexivity.
Defined.

(** Conservative initial OCP float8_e4m3fn -> FP32 double_row matmul envelope
    for trn2 (per 128-deep systolic half, K_p <= 256 splits into <= 2 halves). *)
Definition trn2_fp8_double_row_params : mma_envelope_parameters.
Proof.
  refine {| mma_inner_dimension := 128%nat;
            mma_denominator := (2^13)%Z;
            mma_flush_noise := (2^23)%Z;
            mma_rounding_allowances := 130%nat |};
    vm_compute; discriminate || reflexivity.
Defined.

Definition trn2_fp8_double_row_cap_params : mma_envelope_parameters.
Proof.
  refine {| mma_inner_dimension := 128%nat;
            mma_denominator := (2^10)%Z;
            mma_flush_noise := (2^23)%Z;
            mma_rounding_allowances := 130%nat |};
    vm_compute; discriminate || reflexivity.
Defined.

(** Conservative initial LUT activation domain & relative error envelopes for trn2. *)
Definition trn2_lut_params : trn_lut_profile_params :=
  fun op =>
    match op with
    | TrnActExp =>
        {| tde_lo_num := (-88)%Z; tde_lo_den := 1%Z;
           tde_hi_num := 88%Z; tde_hi_den := 1%Z;
           tde_rel_err_num := 1%Z; tde_rel_err_den := 1024%Z |}
    | TrnActTanh =>
        {| tde_lo_num := (-16)%Z; tde_lo_den := 1%Z;
           tde_hi_num := 16%Z; tde_hi_den := 1%Z;
           tde_rel_err_num := 1%Z; tde_rel_err_den := 1024%Z |}
    | TrnActSilu =>
        {| tde_lo_num := (-16)%Z; tde_lo_den := 1%Z;
           tde_hi_num := 16%Z; tde_hi_den := 1%Z;
           tde_rel_err_num := 1%Z; tde_rel_err_den := 1024%Z |}
    | TrnActRsqrt =>
        {| tde_lo_num := 1%Z; tde_lo_den := 1000000%Z;
           tde_hi_num := 1000000%Z; tde_hi_den := 1%Z;
           tde_rel_err_num := 1%Z; tde_rel_err_den := 1024%Z |}
    | TrnActRecipScalar =>
        {| tde_lo_num := 1%Z; tde_lo_den := 1000000%Z;
           tde_hi_num := 1000000%Z; tde_hi_den := 1%Z;
           tde_rel_err_num := 1%Z; tde_rel_err_den := 1024%Z |}
    | TrnActRecipVector =>
        {| tde_lo_num := 1%Z; tde_lo_den := 1000000%Z;
           tde_hi_num := 1000000%Z; tde_hi_den := 1%Z;
           tde_rel_err_num := 1%Z; tde_rel_err_den := 1024%Z |}
    end.

Theorem trn2_lut_params_valid : forall op, tde_validb (trn2_lut_params op) = true.
Proof. destruct op; vm_compute; reflexivity. Qed.

Theorem trn2_default_target_identity : forall device,
  selection_architecture (selected_identity (trn2_default_target device)) = "nc_v3" /\
  selection_backend (selected_identity (trn2_default_target device)) = "neuron-nki" /\
  selection_abi (selected_identity (trn2_default_target device)) = "nki-beta2/v1" /\
  selection_recipe (selected_identity (trn2_default_target device)) = "neuronx-cc-auto-cast-none/v1".
Proof. intros; repeat split; reflexivity. Qed.
