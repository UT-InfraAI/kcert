(** * Selected trn1 (NeuronCore-v2) core integer and scalar floating-point contract assembly.
    Assembles [trn1_default_target] and [trn1_floating_default_target] with
    [no_target_capabilities "nc_v2"] (preventing any CUDA emitter activation)
    plus conservative initial BF16 matmul and LUT activation envelopes to be
    calibrated against live [trn1] litmus sweeps in PR 3. *)

From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingMode FloatingCompute FloatingUnary.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Trace Ordering ReadFrom.
From Kcert.Spec.target Require Import Launch Barrier MemoryLayout Visibility Resources Floating
  Capabilities Baseline MmaEnvelope TrnVectorActivation.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits Launch Resources Capabilities.
Open Scope string_scope.

Definition trn1_memory_layout : memory_layout :=
  {| layout_index_width := Index64;
     layout_byte_order := LittleEndian;
     layout_global_pointer_width := Index64;
     layout_workgroup_pointer_width := Index64;
     layout_private_pointer_width := Index64;
     layout_alignment := fun width => Z.of_nat (storage_bytes width) |}.

Theorem trn1_memory_layout_valid : layout_valid trn1_memory_layout.
Proof. apply check_memory_layout_spec. vm_compute. reflexivity. Qed.

Definition trn1_memory_layout_contract : memory_layout_contract :=
  {| contract_layout := trn1_memory_layout;
     contract_layout_valid := trn1_memory_layout_valid |}.

Theorem trn1_layout_index_matches_launch :
  layout_index_width trn1_memory_layout = launch_index_width trn1_launch_limits.
Proof. reflexivity. Qed.

Definition trn1_barrier_capabilities : barrier_capabilities :=
  {| block_barrier_supported := true;
     barrier_workgroup_visibility := true;
     barrier_global_visibility := true |}.

Theorem trn1_barrier_capabilities_consistent :
  barrier_capabilities_satisfy trn1_barrier_capabilities.
Proof. repeat split; reflexivity. Qed.

Definition trn1_visibility_contract : visibility_contract.
Proof.
  refine {| admitted_visibility := causal_visibility |}.
  - intros. assumption.
  - apply sequential_visibility_causal.
Defined.

Definition trn1_floating_rounding rounding : bool :=
  match rounding with
  | NearestEven => true
  | _ => false
  end.

Definition trn1_floating_arithmetic_mode format rounding : bool :=
  match format with
  | Binary32 | Binary16 | BFloat16 => trn1_floating_rounding rounding
  | Float8E5M2 | Float8E4M3FN => false
  end.

Definition trn1_floating_conversion_width width : bool :=
  match width with W1 => false | _ => true end.

Definition trn1_floating_unary_mode
    format (_ : floating_compute_unary_operation) mode : bool :=
  match format, mode with
  | Binary32, NearestEven => true
  | _, _ => false
  end.

Definition trn1_floating_capabilities : floating_capabilities :=
  {| floating_format_supported := fun format =>
       match format with
       | Binary32 | Binary16 | BFloat16 => true
       | Float8E5M2 | Float8E4M3FN => false
       end;
     floating_arithmetic_mode_supported := trn1_floating_arithmetic_mode;
     floating_narrowing_mode_supported := trn1_floating_rounding;
     floating_integer_mode_supported := fun format mode =>
       negb (floating_format_eqb format BFloat16) && trn1_floating_rounding mode;
     floating_conversion_width_supported := trn1_floating_conversion_width;
     floating_unary_mode_supported := trn1_floating_unary_mode;
     floating_packed_half_supported := false;
     floating_bf16_binary_supported := true;
     floating_bf16_fma_supported := true;
     floating_bf16_conversion_supported := true;
     floating_fp8_extend_supported := false;
     floating_fp8_truncate_supported := false;
     floating_hardware_approx_supported := false;
     floating_hopper_unary_supported := false |}.

Definition trn1_baseline_contract : baseline_contract :=
  {| baseline_floating := None;
     baseline_vector_transport := None;
     baseline_launch := trn1_launch_limits;
     baseline_launch_valid := trn1_launch_limits_well_formed;
     baseline_layout := trn1_memory_layout_contract;
     baseline_index_matches := trn1_layout_index_matches_launch;
     baseline_barriers := trn1_barrier_capabilities;
     baseline_barriers_valid := trn1_barrier_capabilities_consistent;
     baseline_visibility := trn1_visibility_contract;
     baseline_resources := trn1_resource_limits;
     baseline_resource_limits_valid := trn1_resource_limits_valid;
     baseline_capabilities := trn1_capabilities |}.

Definition trn1_floating_baseline_contract : baseline_contract :=
  {| baseline_floating := Some trn1_floating_capabilities;
     baseline_vector_transport := None;
     baseline_launch := trn1_launch_limits;
     baseline_launch_valid := trn1_launch_limits_well_formed;
     baseline_layout := trn1_memory_layout_contract;
     baseline_index_matches := trn1_layout_index_matches_launch;
     baseline_barriers := trn1_barrier_capabilities;
     baseline_barriers_valid := trn1_barrier_capabilities_consistent;
     baseline_visibility := trn1_visibility_contract;
     baseline_resources := trn1_resource_limits;
     baseline_resource_limits_valid := trn1_resource_limits_valid;
     baseline_capabilities := trn1_capabilities |}.

Definition trn1_selection (device : string) : target_selection :=
  {| selection_fragment := "gpu-core-int/v1";
     selection_profile := "trn1-core-int/v1";
     selection_architecture := "nc_v2";
     selection_device := device;
     selection_backend := "neuron-nki";
     selection_abi := "nki-beta2/v1";
     selection_recipe := "neuronx-cc-auto-cast-none/v1" |}.

Definition trn1_floating_selection (device : string) : target_selection :=
  {| selection_fragment := "gpu-core-scalar-fp/v1";
     selection_profile := "trn1-core-scalar-fp/v1";
     selection_architecture := "nc_v2";
     selection_device := device;
     selection_backend := "neuron-nki";
     selection_abi := "nki-beta2/v1";
     selection_recipe := "neuronx-cc-auto-cast-none/v1" |}.

Lemma trn1_resource_restriction_reflexive :
  resource_restriction trn1_resource_limits trn1_resource_limits.
Proof. repeat split; apply Z.le_refl. Qed.

Definition trn1_default_target (device : string) : baseline_target :=
  {| selected_identity := trn1_selection device;
     selected_contract := trn1_baseline_contract;
     selected_device_resources := trn1_resource_limits;
     selected_device_resources_valid := trn1_resource_limits_valid;
     selected_device_restricts := trn1_resource_restriction_reflexive |}.

Definition trn1_floating_default_target (device : string) : baseline_target :=
  {| selected_identity := trn1_floating_selection device;
     selected_contract := trn1_floating_baseline_contract;
     selected_device_resources := trn1_resource_limits;
     selected_device_resources_valid := trn1_resource_limits_valid;
     selected_device_restricts := trn1_resource_restriction_reflexive |}.

(** Conservative initial BF16 -> FP32 systolic matmul envelope for trn1
    (K_p = 128 contraction depth, 130 rounding allowances, FP32 min-normal
    flush noise in units of 2^-266). Initial conservative constants to be
    calibrated in PR 3 against live trn1 litmus sweeps. *)
Definition trn1_bf16_matmul_params : mma_envelope_parameters.
Proof.
  refine {| mma_inner_dimension := 128%nat;
            mma_denominator := (2^23)%Z;
            mma_flush_noise := (2^140)%Z;
            mma_rounding_allowances := 130%nat |};
    vm_compute; discriminate || reflexivity.
Defined.

(** Conservative initial LUT activation domain & relative error envelopes for
    trn1. Initial conservative constants to be calibrated in PR 3 against live
    trn1 litmus sweeps. *)
Definition trn1_lut_params : trn_lut_profile_params :=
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

Theorem trn1_lut_params_valid : forall op, tde_validb (trn1_lut_params op) = true.
Proof. destruct op; vm_compute; reflexivity. Qed.

Theorem trn1_default_target_identity : forall device,
  selection_architecture (selected_identity (trn1_default_target device)) = "nc_v2" /\
  selection_backend (selected_identity (trn1_default_target device)) = "neuron-nki" /\
  selection_abi (selected_identity (trn1_default_target device)) = "nki-beta2/v1" /\
  selection_recipe (selected_identity (trn1_default_target device)) = "neuronx-cc-auto-cast-none/v1".
Proof. intros; repeat split; reflexivity. Qed.
