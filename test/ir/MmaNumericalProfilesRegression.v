(** Numeric regressions for the separate sequential MMA complete-output profile. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.problem Require Import NumericalProfiles MmaNumericalProfiles.
From Kcert.Spec.target Require Import MmaNumerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaNumerics.
Import ListNotations.
Open Scope Z_scope.

Example mma_tiles_empty : mma_sequential_tiles 0=0%nat.
Proof. reflexivity. Qed.
Example mma_tiles_partial : mma_sequential_tiles 1=1%nat.
Proof. reflexivity. Qed.
Example mma_tiles_full : mma_sequential_tiles 16=1%nat.
Proof. reflexivity. Qed.
Example mma_tiles_new_partial : mma_sequential_tiles 17=2%nat.
Proof. reflexivity. Qed.
Example mma_tiles_two_fifty_six : mma_sequential_tiles 256=16%nat.
Proof. reflexivity. Qed.

Example mma_output_budget_sixteen_unit : mma_complete_output_budget 16 (2^48)=324168.
Proof. vm_compute;reflexivity. Qed.
Example mma_output_budget_two_fifty_six_unit : mma_complete_output_budget 256 (2^48)=5794754.
Proof. vm_compute;reflexivity. Qed.
Example mma_output_budget_two_fifty_six_dense : mma_complete_output_budget 256 (256*2^48)=1396662181.
Proof. vm_compute;reflexivity. Qed.
Example mma_output_budget_two_fifty_six_zero : mma_complete_output_budget 256 0=340372.
Proof. vm_compute;reflexivity. Qed.
Example mma_output_budget_empty : mma_complete_output_budget 0 (2^48)=0.
Proof. reflexivity. Qed.

Example default_fp16_budget_retained : dot_output_budget DotFP16 16 (2^48)=148027 /\
  dot_output_budget DotFP16 256 (2^48)=2251149 /\ dot_output_budget DotFP16 256 0=138.
Proof. vm_compute;repeat split;reflexivity. Qed.

Example unit_envelope_result_inside_new_profile : floating_budget_equivb Binary16
  (mma_complete_output_budget 16 (2^48)) 15360 15376=true.
Proof. vm_compute;reflexivity. Qed.
Example chained_unit_envelope_result_inside_new_profile : floating_budget_equivb Binary16
  (mma_complete_output_budget 256 (2^48)) 15360 15616=true.
Proof. vm_compute;reflexivity. Qed.
Example dense_envelope_result_inside_new_profile : floating_budget_equivb Binary16
  (mma_complete_output_budget 256 (256*2^48)) 23552 23716=true.
Proof. vm_compute;reflexivity. Qed.
Example zero_envelope_result_inside_new_profile : floating_budget_equivb Binary16
  (mma_complete_output_budget 256 0) 0 5120=true.
Proof. vm_compute;reflexivity. Qed.

Example unit_error_has_no_extra_candidate_rounding : mma_candidate_budget 16 (2^48)=
  mma_half_error a100_mma_half_envelope_parameters (2^48).
Proof. reflexivity. Qed.
Example zero_candidate_budget_still_has_flush_noise : mma_candidate_budget 16 0=311817977807.
Proof. vm_compute;reflexivity. Qed.

Example tile_chain_chunk_consumer : forall tiles norm,
  mma_sequential_tile_budget (S tiles) norm=mma_sequential_tile_budget tiles norm+
    mma_half_error a100_mma_half_envelope_parameters (norm+mma_sequential_tile_budget tiles norm).
Proof. apply mma_sequential_tile_budget_chunk. Qed.

Example per_tile_norm_consumes_prior_seed_error : forall decoded source_initial norm prior,
  Z.abs(mma_half_initial_units decoded-source_initial)<=prior ->
  Z.abs source_initial+fold_right (fun term rest=>Z.abs term+rest) 0 (mma_half_product_units decoded)<=norm ->
  mma_half_norm decoded<=norm+prior.
Proof. intros;eapply mma_tile_norm_with_prior_error;eassumption. Qed.

Example sequential_tile_consumer : forall tiles norm input decoded actual units source_initial,
  decode_mma_half_dot a100_mma_half_envelope_parameters input=Some decoded ->
  mma_half_output_envelope a100_mma_half_envelope_parameters input actual ->
  floating_finite_units Binary16 actual=Some units ->
  Z.abs(mma_half_initial_units decoded-source_initial)<=mma_sequential_tile_budget tiles norm ->
  Z.abs source_initial+fold_right (fun term rest=>Z.abs term+rest) 0 (mma_half_product_units decoded)<=norm ->
  Z.abs(16777216*units-(source_initial+fold_right Z.add 0 (mma_half_product_units decoded)))<=
    mma_sequential_tile_budget (S tiles) norm.
Proof. apply mma_sequential_tile_error. Qed.

Example finite_endpoint_consumer : forall count norm ideal reference actual source_units candidate_units,
  (0<count)%nat ->0<=norm ->
  floating_raw_valid Binary16 reference ->floating_raw_valid Binary16 actual ->
  floating_finite_units Binary16 reference=Some source_units ->
  floating_finite_units Binary16 actual=Some candidate_units ->
  Z.abs(16777216*source_units-ideal)<=dot_stored_budget DotFP32 count norm ->
  Z.abs(16777216*candidate_units-ideal)<=mma_candidate_budget count norm ->
  floating_budget_equiv Binary16 (mma_complete_output_budget count norm) reference actual.
Proof. apply mma_finite_endpoint_budget. Qed.

Example empty_preserves_actual_bits : forall norm raw,
  floating_raw_valid Binary16 raw ->
  floating_budget_equiv Binary16 (mma_complete_output_budget 0 norm) raw raw.
Proof. apply mma_empty_output_exact. Qed.

From Kcert.Spec.target Require Import MmaEnvelope MmaBFloatNumerics.
From Kcert.Analyses.numerics Require Import BFloatDot ReassociatedFmaChains.
From Kcert.Analyses.ordered_gemm Require Import BFloatDotRecipe.
From Kcert.Numerics.output Require Import BFloatDotNativeRefinement.
Require Kcert.Spec.profiles.h100_v0.MmaBFloatNumerics.

Example bf16_mma_decodes_accumulator_and_product_units :
  decode_mma_dot bf16_mma_spec bf16_mma_k16_parameters
    {|mma_left:=1::repeat 0 15;mma_right:=1::repeat 0 15;mma_accumulator:=1|} =
  Some {|mma_initial_units:=2^117;mma_product_units:=1::repeat 0 15|}.
Proof. vm_compute; reflexivity. Qed.

Example bf16_mma_guard_refuses_finite_operands_whose_product_overflows :
  mma_guardb bf16_mma_spec bf16_mma_k16_parameters
    {|mma_left:=0x7F00::repeat 0 15;mma_right:=0x4000::repeat 0 15;mma_accumulator:=0|}=false.
Proof. vm_compute; reflexivity. Qed.

Example bf16_mma_guard_accepts_seed_and_product :
  let input := {|mma_left:=0x3F80::repeat 0 15;mma_right:=0x3F80::repeat 0 15;mma_accumulator:=0x3F800000|} in
  mma_guardb bf16_mma_spec bf16_mma_k16_parameters input=true /\
  mma_output_check bf16_mma_spec bf16_mma_k16_parameters input 0x40000000=true /\
  mma_output_check bf16_mma_spec bf16_mma_k16_parameters input 0x3F800000=false.
Proof. vm_compute; auto. Qed.

Example bf16_k16_native_result_within_source_budget :
  let ones := repeat 0x3F80 16 in
  bf16_serial_dot ones ones = 0x41800000 /\
  bf16_checked_mma_dot ones ones 0x41800001 = 0x41800001 /\
  floating_budget_equivb Binary32 (bf16_checked_mma_budget ones ones)
    (bf16_serial_dot ones ones) 0x41800001 = true.
Proof. vm_compute; auto. Qed.

Example bf16_k16_unsafe_product_keeps_source_result :
  let lhs := 1 :: repeat 0 15 in
  let rhs := 0x0080 :: repeat 0 15 in
  bf16_mma_tile_products lhs rhs = None /\
  bf16_checked_mma_dot lhs rhs 0x3F800000 = bf16_serial_dot lhs rhs /\
  bf16_checked_mma_budget lhs rhs = 0.
Proof. vm_compute; auto. Qed.

(** An A100 [mma.sync] result 28 times over the budget, from
    docs/validation/mma_edge_operands (#1648). The last right operand is the
    smallest subnormal. The zero-or-normal guard refuses the dot, so the A100
    gives it no budget. The [bf16_mma_spec] guard and the parallel schedules
    still accept it. *)
Example bf16_a100_guard_refuses_subnormal_operand :
  let lhs := [0x06ff; 0x2b7f; 0xe37f; 0xcd7f; 0xa3ff; 0x657f; 0x19ff; 0x0f7f; 0xdeff; 0x607f; 0xe47f; 0x39ff; 0x8f7f; 0xc5ff; 0xaf7f; 0xf580] in
  let rhs := [0xe37f; 0xbe7f; 0x86ff; 0x9cff; 0xc67f; 0x04ff; 0xd07f; 0xdaff; 0x8aff; 0x09ff; 0x857f; 0x307f; 0xda7f; 0xa3ff; 0xba7f; 0x0001] in
  let input := {|mma_left:=lhs;mma_right:=rhs;mma_accumulator:=0|} in
  mma_guardb bf16_mma_spec bf16_mma_k16_parameters input = true /\
  mma_output_check bf16_mma_spec bf16_mma_k16_parameters input 0xb2ffff00 = false /\
  mma_guardb bf16_mma_normal_spec bf16_mma_k16_parameters input = false /\
  bfloat_dot_cell_budget bf16_mma_normal_spec BFloatMma lhs rhs = None /\
  bfloat_dot_cell_budget bf16_mma_spec BFloatMma lhs rhs <> None /\
  bfloat_dot_cell_budget bf16_mma_normal_spec BFloatLinear lhs rhs <> None.
Proof. vm_compute; repeat split; discriminate. Qed.

(** The same dot on Hopper: the [h100@v0] premise and the budget of the MMA
    schedule use the zero-or-normal guard too (#1648). *)
Example bf16_h100_premise_excludes_subnormal_operands :
  Kcert.Spec.profiles.h100_v0.MmaBFloatNumerics.h100_wgmma_bf16_numerical_conformance =
    mma_numerical_conformance bf16_mma_normal_spec bf16_mma_k16_parameters.
Proof. reflexivity. Qed.

Example bf16_not_subnormal_boundary :
  map bf16_not_subnormalb [0; 0x8000; 1; 0x7F; 0x807F; 0x80; 0x8080; 0x7F7F] =
  [true; true; false; false; false; true; true; true].
Proof. reflexivity. Qed.

Example bf16_parallel_join_with_cancellation :
  let lhs := [0x3F80; 0x3380; 0xBF80; 0] in
  let rhs := repeat 0x3F80 4 in
  let linear := JoinNode (JoinNode (JoinNode (JoinLeaf 0) (JoinLeaf 1)) (JoinLeaf 2)) (JoinLeaf 3) in
  let balanced := JoinNode (JoinNode (JoinLeaf 0) (JoinLeaf 2)) (JoinNode (JoinLeaf 1) (JoinLeaf 3)) in
  bf16_serial_dot lhs rhs = 0 /\
  bf16_checked_parallel_dot lhs rhs (fun i => i) linear = 0 /\
  bf16_checked_parallel_dot lhs rhs (fun i => i) balanced = 0x33800000 /\
  floating_budget_equivb Binary32 (bf16_checked_parallel_budget lhs rhs)
    (bf16_serial_dot lhs rhs) (bf16_checked_parallel_dot lhs rhs (fun i => i) balanced) = true.
Proof. vm_compute; auto. Qed.

(** Profile-parameterized H100 FP16 MMA budget (19 rounding allowances). *)
Require Kcert.Spec.profiles.h100_v0.MmaNumerics.

Example h100_mma_budget_exceeds_a100_by_extra_allowance :
  mma_complete_output_budget 16 (2^48) < h100_mma_complete_output_budget 16 (2^48) /\
  h100_mma_candidate_budget 16 (2^48) =
    mma_half_error Kcert.Spec.profiles.h100_v0.MmaNumerics.h100_mma_half_envelope_parameters (2^48).
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example h100_tile_chain_chunk_consumer : forall tiles norm,
  h100_mma_sequential_tile_budget (S tiles) norm =
    h100_mma_sequential_tile_budget tiles norm +
    mma_half_error Kcert.Spec.profiles.h100_v0.MmaNumerics.h100_mma_half_envelope_parameters
      (norm + h100_mma_sequential_tile_budget tiles norm).
Proof. apply h100_mma_sequential_tile_budget_chunk. Qed.
