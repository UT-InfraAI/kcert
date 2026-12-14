(** * The H100 TF32 m16n8k8 profile instance of the chain theorems (#577).
    [h100_mma_tf32_native_responds] names the H100 progress premise, the
    instance of [mma_tf32_native_responds_at]. Both it (every probe input
    returned) and [h100_mma_tf32_numerical_conformance]
    (spec/profiles/h100_v0/MmaTf32Numerics.v; zero-or-normal operands since
    #1026) were validated on H100 (#588; docs/TRUST_BOUNDARY.md,
    docs/validation/h100_device_premises/README.md).

    The H100 envelope (eleven allowances per instruction) is admissible for
    both the ordered chains ([tc_profile_admissible]) and the split chains
    ([sg_profile_admissible]), so every profile-parametric TF32 theorem
    ([native_pairs_chain_error_at], [source_api_tf32_mma_refinement_at],
    [source_api_tf32_conv_refinement_at], [source_api_tf32_phase_conv_refinement_at],
    [source_api_split_tf32_refinement_at]) applies at it; test/profiles/H100Profile.v
    instantiates them at the H100 targets. *)
From Stdlib Require Import ZArith.ZArith Lists.List Lia.
Import ListNotations.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.h100_v0 Require Import MmaTf32Numerics.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output Tf32MmaGemmPremiseRange.
Open Scope Z_scope.

Definition h100_mma_tf32_native_responds (native:mma_tf32_dot->Z->Prop) :=
  mma_tf32_native_responds_at h100_mma_tf32_envelope_parameters native.

Theorem h100_tc_profile_admissible : tc_profile_admissible h100_mma_tf32_envelope_parameters.
Proof. split;[reflexivity|split;[unfold tc_norm_limit;lia|vm_compute;discriminate]]. Qed.
Theorem h100_sg_profile_admissible : sg_profile_admissible h100_mma_tf32_envelope_parameters.
Proof. split;[reflexivity|split;[vm_compute;discriminate|vm_compute;discriminate]]. Qed.
(** The H100 envelope is admissible for the guard-free single-pass TF32 GEMM chains (up to 2^16 K positions) as well. *)
Theorem h100_tmf_profile_admissible : tmf_profile_admissible h100_mma_tf32_envelope_parameters.
Proof. split;[reflexivity|split;[vm_compute;discriminate|vm_compute;discriminate]]. Qed.

(** A chain of conforming H100 instructions from a zero seed stays within
    eleven allowances per instruction of the exact sum. *)
Theorem h100_native_pairs_chain_error : forall native pairs final products,
  h100_mma_tf32_numerical_conformance native ->
  native_pairs_chain native pairs 0 final ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  mma_tf32_chain_products pairs=Some products ->
  (List.length pairs<=tc_chain_limit)%nat -> mma_tf32_abs_sum products<=tc_norm_limit ->
  exists final_units,floating_finite_units Binary32 final=Some final_units /\
  Z.abs (mma_tf32_seed_scale*final_units-mma_tf32_sum products)<=
    tc_budget h100_mma_tf32_envelope_parameters (List.length pairs*11) (mma_tf32_abs_sum products).
Proof. exact (native_pairs_chain_error_at h100_mma_tf32_envelope_parameters h100_tc_profile_admissible). Qed.
Theorem h100_native_pairs_chain_exists : forall native pairs products,
  h100_mma_tf32_numerical_conformance native -> h100_mma_tf32_native_responds native ->
  Forall (fun pair=>List.length (fst pair)=8%nat) pairs ->
  mma_tf32_chain_products pairs=Some products ->
  (List.length pairs<=tc_chain_limit)%nat -> mma_tf32_abs_sum products<=tc_norm_limit ->
  exists final,native_pairs_chain native pairs 0 final.
Proof. exact (native_pairs_chain_exists_at h100_mma_tf32_envelope_parameters h100_tc_profile_admissible). Qed.
