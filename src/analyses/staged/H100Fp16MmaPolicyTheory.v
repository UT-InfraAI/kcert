(** * H100 FP16 MMA Policy ([h100-mma-fp16/v1]) Soundness Theory

    Establishes target capability enablement, policy target gating, budget
    separation (19 vs 18 rounding allowances), multi-tile chaining, and
    end-to-end finite output soundness for the ["h100-mma-fp16/v1"] policy on
    [h100@v0] ([sm_90a]), backed by [h100_mma_half_envelope_parameters] and
    [h100_mma_complete_output_budget] in [Kcert.Spec.problem.MmaNumericalProfiles]
    while keeping [Kcert.Framework.SourceNumericalPolicy] backwards-compatible. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Capabilities Baseline MmaNumerics.
From Kcert.Spec.profiles.a100_v0 Require Import Capabilities Baseline MmaNumerics.
From Kcert.Spec.profiles.h100_v0 Require Import Capabilities Baseline MmaNumerics.
From Kcert.Spec.problem Require Import NumericalProfiles MmaNumericalProfiles.
Import ListNotations.
Open Scope Z_scope.

(** ** ["h100-mma-fp16/v1"] policy identity, target gate, and profile-aware budget dispatch *)

Definition h100_mma_fp16_policy_name : string := "h100-mma-fp16/v1"%string.
Definition a100_mma_fp16_policy_name : string := "a100-mma-fp16/v1"%string.

Definition h100_mma_fp16_policy_targetb (target : baseline_target) : bool :=
  String.eqb (selection_profile (selected_identity target)) h100_scalar_fp_profile &&
  target_mma_policy_profileb target &&
  target_capableb capability_f16_mma_m16n8k16 target &&
  String.eqb (selection_architecture (selected_identity target)) h100_architecture.

Definition a100_mma_fp16_policy_targetb (target : baseline_target) : bool :=
  String.eqb (selection_profile (selected_identity target)) a100_scalar_fp_profile &&
  target_mma_policy_profileb target &&
  target_capableb capability_f16_mma_m16n8k16 target &&
  String.eqb (selection_architecture (selected_identity target)) a100_architecture.

Definition mma_fp16_policy_parameters (policy_name : string) : option mma_half_parameters :=
  if String.eqb policy_name a100_mma_fp16_policy_name then Some a100_mma_half_envelope_parameters
  else if String.eqb policy_name h100_mma_fp16_policy_name then Some h100_mma_half_envelope_parameters
  else None.

Definition mma_fp16_policy_complete_budget (policy_name : string) (count : nat) (norm : Z) : option Z :=
  match mma_fp16_policy_parameters policy_name with
  | Some params => Some (mma_complete_output_budget_at params count norm)
  | None => None
  end.

(** ** Capability enablement and target-gate theorems *)

Theorem h100_f16_mma_capability_enabled : forall device,
  target_capableb capability_f16_mma_m16n8k16 (h100_floating_default_target device) = true /\
  target_capableb capability_f16_mma_m16n8k16 (h100_default_target device) = true /\
  capability_selectedb capability_f16_mma_m16n8k16 h100_target_capabilities "sm_80"%string = false.
Proof.
  intros device. repeat split; reflexivity.
Qed.

Theorem h100_mma_fp16_policy_accepts_h100 : forall device,
  h100_mma_fp16_policy_targetb (h100_floating_default_target device) = true.
Proof.
  intros device. reflexivity.
Qed.

Theorem h100_mma_fp16_policy_rejects_a100_and_int : forall device,
  h100_mma_fp16_policy_targetb (a100_floating_default_target device) = false /\
  h100_mma_fp16_policy_targetb (a100_default_target device) = false /\
  h100_mma_fp16_policy_targetb (h100_default_target device) = false /\
  a100_mma_fp16_policy_targetb (h100_floating_default_target device) = false.
Proof.
  intros device. repeat split; reflexivity.
Qed.

Theorem h100_mma_fp16_policy_target_sound : forall target,
  h100_mma_fp16_policy_targetb target = true ->
  selection_profile (selected_identity target) = "h100-core-scalar-fp/v1"%string /\
  selection_architecture (selected_identity target) = "sm_90a"%string /\
  capability_f16_mma_m16n8k16 (target_capabilities_of target) = true /\
  In "h100-core-scalar-fp/v1"%string (capability_mma_policy_profiles (target_capabilities_of target)).
Proof.
  intros target H. unfold h100_mma_fp16_policy_targetb in H.
  rewrite !Bool.andb_true_iff in H.
  destruct H as [[[Hprof Hmma] Hcap] Harch].
  apply String.eqb_eq in Hprof.
  apply String.eqb_eq in Harch.
  apply target_capableb_spec in Hcap as [Hcap_true _].
  apply mma_policy_profileb_spec in Hmma.
  unfold h100_scalar_fp_profile, h100_architecture in *.
  rewrite Hprof in Hmma.
  repeat split; assumption.
Qed.

(** ** Budget dispatch and 19-vs-18 allowance separation *)

Theorem h100_mma_fp16_policy_budget_dispatch : forall count norm,
  mma_fp16_policy_complete_budget "h100-mma-fp16/v1"%string count norm =
    Some (h100_mma_complete_output_budget count norm) /\
  mma_fp16_policy_complete_budget "a100-mma-fp16/v1"%string count norm =
    Some (mma_complete_output_budget count norm).
Proof.
  intros count norm. split; reflexivity.
Qed.

Theorem h100_mma_fp16_budget_dominates_a100 : forall count norm,
  0 <= norm ->
  mma_complete_output_budget count norm <= h100_mma_complete_output_budget count norm.
Proof.
  intros [|count] norm Hnorm; [cbn; lia|].
  unfold mma_complete_output_budget, h100_mma_complete_output_budget,
         mma_complete_output_budget_at.
  apply budget_ceil_mono; [|lia].
  assert (Hacc : mma_candidate_budget_at a100_mma_half_envelope_parameters (S count) norm <=
                 mma_candidate_budget_at h100_mma_half_envelope_parameters (S count) norm).
  { unfold mma_candidate_budget_at, mma_sequential_tile_budget_at, mma_sequential_tiles_at.
    cbn [mma_half_inner_dimension mma_half_rounding_allowances mma_half_denominator
         mma_half_flush_noise a100_mma_half_envelope_parameters h100_mma_half_envelope_parameters Nat.pred].
    apply mma_accumulation_budget_count_monotone; lia. }
  lia.
Qed.

Theorem h100_mma_fp16_budget_strictly_larger_witness :
  mma_complete_output_budget 16%nat (2 ^ 30) < h100_mma_complete_output_budget 16%nat (2 ^ 30).
Proof.
  vm_compute. reflexivity.
Qed.

(** ** Multi-tile chaining under [h100_mma_half_numerical_conformance] *)

Inductive h100_mma_tile_chain (native : mma_half_dot -> Z -> Prop) (norm : Z)
    : nat -> Z -> Z -> Prop :=
| H100ChainZero : forall init_units,
    h100_mma_tile_chain native norm 0%nat (16777216 * init_units) (16777216 * init_units)
| H100ChainStep : forall k input decoded actual units prev_ideal next_ideal,
    h100_mma_tile_chain native norm k prev_ideal (mma_half_initial_units decoded) ->
    mma_half_guardb h100_mma_half_envelope_parameters input = true ->
    decode_mma_half_dot h100_mma_half_envelope_parameters input = Some decoded ->
    native input actual ->
    floating_finite_units Binary16 actual = Some units ->
    Z.abs prev_ideal + fold_right (fun term rest => Z.abs term + rest) 0 (mma_half_product_units decoded) <= norm ->
    next_ideal = prev_ideal + fold_right Z.add 0 (mma_half_product_units decoded) ->
    h100_mma_tile_chain native norm (S k) next_ideal (16777216 * units).

Theorem h100_mma_fp16_tile_chain_sound : forall native norm tiles ideal actual_scaled,
  h100_mma_half_numerical_conformance native ->
  h100_mma_tile_chain native norm tiles ideal actual_scaled ->
  Z.abs (actual_scaled - ideal) <= h100_mma_sequential_tile_budget tiles norm.
Proof.
  intros native norm tiles ideal actual_scaled Hconf Hchain.
  induction Hchain as [init_units
                      |k input decoded actual units prev_ideal next_ideal
                       Hprev IH Hguard Hdec Hnat Hunits Hnorm Hnext].
  - unfold h100_mma_sequential_tile_budget, mma_sequential_tile_budget_at.
    cbn. rewrite Z.sub_diag. lia.
  - subst next_ideal.
    pose proof (Hconf input actual Hguard Hnat) as Henv.
    eapply h100_mma_sequential_tile_error; eassumption.
Qed.

(** ** End-to-end soundness of ["h100-mma-fp16/v1"] *)

Theorem h100_mma_fp16_policy_sound :
  forall target native count norm ideal reference actual source_units candidate_units,
    h100_mma_fp16_policy_targetb target = true ->
    h100_mma_half_numerical_conformance native ->
    (0 < count)%nat -> 0 <= norm ->
    floating_raw_valid Binary16 reference ->
    floating_raw_valid Binary16 actual ->
    floating_finite_units Binary16 reference = Some source_units ->
    floating_finite_units Binary16 actual = Some candidate_units ->
    Z.abs (16777216 * source_units - ideal) <= dot_stored_budget DotFP32 count norm ->
    h100_mma_tile_chain native norm (mma_sequential_tiles_at h100_mma_half_envelope_parameters count)
      ideal (16777216 * candidate_units) ->
    selection_profile (selected_identity target) = "h100-core-scalar-fp/v1"%string /\
    selection_architecture (selected_identity target) = "sm_90a"%string /\
    capability_f16_mma_m16n8k16 (target_capabilities_of target) = true /\
    mma_fp16_policy_complete_budget h100_mma_fp16_policy_name count norm =
      Some (h100_mma_complete_output_budget count norm) /\
    floating_budget_equiv Binary16 (h100_mma_complete_output_budget count norm) reference actual.
Proof.
  intros target native count norm ideal reference actual source_units candidate_units
    Htarget Hconf Hcount Hnorm Href_val Hact_val Href_u Hact_u Hsrc Hchain.
  destruct (h100_mma_fp16_policy_target_sound target Htarget) as [Hprof [Harch [Hcap _]]].
  split; [exact Hprof|]. split; [exact Harch|]. split; [exact Hcap|]. split; [reflexivity|].
  eapply h100_mma_finite_endpoint_budget; try eassumption.
  unfold h100_mma_candidate_budget, mma_candidate_budget_at.
  eapply h100_mma_fp16_tile_chain_sound; eassumption.
Qed.

Theorem h100_mma_fp16_empty_exact : forall norm reference,
  floating_raw_valid Binary16 reference ->
  floating_budget_equiv Binary16 (h100_mma_complete_output_budget 0%nat norm) reference reference.
Proof.
  intros norm reference Hval.
  exact (mma_empty_output_exact_at h100_mma_half_envelope_parameters norm reference Hval).
Qed.

(** ** Non-vacuity satisfiability witness *)

Theorem h100_mma_half_conformance_satisfiable :
  exists native,
    h100_mma_half_numerical_conformance native /\
    exists actual, native (Build_mma_half_dot (repeat 0 16) (repeat 0 16) 0) actual.
Proof.
  set (native := fun input actual => mma_half_output_envelope h100_mma_half_envelope_parameters input actual).
  exists native. split.
  - intros input actual _ Hnat. exact Hnat.
  - exists 0. unfold native.
    apply mma_half_output_check_spec.
    vm_compute. reflexivity.
Qed.
