(** Explicit MMA policy selection retains the existing exact and RN policies.
    Target identity and the source-derived FP16 ordered-fold output scope are
    checked independently. Tests over checked sources need no new admission. *)
From Stdlib Require Import Strings.String Bool.Bool.
From Stdlib Require Import Lists.List.
From Kcert.Spec.target Require Import Capabilities Baseline MmaNumerics.
From Kcert.Spec.profiles.a100_v0 Require Import Capabilities Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Capabilities Baseline MmaNumerics.
From Kcert.Spec.problem Require Import NumericalProfiles MmaNumericalProfiles.
From Kcert.Framework Require Import SourceNumericalPolicy.
Open Scope string_scope.

Definition mma_policy_test_target := a100_floating_default_target "mma-policy-test-device".
Definition mma_policy_test_retarget profile architecture : baseline_target :=
  let original:=mma_policy_test_target in
  let identity:=selected_identity original in
  {|selected_identity:=
      {|selection_fragment:=selection_fragment identity;selection_profile:=profile;
        selection_architecture:=architecture;selection_device:=selection_device identity;
        selection_backend:=selection_backend identity;selection_abi:=selection_abi identity;
        selection_recipe:=selection_recipe identity|};
    selected_contract:=selected_contract original;
    selected_device_resources:=selected_device_resources original;
    selected_device_resources_valid:=selected_device_resources_valid original;
    selected_device_restricts:=selected_device_restricts original|}.

Example mma_policy_canonical_decode : forall target,
  decode_source_numerical_policy target "a100-mma-fp16/v1"=Some SourceMmaDotPolicy.
Proof.
  intros;unfold decode_source_numerical_policy,source_exact_policy_name.
  destruct (String.eqb (selection_fragment (selected_identity target)) "gpu-core-scalar-fp/v1");reflexivity.
Qed.
Example existing_policy_names_decode_unchanged : forall target,
  decode_source_numerical_policy target "exact"=Some SourceExactPolicy /\
  decode_source_numerical_policy target "fp16-rounded-dot/v1"=Some (SourceDotPolicy DotFP16) /\
  decode_source_numerical_policy target "fp32-rounded-dot/v1"=Some (SourceDotPolicy DotFP32).
Proof.
  intros;unfold decode_source_numerical_policy,source_exact_policy_name.
  destruct (String.eqb (selection_fragment (selected_identity target)) "gpu-core-scalar-fp/v1");
    repeat split;reflexivity.
Qed.
Example canonical_policy_names_still_roundtrip : forall target policy,
  decode_source_numerical_policy target (source_numerical_policy_name target policy)=Some policy.
Proof. exact source_policy_canonical_name_decodes. Qed.
Example mma_policy_canonical_name : forall target,
  source_numerical_policy_name target SourceMmaDotPolicy="a100-mma-fp16/v1".
Proof. reflexivity. Qed.
Example floating_exact_policy_name_unchanged :
  source_numerical_policy_name mma_policy_test_target SourceExactPolicy="exact-storage-bytes/v1".
Proof. reflexivity. Qed.
Example integer_exact_policy_name_unchanged :
  source_numerical_policy_name (a100_default_target "mma-policy-test-device") SourceExactPolicy="exact-integer-bytes/v1".
Proof. reflexivity. Qed.
Example mma_instruction_envelope_name_is_not_source_policy :
  decode_source_numerical_policy mma_policy_test_target "a100-mma-f16-m16n8k16-envelope/v1"=None.
Proof. reflexivity. Qed.
Example unknown_mma_policy_version_is_rejected :
  decode_source_numerical_policy mma_policy_test_target "a100-mma-fp16/v2"=None.
Proof. reflexivity. Qed.

Example mma_policy_a100_target_supported : source_mma_policy_targetb mma_policy_test_target=true.
Proof. reflexivity. Qed.
Example mma_policy_integer_target_rejected :
  source_mma_policy_targetb (a100_default_target "mma-policy-test-device")=false.
Proof. reflexivity. Qed.
Example mma_policy_wrong_profile_rejected :
  source_mma_policy_targetb (mma_policy_test_retarget "another-core-scalar-fp/v1" "sm_80")=false.
Proof. reflexivity. Qed.
Example mma_policy_wrong_architecture_rejected :
  source_mma_policy_targetb (mma_policy_test_retarget "a100-core-scalar-fp/v1" "sm_90")=false.
Proof. reflexivity. Qed.
(** The guard reads the target's capabilities (#561); under the A100
    declaration it is the former profile and architecture check. *)
Example mma_policy_target_guard_requires_profile_and_architecture : forall target,
  target_capabilities_of target=a100_target_capabilities ->
  source_mma_policy_targetb target=true ->
  selection_profile (selected_identity target)="a100-core-scalar-fp/v1" /\
  selection_architecture (selected_identity target)="sm_80".
Proof.
  intros target Capabilities Checked;unfold source_mma_policy_targetb in Checked.
  apply Bool.andb_true_iff in Checked as [Checked _].
  rewrite (a100_target_mma_policy_profile _ Capabilities),
    (a100_target_capability_gate _ capability_f16_mma_m16n8k16 Capabilities ltac:(do 4 right;left;reflexivity)) in Checked.
  apply Bool.andb_true_iff in Checked as [Profile Architecture].
  split;apply String.eqb_eq;assumption.
Qed.
Example mma_policy_target_guard_declared : forall target,
  source_mma_policy_targetb target=true ->
  In (selection_profile (selected_identity target)) (capability_mma_policy_profiles (target_capabilities_of target)) /\
  selection_architecture (selected_identity target)=capability_architecture (target_capabilities_of target).
Proof.
  intros target Checked;unfold source_mma_policy_targetb in Checked.
  apply Bool.andb_true_iff in Checked as [Checked _].
  apply Bool.andb_true_iff in Checked as [Profile Capable].
  apply mma_policy_profileb_spec in Profile;apply target_capableb_spec in Capable;tauto.
Qed.

Example mma_policy_support_requires_source_output_scope : forall target source selector schema initial,
  source_numerical_policy_check target source selector schema initial SourceMmaDotPolicy=true ->
  source_mma_policy_targetb target=true /\
  exists plan,source_policy_output_plan target source selector schema initial=Some plan.
Proof. exact source_mma_policy_has_output_scope. Qed.
Example mma_policy_supported_scope_is_sufficient : forall target source selector schema initial plan,
  source_mma_policy_targetb target=true ->
  source_policy_output_plan target source selector schema initial=Some plan ->
  source_numerical_policy_check target source selector schema initial SourceMmaDotPolicy=true.
Proof. intros;unfold source_numerical_policy_check;rewrite H,H0;reflexivity. Qed.
Example mma_policy_missing_scope_rejected : forall target source selector schema initial,
  source_policy_output_plan target source selector schema initial=None ->
  source_numerical_policy_check target source selector schema initial SourceMmaDotPolicy=false.
Proof. intros;unfold source_numerical_policy_check;rewrite H;apply Bool.andb_false_r. Qed.
(* Dot policies other than fp32-reassociated-fma/v1 and fp16-reassociated-fma/v1 still need an ordered-fold output scope in
   the policy's own output format; the reassociated FMA profiles bind without one. *)
Example existing_dot_policy_scope_rule_unchanged : forall target source selector schema initial profile,
  profile<>DotFP32Reassociated -> profile<>DotFP16Reassociated ->
  source_numerical_policy_check target source selector schema initial (SourceDotPolicy profile)=
  match source_policy_output_plan_for target source selector schema initial (SourceDotPolicy profile)
  with Some _=>true | None=>false end.
Proof. intros target source selector schema initial [| | |] Other1 Other2;[reflexivity|reflexivity|contradiction|contradiction]. Qed.
Example reassociated_dot_policy_needs_no_scope : forall target source selector schema initial,
  source_numerical_policy_check target source selector schema initial (SourceDotPolicy DotFP32Reassociated)=true.
Proof. reflexivity. Qed.
Example reassociated_fp16_dot_policy_needs_no_scope : forall target source selector schema initial,
  source_numerical_policy_check target source selector schema initial (SourceDotPolicy DotFP16Reassociated)=true.
Proof. reflexivity. Qed.
Example exact_policy_support_unchanged : forall target source selector schema initial,
  source_numerical_policy_check target source selector schema initial SourceExactPolicy=true.
Proof. exact source_exact_policy_always_supported. Qed.
Example mma_policy_rejected_target_cannot_bind : forall target source selector schema initial,
  source_mma_policy_targetb target=false ->
  bind_source_numerical_policy target source selector schema initial "a100-mma-fp16/v1"=None.
Proof.
  intros target source selector schema initial Rejected;unfold bind_source_numerical_policy.
  rewrite mma_policy_canonical_decode.
  destruct (Bool.bool_dec (source_numerical_policy_check target source selector schema initial SourceMmaDotPolicy) true)
    as [Checked|Unchecked];[|reflexivity].
  exfalso;pose proof (unsupported_source_mma_target_rejected target source selector schema initial Rejected).
  congruence.
Qed.
Example mma_policy_missing_scope_cannot_bind : forall target source selector schema initial,
  source_policy_output_plan target source selector schema initial=None ->
  bind_source_numerical_policy target source selector schema initial "a100-mma-fp16/v1"=None.
Proof.
  intros target source selector schema initial Rejected;unfold bind_source_numerical_policy.
  rewrite mma_policy_canonical_decode.
  destruct (Bool.bool_dec (source_numerical_policy_check target source selector schema initial SourceMmaDotPolicy) true)
    as [Checked|Unchecked];[|reflexivity].
  exfalso;pose proof (mma_policy_missing_scope_rejected target source selector schema initial Rejected).
  congruence.
Qed.
Example bound_mma_policy_is_source_and_target_checked : forall target source selector schema initial bound,
  bind_source_numerical_policy target source selector schema initial "a100-mma-fp16/v1"=Some bound ->
  bound_numerical_policy _ _ _ _ _ bound=SourceMmaDotPolicy /\
  source_mma_policy_targetb target=true /\
  exists plan,source_policy_output_plan target source selector schema initial=Some plan.
Proof.
  intros target source selector schema initial bound Bound.
  pose proof (bound_source_policy_decoded _ _ _ _ _ _ _ Bound) as Decoded.
  rewrite mma_policy_canonical_decode in Decoded;inversion Decoded as [Policy].
  split;[reflexivity|].
  apply source_mma_policy_has_output_scope.
  rewrite Policy;exact (bound_source_policy_supported _ _ _ _ _ _ _ Bound).
Qed.

Print Assumptions mma_policy_test_target.
Print Assumptions mma_policy_test_retarget.
Print Assumptions mma_policy_canonical_decode.
Print Assumptions existing_policy_names_decode_unchanged.
Print Assumptions canonical_policy_names_still_roundtrip.
Print Assumptions mma_policy_canonical_name.
Print Assumptions floating_exact_policy_name_unchanged.
Print Assumptions integer_exact_policy_name_unchanged.
Print Assumptions mma_instruction_envelope_name_is_not_source_policy.
Print Assumptions unknown_mma_policy_version_is_rejected.
Print Assumptions mma_policy_a100_target_supported.
Print Assumptions mma_policy_integer_target_rejected.
Print Assumptions mma_policy_wrong_profile_rejected.
Print Assumptions mma_policy_wrong_architecture_rejected.
Print Assumptions mma_policy_target_guard_requires_profile_and_architecture.
Print Assumptions mma_policy_target_guard_declared.
Print Assumptions mma_policy_support_requires_source_output_scope.
Print Assumptions mma_policy_supported_scope_is_sufficient.
Print Assumptions mma_policy_missing_scope_rejected.
Print Assumptions existing_dot_policy_scope_rule_unchanged.
Print Assumptions exact_policy_support_unchanged.
Print Assumptions mma_policy_rejected_target_cannot_bind.
Print Assumptions mma_policy_missing_scope_cannot_bind.
Print Assumptions bound_mma_policy_is_source_and_target_checked.

(** ** H100 FP16 MMA policy ([h100-mma-fp16/v1]) *)
Definition h100_mma_policy_test_target := h100_floating_default_target "h100-mma-policy-test-device".

Example h100_mma_policy_canonical_decode : forall target,
  decode_source_numerical_policy target "h100-mma-fp16/v1"=Some SourceH100MmaDotPolicy.
Proof.
  intros;unfold decode_source_numerical_policy,source_exact_policy_name.
  destruct (String.eqb (selection_fragment (selected_identity target)) "gpu-core-scalar-fp/v1");reflexivity.
Qed.
Example h100_mma_policy_canonical_name : forall target,
  source_numerical_policy_name target SourceH100MmaDotPolicy="h100-mma-fp16/v1".
Proof. reflexivity. Qed.
Example h100_mma_policy_target_gating :
  source_h100_mma_policy_targetb h100_mma_policy_test_target=true /\
  source_h100_mma_policy_targetb mma_policy_test_target=false /\
  source_h100_mma_policy_targetb (h100_default_target "h100-mma-policy-test-device")=false /\
  source_h100_mma_policy_targetb (a100_default_target "mma-policy-test-device")=false /\
  source_mma_policy_targetb h100_mma_policy_test_target=false /\
  source_mma_policy_targetb mma_policy_test_target=true.
Proof. repeat split;reflexivity. Qed.
Example h100_mma_policy_19_allowance_budget : forall count norm,
  source_mma_policy_complete_output_budget SourceH100MmaDotPolicy count norm=
    Some (h100_mma_complete_output_budget count norm) /\
  mma_half_rounding_allowances h100_mma_half_envelope_parameters=19%nat.
Proof. exact source_h100_mma_policy_budget_is_19_allowance. Qed.
Example h100_mma_policy_rejected_on_a100_cannot_bind : forall source selector schema initial,
  bind_source_numerical_policy mma_policy_test_target source selector schema initial "h100-mma-fp16/v1"=None.
Proof.
  intros source selector schema initial;unfold bind_source_numerical_policy.
  rewrite h100_mma_policy_canonical_decode.
  destruct (Bool.bool_dec (source_numerical_policy_check mma_policy_test_target source selector schema initial SourceH100MmaDotPolicy) true)
    as [Checked|Unchecked];[|reflexivity].
  exfalso;pose proof (unsupported_source_h100_mma_target_rejected mma_policy_test_target source selector schema initial eq_refl).
  congruence.
Qed.
Example bound_h100_mma_policy_is_source_and_target_checked : forall target source selector schema initial bound,
  bind_source_numerical_policy target source selector schema initial "h100-mma-fp16/v1"=Some bound ->
  bound_numerical_policy _ _ _ _ _ bound=SourceH100MmaDotPolicy /\
  source_h100_mma_policy_targetb target=true /\
  exists plan,source_policy_output_plan target source selector schema initial=Some plan.
Proof.
  intros target source selector schema initial bound Bound.
  pose proof (bound_source_policy_decoded _ _ _ _ _ _ _ Bound) as Decoded.
  rewrite h100_mma_policy_canonical_decode in Decoded;inversion Decoded as [Policy].
  split;[reflexivity|].
  apply source_h100_mma_policy_has_output_scope.
  rewrite Policy;exact (bound_source_policy_supported _ _ _ _ _ _ _ Bound).
Qed.

Print Assumptions h100_mma_policy_canonical_decode.
Print Assumptions h100_mma_policy_canonical_name.
Print Assumptions h100_mma_policy_target_gating.
Print Assumptions h100_mma_policy_19_allowance_budget.
Print Assumptions h100_mma_policy_rejected_on_a100_cannot_bind.
Print Assumptions bound_h100_mma_policy_is_source_and_target_checked.
