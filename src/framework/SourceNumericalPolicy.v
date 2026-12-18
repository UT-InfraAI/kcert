(** * Checked numerical policy selection on immutable source sessions.
    A selected policy supplies a limit for future proved numerical steps.
    Existing source handles retain exact refinement and zero added error. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Capabilities Baseline.
From Kcert.Spec.problem Require Import NumericalProfiles MmaNumericalProfiles.
From Kcert.Spec.target Require Import MmaNumerics.
From Kcert.Spec.profiles.h100_v0 Require Import MmaNumerics.
From Kcert.Analyses Require Import base.ArithmeticObservation ordered.OrderedFoldObservation.
From Kcert.Analyses.staged Require Import H100Fp16MmaPolicyTheory.
From Kcert.Framework Require Import SourceInputContract SourceFamily.
Open Scope string_scope.

Inductive source_numerical_policy := SourceExactPolicy | SourceDotPolicy (profile:dot_accuracy_profile)
  | SourceMmaDotPolicy | SourceH100MmaDotPolicy.
(** The A100 FP16 MMA policy ([a100-mma-fp16/v1]) binds on a target that
    declares the m16n8k16 FP16 instruction for its architecture and selects
    the A100 scalar floating-point profile among its MMA policy profiles
    (#561). H100 declares [capability_f16_mma_m16n8k16] separately under the
    19-allowance [h100-mma-fp16/v1] budget ([H100Fp16MmaPolicyTheory]). *)
Definition source_mma_policy_targetb target :=
  target_mma_policy_profileb target && target_capableb capability_f16_mma_m16n8k16 target &&
  String.eqb (selection_profile (selected_identity target)) "a100-core-scalar-fp/v1".
Definition source_h100_mma_policy_targetb target :=
  h100_mma_fp16_policy_targetb target.
Definition source_exact_policy_name target :=
  if String.eqb (selection_fragment (selected_identity target)) "gpu-core-scalar-fp/v1"
  then "exact-storage-bytes/v1" else "exact-integer-bytes/v1".
Definition source_numerical_policy_name target policy := match policy with
  | SourceExactPolicy=>source_exact_policy_name target
  | SourceDotPolicy DotFP16=>"fp16-rounded-dot/v1"
  | SourceDotPolicy DotFP32=>"fp32-rounded-dot/v1"
  | SourceDotPolicy DotFP32Reassociated=>"fp32-reassociated-fma/v1"
  | SourceDotPolicy DotFP16Reassociated=>"fp16-reassociated-fma/v1"
  | SourceMmaDotPolicy=>"a100-mma-fp16/v1"
  | SourceH100MmaDotPolicy=>"h100-mma-fp16/v1" end.
Definition source_policy_output_plan_fp16 target source selector schema
  (initial:checked_serial_source target source selector schema) :=
  let kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ initial) in
  derive_ordered_fold_observation_format (source_contract_index target) Binary16
    (decoded_function_parameters kernel) (decoded_body (decoded_function_region kernel)).
(** The reported output scope: the FP16 fold plan, else the FP32 one. Policy
    checks use [source_policy_output_plan_for] with the policy's own format. *)
Definition source_policy_output_plan target source selector schema
  (initial:checked_serial_source target source selector schema) :=
  match source_policy_output_plan_fp16 target source selector schema initial with
  | Some plan=>Some plan
  | None=>let kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ initial) in
    derive_ordered_fold_observation_format (source_contract_index target) Binary32
      (decoded_function_parameters kernel) (decoded_body (decoded_function_region kernel)) end.
(** The reassociated FMA profile stores FP32 outputs; the other dot profiles store FP16. *)
Definition source_policy_output_format policy := match policy with
  | SourceDotPolicy DotFP32Reassociated=>Binary32 | _=>Binary16 end.
Definition source_policy_output_plan_for target source selector schema
  (initial:checked_serial_source target source selector schema) policy :=
  let kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ initial) in
  derive_ordered_fold_observation_format (source_contract_index target) (source_policy_output_format policy)
    (decoded_function_parameters kernel) (decoded_body (decoded_function_region kernel)).
Theorem source_policy_output_plan_for_fp16 : forall target source selector schema initial policy,
  source_policy_output_format policy=Binary16 ->
  source_policy_output_plan_for target source selector schema initial policy=source_policy_output_plan_fp16 target source selector schema initial.
Proof. intros;unfold source_policy_output_plan_for,source_policy_output_plan_fp16;rewrite H;reflexivity. Qed.
(** The reassociated FMA profile binds without an ordered-fold plan: its
    numerical session certifies the serial fold shape of the source itself. *)
Definition source_numerical_policy_check target source selector schema initial policy := match policy with
  | SourceExactPolicy=>true
  | SourceDotPolicy DotFP32Reassociated | SourceDotPolicy DotFP16Reassociated=>true
  | SourceDotPolicy _=>match source_policy_output_plan_for target source selector schema initial policy with Some _=>true | None=>false end
  | SourceMmaDotPolicy=>source_mma_policy_targetb target &&
      match source_policy_output_plan target source selector schema initial with Some _=>true | None=>false end
  | SourceH100MmaDotPolicy=>source_h100_mma_policy_targetb target &&
      match source_policy_output_plan target source selector schema initial with Some _=>true | None=>false end end.
Definition decode_source_numerical_policy target name :=
  if String.eqb name "exact" || String.eqb name (source_exact_policy_name target) then Some SourceExactPolicy
  else if String.eqb name "fp16-rounded-dot/v1" then Some (SourceDotPolicy DotFP16)
  else if String.eqb name "fp32-rounded-dot/v1" then Some (SourceDotPolicy DotFP32)
  else if String.eqb name "fp32-reassociated-fma/v1" then Some (SourceDotPolicy DotFP32Reassociated)
  else if String.eqb name "fp16-reassociated-fma/v1" then Some (SourceDotPolicy DotFP16Reassociated)
  else if String.eqb name "a100-mma-fp16/v1" then Some SourceMmaDotPolicy
  else if String.eqb name "h100-mma-fp16/v1" then Some SourceH100MmaDotPolicy else None.
Record bound_source_numerical_policy target source selector schema
  (initial:checked_serial_source target source selector schema) := {
  bound_numerical_policy:source_numerical_policy;
  bound_numerical_policy_checked:source_numerical_policy_check target source selector schema initial bound_numerical_policy=true
}.
Definition bind_source_numerical_policy target source selector schema initial (name:string)
  : option (bound_source_numerical_policy target source selector schema initial).
Proof.
  destruct (decode_source_numerical_policy target name) as [policy|];[|exact None].
  destruct (Bool.bool_dec (source_numerical_policy_check target source selector schema initial policy) true) as [E|E];[|exact None].
  exact (Some {|bound_numerical_policy:=policy;bound_numerical_policy_checked:=E|}).
Defined.
Theorem source_dot_policy_has_output_scope : forall target source selector schema initial profile,
  profile<>DotFP32Reassociated -> profile<>DotFP16Reassociated ->
  source_numerical_policy_check target source selector schema initial (SourceDotPolicy profile)=true ->
  exists plan,source_policy_output_plan_for target source selector schema initial (SourceDotPolicy profile)=Some plan.
Proof.
  intros target source selector schema initial profile Other1 Other2 H;unfold source_numerical_policy_check in H.
  destruct profile;[| |contradiction|contradiction];
  destruct (source_policy_output_plan_for target source selector schema initial _);[eauto|discriminate|eauto|discriminate].
Qed.
Theorem bound_source_policy_supported : forall target source selector schema initial name bound,
  bind_source_numerical_policy target source selector schema initial name=Some bound ->
  source_numerical_policy_check target source selector schema initial (bound_numerical_policy _ _ _ _ _ bound)=true.
Proof. intros;apply bound_numerical_policy_checked. Qed.
Theorem source_exact_policy_always_supported : forall target source selector schema initial,
  source_numerical_policy_check target source selector schema initial SourceExactPolicy=true.
Proof. reflexivity. Qed.

(** Canonical descriptors are fixed by compiled definitions. Callers can select
    a registered name; they cannot supply a new rounding law or tolerance. *)
Theorem source_policy_canonical_name_decodes : forall target policy,
  decode_source_numerical_policy target (source_numerical_policy_name target policy)=Some policy.
Proof.
  intros target [|profile| |];unfold decode_source_numerical_policy,source_numerical_policy_name,source_exact_policy_name;
    destruct (String.eqb (selection_fragment (selected_identity target)) "gpu-core-scalar-fp/v1");
    try reflexivity;destruct profile;reflexivity.
Qed.
Theorem bound_source_policy_decoded : forall target source selector schema initial name bound,
  bind_source_numerical_policy target source selector schema initial name=Some bound ->
  decode_source_numerical_policy target name=Some (bound_numerical_policy _ _ _ _ _ bound).
Proof.
  intros target source selector schema initial name bound H;unfold bind_source_numerical_policy in H.
  destruct (decode_source_numerical_policy target name) as [policy|] eqn:E;[|discriminate].
  destruct (Bool.bool_dec (source_numerical_policy_check target source selector schema initial policy) true) as [Ec|Ec];[|discriminate].
  inversion H;subst;reflexivity.
Qed.
Theorem unknown_source_policy_rejected : forall target source selector schema initial name,
  decode_source_numerical_policy target name=None ->
  bind_source_numerical_policy target source selector schema initial name=None.
Proof. intros;unfold bind_source_numerical_policy;rewrite H;reflexivity. Qed.


Theorem source_mma_policy_has_output_scope : forall target source selector schema initial,
  source_numerical_policy_check target source selector schema initial SourceMmaDotPolicy=true ->
  source_mma_policy_targetb target=true /\
  exists plan,source_policy_output_plan target source selector schema initial=Some plan.
Proof.
  intros target source selector schema initial Checked.
  unfold source_numerical_policy_check in Checked.
  apply Bool.andb_true_iff in Checked as [Target Scope].
  split;[exact Target|].
  destruct (source_policy_output_plan target source selector schema initial);[eauto|discriminate].
Qed.
Theorem unsupported_source_mma_target_rejected : forall target source selector schema initial,
  source_mma_policy_targetb target=false ->
  source_numerical_policy_check target source selector schema initial SourceMmaDotPolicy=false.
Proof. intros;unfold source_numerical_policy_check;rewrite H;reflexivity. Qed.

Definition source_mma_policy_complete_output_budget policy count norm : option ZArith.BinInt.Z :=
  match policy with
  | SourceMmaDotPolicy => Some (mma_complete_output_budget count norm)
  | SourceH100MmaDotPolicy => Some (h100_mma_complete_output_budget count norm)
  | _ => None
  end.

Theorem source_h100_mma_policy_has_output_scope : forall target source selector schema initial,
  source_numerical_policy_check target source selector schema initial SourceH100MmaDotPolicy=true ->
  source_h100_mma_policy_targetb target=true /\
  exists plan,source_policy_output_plan target source selector schema initial=Some plan.
Proof.
  intros target source selector schema initial Checked.
  unfold source_numerical_policy_check in Checked.
  apply Bool.andb_true_iff in Checked as [Target Scope].
  split;[exact Target|].
  destruct (source_policy_output_plan target source selector schema initial);[eauto|discriminate].
Qed.
Theorem unsupported_source_h100_mma_target_rejected : forall target source selector schema initial,
  source_h100_mma_policy_targetb target=false ->
  source_numerical_policy_check target source selector schema initial SourceH100MmaDotPolicy=false.
Proof. intros;unfold source_numerical_policy_check;rewrite H;reflexivity. Qed.
Theorem source_h100_mma_policy_budget_is_19_allowance : forall count norm,
  source_mma_policy_complete_output_budget SourceH100MmaDotPolicy count norm =
    Some (h100_mma_complete_output_budget count norm) /\
  mma_half_rounding_allowances h100_mma_half_envelope_parameters = 19%nat.
Proof.
  intros count norm;split;reflexivity.
Qed.
Theorem source_a100_and_h100_mma_targets_disjoint : forall target,
  source_mma_policy_targetb target = true ->
  source_h100_mma_policy_targetb target = false.
Proof.
  intros target Ha100.
  unfold source_mma_policy_targetb in Ha100.
  rewrite !Bool.andb_true_iff in Ha100.
  destruct Ha100 as [[_ _] Hprof].
  apply String.eqb_eq in Hprof.
  unfold source_h100_mma_policy_targetb, h100_mma_fp16_policy_targetb.
  rewrite Hprof. reflexivity.
Qed.
