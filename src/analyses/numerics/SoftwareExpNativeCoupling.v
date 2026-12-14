(** * Source-bound software exp expansion and existing native instruction choices.
    Mathematical dependencies enter only here, after structural SSA execution
    and exact raw-bit transport. The premise is the existing ordinary FP32
    binary/FMA instruction contract; no native exp operation is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingCompute FloatingResult FloatingOps
 FloatingSoftware FloatingScalarChoices FloatingChoicePatch FloatingExpGuarded FloatingExpChoices RuntimeBinding RuntimeTypes ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Floating.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpChoiceCoupling FloatingSoftwareContract.
From Kcert.Analyses.software Require Import FloatingNativeChoices SoftwareChoiceExecution SoftwareChoiceRealization SoftwareChoiceRenaming FP32ExpExpansion FP32ExpChoiceExpansion.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.base Require Import BoundedEnvironment.
Import ListNotations.
Theorem software_exp_choice_capture_guarded : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_exp_instructions [1] env=
 Returned [FloatingBinding (FloatBits Binary32 result)] /\ fp32_exp_guarded raw=Some result.
Proof.
 intros choices iw raw env Valid Input Fresh.
 destruct (software_exp_choice_capture_execution choices iw raw env Valid Input Fresh) as [result [Executed Computed]].
 exists result;split;[exact Executed|rewrite <-fp32_exp_choice_eager_exact with (choices:=choices);assumption].
Qed.
Theorem software_exp_choice_capture_scalar_contract : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_exp_instructions [1] env=
 Returned [FloatingBinding (FloatBits Binary32 result)] /\
 software_scalar_contract_bound (declared_software_scalar_contract SoftwareFP32ExpV2) raw result.
Proof.
 intros choices iw raw env Valid Finite Input Fresh.
 destruct (software_exp_choice_capture_guarded choices iw raw env Valid Input Fresh) as [result [Executed Computed]].
 exists result;split;[exact Executed|].
 eapply (declared_software_scalar_contract_sound SoftwareFP32ExpV2);[exact Valid|exact Finite|exact Computed].
Qed.
Theorem software_exp_existing_native_refinement : forall capabilities binary fma
 (SupportedBinary:forall code,floating_operation_supported capabilities (FloatBinary Binary32 NearestEven code)=true)
 (SupportedFMA:floating_operation_supported capabilities (FloatFMA Binary32 NearestEven)=true)
 (Native:forall site,floating_instruction_refinement capabilities (fp32_native_choice_relation binary fma site))
 iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 exists result,software_choice_results
 (fp32_choices_from_native capabilities binary fma SupportedBinary SupportedFMA Native)
 iw software_exp_instructions [1] env=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_exp_guarded raw=Some result.
Proof. intros;apply software_exp_choice_capture_guarded;assumption. Qed.

(** This direction quantifies over every permitted actual graph trace, not
    merely the deterministic trace constructed from an implementation. *)
Theorem software_exp_every_permitted_trace_guarded : forall iw raw env final,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 software_permitted_sequence iw software_exp_instructions env final ->
 exists result,lookup_bindings final [1]=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_exp_guarded raw=Some result.
Proof.
 intros iw raw env final Valid Input Fresh Trace.
 destruct (software_permitted_sequence_realize iw software_exp_instructions env final Trace
  software_exp_instructions_realizable software_exp_instruction_sites_unique fp32_reference_choices)
  as [choices [Actual _]].
 destruct (software_exp_choice_capture_guarded choices iw raw env Valid Input Fresh)
  as [result [Executed Computed]].
 unfold software_choice_results in Executed;rewrite Actual in Executed;cbn [bind_execution] in Executed.
 exists result;auto.
Qed.

Theorem software_exp_every_renamed_trace_guarded : forall iw rename renamed raw env final,
 vector_renaming_injective 56 rename ->
 rename_software_instructions rename software_exp_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env (rename id)=None) ->
 software_permitted_sequence iw renamed env final ->
 exists result,lookup_bindings final [rename 1]=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_exp_guarded raw=Some result.
Proof.
 intros iw rename renamed raw env final Injective Rename Valid Input Fresh Trace.
 destruct (software_permitted_sequence_inverse_rename software_exp_instructions 56 rename iw renamed
  (fun id=>env(rename id)) env final Injective ltac:(intros id Range;reflexivity)
  software_exp_instructions_realizable software_exp_instruction_ids_bounded Rename Trace)
 as [before [Canonical Agreement]].
 destruct (software_exp_every_permitted_trace_guarded iw raw (fun id=>env(rename id)) before Valid Input Fresh Canonical)
 as [result [Output Computed]].
 exists result;split;[|exact Computed].
 change (lookup_bindings final (map rename [1])=Returned [FloatingBinding (FloatBits Binary32 result)]).
 rewrite vector_lookup_bindings_renamed.
 rewrite <-(bounded_lookup_bindings [1] 56 before (fun id=>final(rename id)) Agreement ltac:(repeat constructor;lia)).
 assumption.
Qed.
