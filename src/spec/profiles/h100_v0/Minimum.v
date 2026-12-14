(** * Minimum H100 model instance (#577) and conditional native acceptance
    Source families and independent external conformance remain premises. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR StaticStructured NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Resources.
From Kcert.Spec.machine Require Import ByteMemory ThreadStep Interleaving Barrier Trace FiniteMemory StaticAttributions AttributedInvocation
  LaunchCoverage Progress CollectiveRank BlockCommutation.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.machine Require Import PhaseAdmission NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Spec.acceptance Require Import BaselineContracts.
Import ListNotations.
Theorem h100_minimum_prepared_typed : forall device source selector input dynamic digest receipt prepared,
  prepare_normalized_invocation (h100_default_target device) source selector input dynamic digest receipt=Returned prepared ->
  region_typed Index64 (decoded_local_environment (decoded_function_region (prepared_kernel prepared))) ReturnExit []
    (decoded_body (decoded_function_region (prepared_kernel prepared))).
Proof. intros;exact (prepared_invocation_typed _ _ _ _ _ _ _ _ (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ H)). Qed.
Theorem h100_minimum_no_dynamic_scratch : forall device source selector input dynamic digest receipt prepared,
  prepare_normalized_invocation (h100_default_target device) source selector input dynamic digest receipt=Returned prepared -> dynamic=0%Z.
Proof.
  intros;pose proof (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ H) as [_ [_ [_ [_ [Ht _]]]]].
  apply check_target_request_spec in Ht;exact (h100_target_zero_dynamic_memory _ _ _ _ _ _ _ Ht).
Qed.
Theorem h100_minimum_family_complete : forall device source selector dynamic digest receipt contract
  (family:admitted_source_family (h100_default_target device) source selector dynamic digest receipt contract) input,
  contract input -> exists prepared schedule final events,
    prepare_normalized_invocation (h100_default_target device) source selector input dynamic digest receipt=Returned prepared /\
    prepared_invocation_origin (h100_default_target device) source selector input dynamic digest receipt prepared /\
    execute_normalized_invocation (collective_variant (prepared_initial prepared)) (h100_default_target device) source selector input dynamic digest receipt=
      Returned (schedule,(retire_invocation final (input_instances input),events)) /\
    run_trace schedule (prepared_initial prepared)=Returned (final,events) /\ collective_finished final /\
    forall other_schedule other other_events,maximal_finite_execution (prepared_initial prepared) other_schedule other other_events -> block_state_equiv final other.
Proof. intros;exact (admitted_family_complete _ _ _ _ _ _ _ family input H). Qed.
Theorem h100_minimum_native_acceptance : forall device source selector dynamic digest receipt problem
  (family:admitted_source_family (h100_default_target device) source selector dynamic digest receipt (problem_input_contract problem))
  pipeline raw serialized wrapped backend binary native_device normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:baseline_external_contracts (h100_default_target device) source selector dynamic digest receipt (problem_input_contract problem) pipeline raw serialized wrapped backend binary native_device normalizer abi_bound device_trace device_behavior inspected_binary),
  canonical_source_refinement (h100_default_target device) source selector dynamic digest receipt problem ->
  forall input call output,problem_input_contract problem input -> native_call_bound selector input dynamic call -> abi_bound input call ->
  native_device digest call (listed_memory (input_caller input)) output -> problem_output_spec problem input (caller_result input output).
Proof. intros;exact (baseline_native_acceptance _ _ _ _ _ _ _ family _ _ _ _ _ _ _ _ _ _ _ _ obligations H _ _ _ H0 H1 H2 H3). Qed.
Theorem h100_minimum_native_fair_acceptance : forall (Run:Type) device source selector dynamic digest receipt problem
  (family:admitted_source_family (h100_default_target device) source selector dynamic digest receipt (problem_input_contract problem))
  pipeline raw serialized wrapped backend binary native_device normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:baseline_external_contracts (h100_default_target device) source selector dynamic digest receipt (problem_input_contract problem) pipeline raw serialized wrapped backend binary native_device normalizer abi_bound device_trace device_behavior inspected_binary)
  (runs:string->native_call->byte_memory->Run->Prop) fair finishes,
  canonical_source_refinement (h100_default_target device) source selector dynamic digest receipt problem ->
  physical_progress_contract selector dynamic digest (problem_input_contract problem) abi_bound runs fair finishes native_device ->
  forall input call run,problem_input_contract problem input -> native_call_bound selector input dynamic call -> abi_bound input call ->
  runs digest call (listed_memory (input_caller input)) run -> fair run -> exists output,
    finishes run output /\ problem_output_spec problem input (caller_result input output).
Proof. intros;exact (baseline_native_fair_acceptance Run _ _ _ _ _ _ _ family _ _ _ _ _ _ _ _ _ _ _ _ obligations _ _ _ H H0 _ _ _ H1 H2 H3 H4 H5). Qed.
