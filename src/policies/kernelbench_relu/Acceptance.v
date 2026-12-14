(** * Conditional exact native acceptance for the ReLU source family.
    Parser, serializer, ABI, compiler, resource inspection, visibility, and
    physical device conformance remain independent external premises. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory NormalizedInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Spec.acceptance Require Import BaselineContracts.
From Kcert.Policies.kernelbench_relu Require Import Program Model Normalized Initialization Family.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Theorem relu_native_acceptance : forall device program digest receipt
  (Ht:check_target_request (a100_floating_default_target device) (relu_shape program) [] 0 "relu" digest receipt=true)
  pipeline raw serialized wrapped backend binary native normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:baseline_external_contracts (a100_floating_default_target device) (relu_module program) relu_selector 0 digest receipt
    (relu_family_contract program) pipeline raw serialized wrapped backend binary native normalizer abi_bound device_trace
    device_behavior inspected_binary),
  forall input call output,relu_family_contract program input -> native_call_bound relu_selector input 0 call -> abi_bound input call ->
  native digest call (listed_memory (input_caller input)) output -> relu_output_spec program input (caller_result input output).
Proof.
  intros device program digest receipt Ht pipeline raw serialized wrapped backend binary native normalizer abi_bound
    device_trace device_behavior inspected_binary obligations.
  exact (baseline_native_acceptance _ _ _ _ _ _ (relu_problem_for program) (relu_source_family device program digest receipt Ht)
    _ _ _ _ _ _ _ _ _ _ _ _ obligations (relu_canonical_refinement device program digest receipt Ht)).
Qed.
