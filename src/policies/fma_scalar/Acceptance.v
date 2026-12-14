(** * Conditional A100 native acceptance for the scalar FMA source family.
    Independent parser, compiler, ABI, visibility, inspection, and device
    conformance witnesses remain necessary. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations FloatingValue.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory NormalizedInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.problem Require Import BaselineSource FloatingSource.
From Kcert.Spec.acceptance Require Import BaselineContracts FloatingContracts.
From Kcert.Policies.fma_scalar Require Import Model Normalized Family.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Theorem fma_native_acceptance : forall device format `{floating_arithmetic_format format} digest receipt
  (Ht:check_target_request (a100_floating_default_target device) fma_shape [] 0 "fma_scalar" digest receipt=true)
  pipeline raw serialized wrapped backend binary native normalizer abi_bound device_trace device_behavior inspected_binary
  (obligations:floating_external_contracts (a100_floating_default_target device) (fma_module format) fma_selector 0 digest receipt
    LittleEndian (fun _=>fma_slots format) (fma_family_contract format) pipeline raw serialized wrapped backend binary native normalizer
    abi_bound device_trace device_behavior inspected_binary),
  forall input call output,fma_family_contract format input -> native_call_bound fma_selector input 0 call -> abi_bound input call ->
  native digest call (listed_memory (input_caller input)) output -> fma_output_spec format input (caller_result input output).
Proof.
  intros device format Harith digest receipt Ht pipeline raw serialized wrapped backend binary native normalizer abi_bound device_trace device_behavior inspected_binary obligations.
  exact (floating_native_acceptance _ _ _ _ _ _ _ (fma_floating_family device format digest receipt Ht)
    _ _ _ _ _ _ _ _ _ _ _ _ obligations (fma_canonical_refinement device format digest receipt Ht)).
Qed.
