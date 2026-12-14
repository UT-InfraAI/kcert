(** * H100 selected non-atomic canonical-mapping visibility specification (#577)
    PTX ISA 8.0 causality and CUDA block synchronization motivate these laws,
    as on A100. This instance is not a proof that physical devices implement them. *)
From Kcert.Spec.machine Require Import ByteMemory Trace Ordering ReadFrom.
From Kcert.Spec.target Require Import Visibility.

Definition h100_visibility_contract : visibility_contract.
Proof.
  refine {| admitted_visibility := causal_visibility |}.
  - intros. assumption.
  - apply sequential_visibility_causal.
Defined.
Theorem h100_visibility_causal : forall initial trace sources,
  admitted_visibility h100_visibility_contract initial trace sources -> causal_visibility initial trace sources.
Proof. apply admitted_causal. Qed.
Theorem h100_visibility_sequential_bytes : forall initial trace sources,
  admitted_visibility h100_visibility_contract initial trace sources -> no_unordered_conflict trace ->
  sequential_byte_visibility initial trace.
Proof. apply target_visibility_sequential_bytes. Qed.
Theorem h100_visibility_has_witness : forall initial trace,
  sequential_byte_visibility initial trace ->
  exists sources, admitted_visibility h100_visibility_contract initial trace sources.
Proof. apply target_visibility_has_witness. Qed.
