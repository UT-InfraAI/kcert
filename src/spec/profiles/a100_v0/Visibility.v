(** * A100 selected non-atomic canonical-mapping visibility specification
    PTX ISA 8.3 causality and CUDA 12.3.2 block synchronization motivate these
    laws. This instance is not a proof that physical devices implement them. *)
From Kcert.Spec.machine Require Import ByteMemory Trace Ordering ReadFrom.
From Kcert.Spec.target Require Import Visibility.

Definition a100_visibility_contract : visibility_contract.
Proof.
  refine {| admitted_visibility := causal_visibility |}.
  - intros. assumption.
  - apply sequential_visibility_causal.
Defined.
Theorem a100_visibility_causal : forall initial trace sources,
  admitted_visibility a100_visibility_contract initial trace sources -> causal_visibility initial trace sources.
Proof. apply admitted_causal. Qed.
Theorem a100_visibility_sequential_bytes : forall initial trace sources,
  admitted_visibility a100_visibility_contract initial trace sources -> no_unordered_conflict trace ->
  sequential_byte_visibility initial trace.
Proof. apply target_visibility_sequential_bytes. Qed.
Theorem a100_visibility_has_witness : forall initial trace,
  sequential_byte_visibility initial trace ->
  exists sources, admitted_visibility a100_visibility_contract initial trace sources.
Proof. apply target_visibility_has_witness. Qed.
