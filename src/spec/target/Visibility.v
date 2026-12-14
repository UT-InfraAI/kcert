(** * Portable visibility laws over independently supplied target traces
    The relation is a specification parameter. Device conformance is an external
    premise; no target execution is defined by running the source evaluator. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Trace Ordering ReadFrom.

Record visibility_contract := {
  admitted_visibility : byte_memory -> list machine_event -> read_sources -> Prop;
  admitted_causal : forall initial trace sources,
    admitted_visibility initial trace sources -> causal_visibility initial trace sources;
  sequential_witness_admitted : forall initial trace,
    sequential_byte_visibility initial trace ->
    admitted_visibility initial trace (sequential_sources trace);
}.

Theorem target_visibility_latest_byte : forall contract initial trace sources i r byte value j written,
  admitted_visibility contract initial trace sources -> no_unordered_conflict trace ->
  nth_error trace i = Some (MemoryEvent r) -> event_mode r = ReadAccess ->
  (byte < storage_bytes (event_width r))%nat -> nth_error (event_bytes r) byte = Some value ->
  latest_write_before trace i r byte j written -> value=written.
Proof. intros. eapply causal_visibility_latest_byte; eauto using admitted_causal. Qed.
Theorem target_visibility_initial_byte : forall contract initial trace sources i r byte value,
  admitted_visibility contract initial trace sources -> no_unordered_conflict trace ->
  nth_error trace i = Some (MemoryEvent r) -> event_mode r = ReadAccess ->
  (byte < storage_bytes (event_width r))%nat -> nth_error (event_bytes r) byte = Some value ->
  (forall j written, (j < i)%nat -> ~ writes_byte trace j r byte written) ->
  initial_read_byte initial r byte = Some value.
Proof. intros. eapply causal_visibility_initial_byte; eauto using admitted_causal. Qed.
Theorem target_visibility_sequential_bytes : forall contract initial trace sources,
  admitted_visibility contract initial trace sources -> no_unordered_conflict trace ->
  sequential_byte_visibility initial trace.
Proof. intros. eapply causal_visibility_sequential_bytes; eauto using admitted_causal. Qed.
Theorem target_visibility_has_witness : forall contract initial trace,
  sequential_byte_visibility initial trace -> exists sources, admitted_visibility contract initial trace sources.
Proof. intros. exists (sequential_sources trace). apply sequential_witness_admitted. assumption. Qed.

(** The external device trace relation is supplied separately from the source
    semantics. This premise does not assert compiler or launch refinement. *)
Definition visibility_conforms (contract : visibility_contract)
    (device_behaviour : byte_memory -> list machine_event -> Prop) : Prop :=
  forall initial trace, device_behaviour initial trace ->
    exists sources, admitted_visibility contract initial trace sources.
Theorem conforming_target_sequential_bytes : forall contract device_behaviour initial trace,
  visibility_conforms contract device_behaviour -> device_behaviour initial trace ->
  no_unordered_conflict trace -> sequential_byte_visibility initial trace.
Proof.
  intros contract device_behaviour initial trace Hconforms Hdevice Hsafe.
  destruct (Hconforms _ _ Hdevice) as [sources Hsources].
  eapply target_visibility_sequential_bytes; eauto.
Qed.

(** A stricter specification demonstrates that the shared proofs do not require
    equality of the target's admitted relation with the causal relation. *)
Definition sequential_visibility_contract : visibility_contract.
Proof.
  refine {| admitted_visibility := fun initial trace sources =>
    sequential_byte_visibility initial trace /\ sources=sequential_sources trace |}.
  - intros initial trace sources [H E]. subst sources. apply sequential_visibility_causal. exact H.
  - intros. auto.
Defined.
Theorem sequential_contract_is_causal : forall initial trace sources,
  admitted_visibility sequential_visibility_contract initial trace sources -> causal_visibility initial trace sources.
Proof. apply admitted_causal. Qed.
