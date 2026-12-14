(** * Actual collective actions preserve initialized bytes and fixed headers.
    This applies to the fixed owned memory after its allocations are created. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality AccessEvents Trace Barrier OperationalCommutation Progress.
Theorem actual_write_effect_initialized_extension : forall cfg memory final event,
 write_event_effect cfg memory final event -> memory_initialized_extension memory final.
Proof.
 intros cfg memory final event [Mode [allocation [bits [Lookup [Value [Bytes Written]]]]]];subst final.
 intros other;destruct(Nat.eq_dec other(event_allocation event))as[Same|Other].
 - subst other;rewrite Lookup,replace_allocation_same;split;[reflexivity|].
   apply write_bytes_initialized_extension;rewrite Bytes;apply encode_integer_valid.
 - rewrite replace_allocation_other by exact Other;destruct(memory other);[|exact I].
   split;[reflexivity|intros address Initialized;exact Initialized].
Qed.
Theorem actual_reference_event_initialized_extension : forall iw cfg memory event final,
 reference_event_step iw cfg memory event final -> memory_initialized_extension memory final.
Proof. intros;destruct H;try apply memory_initialized_extension_refl;eapply actual_write_effect_initialized_extension;exact H0. Qed.
Theorem actual_reference_trace_initialized_extension : forall iw cfg memory events final,
 reference_trace iw cfg memory events final -> memory_initialized_extension memory final.
Proof.
 intros iw cfg memory events final Actual;induction Actual;[apply memory_initialized_extension_refl|].
 eapply memory_initialized_extension_trans;[eapply actual_reference_event_initialized_extension;exact H|exact IHActual].
Qed.
Theorem actual_traced_action_initialized_extension : forall action state next events,
 traced_action action state=Returned(next,events) -> memory_initialized_extension(collective_memory state)(collective_memory next).
Proof. intros;eapply actual_reference_trace_initialized_extension;eapply traced_action_reference_memory;exact H. Qed.
Theorem actual_collective_run_initialized_extension : forall schedule initial final events,
 run_trace schedule initial=Returned(final,events) -> memory_initialized_extension(collective_memory initial)(collective_memory final).
Proof. intros;eapply actual_reference_trace_initialized_extension;eapply run_trace_reference_memory;exact H. Qed.
Theorem actual_collective_reachable_initialized_extension : forall initial state,
 reachable_collective initial state -> memory_initialized_extension(collective_memory initial)(collective_memory state).
Proof.
 intros initial state Reach;induction Reach;[apply memory_initialized_extension_refl|].
 eapply memory_initialized_extension_trans;[exact IHReach|eapply actual_traced_action_initialized_extension;exact H].
Qed.
