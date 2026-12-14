(** Actual two-store source loop prefix and caller-memory projection checks.
    The universal frames use shared proved laws after executing real stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeStructured RuntimeMemory ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory MemoryEquivalence Memref TypedStorage AccessEvents LaunchContext Trace.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import halfdot.SerialOutputFoldSourceFocus memory.NumericalOutputStore.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Test.ir Require Import ParallelOutputProvenanceRegression.
From Kcert.Domains.halfdot Require Import SourceEntryMemoryChain.
From Kcert.Analyses Require Import correspondence.ActualFloatingStoreFrames.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
From Kcert.Test.ir Require Import TraceFramesRegression.
From Kcert.Analyses Require Import correspondence.ActualOutputEventValues.
From Kcert.Domains.halfdot Require Import ActualCompletedMemoryFrames.
From Kcert.Domains.halfdot Require Import ActualSourcePrefixMemoryFrames.
Import ListNotations.
Open Scope Z_scope.
Definition coupling_second:=trace_half_store 15360 3 trace_first_memory.
Definition coupling_second_memory:=match coupling_second with Returned(memory,_)=>memory|_=>trace_first_memory end.
Definition coupling_second_event:=match coupling_second with Returned(_,event)=>event|_=>trace_first_event end.
Example actual_coupling_second_store_executes:
 coupling_second=Returned(coupling_second_memory,coupling_second_event).
Proof. vm_compute;reflexivity. Qed.
Lemma actual_coupling_first_untraced_store:
 eval_runtime_memref_store Index64 a100_byte_memory_config(execution_access_context output_context)trace_owned_memory
 (FloatingMemrefBinding Binary16 output_view)[Bits Index 9](FloatingBinding(FloatBits Binary16 32768))=Returned trace_first_memory.
Proof.
 unfold eval_runtime_memref_store;change(bind_execution trace_first(fun '(memory,_)=>Returned memory)=Returned trace_first_memory).
 rewrite(proj1 executed_source_store16_writes_negative_zero);reflexivity.
Qed.
Lemma actual_coupling_second_untraced_store:
 eval_runtime_memref_store Index64 a100_byte_memory_config(execution_access_context output_context)trace_first_memory
 (FloatingMemrefBinding Binary16 output_view)[Bits Index 3](FloatingBinding(FloatBits Binary16 15360))=Returned coupling_second_memory.
Proof.
 unfold eval_runtime_memref_store;change(bind_execution coupling_second(fun '(memory,_)=>Returned memory)=Returned coupling_second_memory).
 rewrite actual_coupling_second_store_executes;reflexivity.
Qed.
Definition coupling_source_body:runtime_loop_body:=fun index _ memory=>
 bind_execution(eval_runtime_memref_store Index64 a100_byte_memory_config(execution_access_context output_context)memory
 (FloatingMemrefBinding Binary16 output_view)[Bits Index(if Z.eqb index 0 then 9 else 3)]
 (FloatingBinding(FloatBits Binary16(if Z.eqb index 0 then 32768 else 15360))))(fun after=>Returned([],after)).
Definition coupling_source_entry0:source_loop_entry:=
 {|source_entry_index:=0;source_entry_before:=trace_owned_memory;source_entry_after:=trace_first_memory|}.
Definition coupling_source_entry1:source_loop_entry:=
 {|source_entry_index:=1;source_entry_before:=trace_first_memory;source_entry_after:=coupling_second_memory|}.
Definition coupling_source_entries:=[coupling_source_entry0;coupling_source_entry1].
Example actual_two_store_loop_memory_trace:
 empty_source_loop_trace Index64 coupling_source_body 0 2 trace_owned_memory coupling_source_entries coupling_second_memory.
Proof.
 unfold coupling_source_entries,coupling_source_entry0,coupling_source_entry1.
 constructor;[lia|vm_compute;reflexivity|unfold coupling_source_body;cbn[Z.eqb];rewrite actual_coupling_first_untraced_store;reflexivity|].
 constructor;[lia|vm_compute;reflexivity|unfold coupling_source_body;cbn[Z.eqb];rewrite actual_coupling_second_untraced_store;reflexivity|].
 constructor;lia.
Qed.
Theorem actual_two_store_entries_have_shared_frames:
 Forall(source_entry_headers_frame[trace_slot9;trace_slot3])coupling_source_entries.
Proof.
 constructor;[|constructor;[|constructor]];unfold source_entry_headers_frame;cbn[source_entry_before source_entry_after].
 - destruct(actual_floating_store_headers_frame Index64 a100_byte_memory_config(execution_access_context output_context)
   trace_owned_memory Binary16 output_view[Bits Index 9]32768 trace_first_memory 18
   ltac:(vm_compute;split;congruence)ltac:(vm_compute;reflexivity)actual_coupling_first_untraced_store)as[Headers Frame].
   split;[exact Headers|]. eapply memory_framing_slots_mono with(small:=[trace_slot9]);[intros slot[Same|[]];subst;left;reflexivity|exact Frame].
 - destruct(actual_floating_store_headers_frame Index64 a100_byte_memory_config(execution_access_context output_context)
   trace_first_memory Binary16 output_view[Bits Index 3]15360 coupling_second_memory 6
   ltac:(vm_compute;split;congruence)ltac:(vm_compute;reflexivity)actual_coupling_second_untraced_store)as[Headers Frame].
   split;[exact Headers|]. eapply memory_framing_slots_mono with(small:=[trace_slot3]);[intros slot[Same|[]];subst;right;left;reflexivity|exact Frame].
Qed.
Example shared_prefix_theorem_derives_second_entry_input_frame:
 memory_headers_equiv trace_owned_memory(source_entry_before coupling_source_entry1)/\
 memory_framing[trace_slot9;trace_slot3]trace_owned_memory(source_entry_before coupling_source_entry1).
Proof.
 exact(actual_empty_source_loop_before_selected_headers_frame Index64 coupling_source_body 0 2 trace_owned_memory
 coupling_source_entries coupling_second_memory[trace_slot9;trace_slot3]coupling_source_entry1 actual_two_store_loop_memory_trace
 actual_two_store_entries_have_shared_frames ltac:(right;left;reflexivity)).
Qed.
Example selected_source_prefix_contains_first_store_and_keeps_unwritten_bytes:
 floating_slot_value LittleEndian(source_entry_before coupling_source_entry1)trace_slot9=Some 32768/\
 output_cell(source_entry_before coupling_source_entry1)4%nat 16=None.
Proof. vm_compute;split;reflexivity. Qed.
Example caller_projection_of_exact_initial_caller_is_pointwise_exact:
 forall id,owned_caller_projection[output_entry](listed_memory[output_entry])id=listed_memory[output_entry]id.
Proof. apply original_caller_projection_listed_identity. Qed.
Example observed_original_output_identity_is_derived_from_headers:
 caller_identityb[output_entry](output_allocation trace_slot9)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_scratch_write_has_exact_caller_projection:
 forall id,owned_caller_projection[output_entry]trace_scratch_memory id=
 owned_caller_projection[output_entry]trace_first_memory id.
Proof.
 intros id;unfold owned_caller_projection;cbn[existsb entry_identity output_entry].
 rewrite Bool.orb_false_r;destruct(Nat.eqb id 4)eqn:Listed;[|reflexivity].
 apply Nat.eqb_eq in Listed;subst id.
 eapply write_event_frame_other.
 - exact(proj1(proj2(traced_memref_store_faithful _ _ _ _ _ _ _ _ _(proj1 executed_scratch_write_is_workgroup)))).
 - vm_compute;discriminate.
Qed.
Example actual_scratch_changes_have_equivalent_caller_finals:
 byte_memory_equiv(owned_caller_projection[output_entry]trace_first_memory)
 (owned_caller_projection[output_entry]trace_scratch_memory).
Proof.
 intros id;rewrite actual_scratch_write_has_exact_caller_projection.
 destruct(owned_caller_projection[output_entry]trace_first_memory id);[apply allocation_equiv_refl|exact I].
Qed.
Example exact_caller_confluence_transport_preserves_negative_zero:
 floating_slot_value LittleEndian(owned_caller_projection[output_entry]trace_scratch_memory)trace_slot9=Some 32768.
Proof.
 rewrite <-(floating_slot_value_byte_equiv LittleEndian _ _ trace_slot9 actual_scratch_changes_have_equivalent_caller_finals).
 vm_compute;reflexivity.
Qed.
