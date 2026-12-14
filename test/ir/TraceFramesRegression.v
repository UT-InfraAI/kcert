(** Executed source Store16 writes interleaved with scratch transport and a
    distinct output store. Caller output may already contain initialized data. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory Memref TypedStorage Trace AccessEvents ThreadStep LaunchContext.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Test.ir Require Import ParallelOutputProvenanceRegression.
From Kcert.Analyses Require Import correspondence.CallerProjectionTraceFrames.
From Kcert.Analyses Require Import correspondence.ActualOutputEventValues.
Import ListNotations.
Open Scope Z_scope.
Definition trace_scratch_entry:allocation_entry:=
 {|entry_identity:=5%nat;entry_allocation:={|allocation_domain:=WorkgroupDomain 9;allocation_base:=0;allocation_size:=16;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|};entry_virtual_base:=0|}.
Definition trace_owned_memory:=listed_memory[output_entry;trace_scratch_entry].
Definition trace_scratch_view:memref_descriptor:=
 {|view_allocation:=5%nat;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[4];view_strides:=[1]|}.
Definition trace_half_store raw index memory:=traced_runtime_memref_store Index64 a100_byte_memory_config
 (execution_access_context output_context)memory(FloatingMemrefBinding Binary16 output_view)[Bits Index index](FloatingBinding(FloatBits Binary16 raw)).
Definition trace_first:=trace_half_store 32768 9 trace_owned_memory.
Definition trace_first_memory:=match trace_first with Returned(memory,_)=>memory|_=>trace_owned_memory end.
Definition trace_first_event:=match trace_first with Returned(_,event)=>event|_=>access_event(execution_access_context output_context)WriteAccess 4(entry_allocation output_entry)18 Store16(Bits(Integer W16)32768)[0;128]end.
Definition trace_scratch:=traced_memref_store Index64 a100_byte_memory_config(execution_access_context output_context)
 trace_first_memory trace_scratch_view[Bits Index 2](Bits(Integer W32)1065353216).
Definition trace_scratch_memory:=match trace_scratch with Returned(memory,_)=>memory|_=>trace_first_memory end.
Definition trace_scratch_event:=match trace_scratch with Returned(_,event)=>event|_=>trace_first_event end.
Definition trace_last:=trace_half_store 15360 3 trace_scratch_memory.
Definition trace_last_memory:=match trace_last with Returned(memory,_)=>memory|_=>trace_scratch_memory end.
Definition trace_last_event:=match trace_last with Returned(_,event)=>event|_=>trace_first_event end.
Definition trace_events:=[MemoryEvent trace_first_event;MemoryEvent trace_scratch_event;MemoryEvent trace_last_event].
Definition trace_slot9:={|output_format:=Binary16;output_allocation:=4%nat;output_offset:=18|}.
Definition trace_slot3:={|output_format:=Binary16;output_allocation:=4%nat;output_offset:=6|}.
Example executed_source_store16_writes_negative_zero:
 trace_first=Returned(trace_first_memory,trace_first_event)/\event_value trace_first_event=Bits(Integer W16)32768.
Proof. vm_compute;split;reflexivity. Qed.
Example executed_scratch_write_is_workgroup:
 trace_scratch=Returned(trace_scratch_memory,trace_scratch_event)/\event_domain trace_scratch_event=WorkgroupDomain 9.
Proof. vm_compute;split;reflexivity. Qed.
Example executed_later_output_store_has_a_different_slot:
 trace_last=Returned(trace_last_memory,trace_last_event)/\event_offset trace_last_event=6.
Proof. vm_compute;split;reflexivity. Qed.
Example actual_three_step_reference_trace:
 reference_trace Index64 a100_byte_memory_config trace_owned_memory trace_events trace_last_memory.
Proof.
 unfold trace_events;econstructor.
 - apply ReferenceWrite;exact(proj1(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _(proj1 executed_source_store16_writes_negative_zero)))||exact(proj1(proj2(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _(proj1 executed_source_store16_writes_negative_zero)))).
 - econstructor.
   + apply ReferenceWrite;exact(proj1(traced_memref_store_faithful _ _ _ _ _ _ _ _ _(proj1 executed_scratch_write_is_workgroup)))||exact(proj1(proj2(traced_memref_store_faithful _ _ _ _ _ _ _ _ _(proj1 executed_scratch_write_is_workgroup)))).
   + econstructor.
     * apply ReferenceWrite;exact(proj1(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _(proj1 executed_later_output_store_has_a_different_slot)))||exact(proj1(proj2(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _(proj1 executed_later_output_store_has_a_different_slot)))).
     * constructor.
Qed.
Example actual_interleaved_events_cover_only_original_output_slots:
 Forall(machine_event_output_coverage[trace_slot9;trace_slot3])trace_events.
Proof.
 repeat constructor;unfold machine_event_output_coverage,global_write_output_coverage;intros Mode Global.
 - exists trace_slot9;split;[left;reflexivity|vm_compute;repeat split;reflexivity].
 - vm_compute in Global;discriminate.
 - exists trace_slot3;split;[right;left;reflexivity|vm_compute;repeat split;reflexivity].
Qed.
Example actual_interleaved_scratch_and_other_output_preserve_negative_zero:
 floating_slot_value LittleEndian(owned_caller_projection[output_entry]trace_last_memory)trace_slot9=Some 32768.
Proof. vm_compute;reflexivity. Qed.
Example actual_unwritten_output_remains_uninitialized:
 output_cell trace_last_memory 4%nat 16=None/\output_cell trace_last_memory 4%nat 20=None.
Proof. vm_compute;split;reflexivity. Qed.
Example actual_scratch_does_not_escape_caller_projection:
 owned_caller_projection[output_entry]trace_last_memory 5%nat=None.
Proof. vm_compute;reflexivity. Qed.
Definition trace_preinitialized_output:allocation_entry:=
 {|entry_identity:=4%nat;entry_allocation:=with_cells(entry_allocation output_entry)(fun _=>Some 99);entry_virtual_base:=20480|}.
Definition trace_preinitialized_memory:=listed_memory[trace_preinitialized_output;trace_scratch_entry].
Example actual_preinitialized_output_preserves_unwritten_cells:
 match trace_half_store 32256 9 trace_preinitialized_memory with
 |Returned(memory,_)=>floating_slot_value LittleEndian memory trace_slot9=Some 32256/\output_cell memory 4%nat 16=Some 99/\output_cell memory 4%nat 20=Some 99
 |_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example actual_nan_payload_is_preserved_by_output_transport:
 match trace_half_store 32273 9 trace_preinitialized_memory with
 |Returned(memory,_)=>floating_slot_value LittleEndian memory trace_slot9=Some 32273|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example actual_infinity_is_preserved_by_output_transport:
 match trace_half_store 31744 9 trace_owned_memory with
 |Returned(memory,_)=>floating_slot_value LittleEndian memory trace_slot9=Some 31744|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example actual_initial_original_caller_allocation_is_global:
 caller_global_memory[output_entry]trace_owned_memory.
Proof.
 intros id allocation Listed Present;unfold caller_identityb in Listed;cbn[existsb]in Listed;
 rewrite Bool.orb_false_r in Listed;apply Nat.eqb_eq in Listed;subst id.
 vm_compute in Present;inversion Present;reflexivity.
Qed.
Example generic_theorem_derives_actual_caller_headers_and_frame:
 memory_headers_equiv(owned_caller_projection[output_entry]trace_owned_memory)(owned_caller_projection[output_entry]trace_last_memory)/\
 memory_framing[trace_slot9;trace_slot3](owned_caller_projection[output_entry]trace_owned_memory)(owned_caller_projection[output_entry]trace_last_memory).
Proof. eapply actual_reference_trace_caller_projection_headers_and_frame;[exact actual_initial_original_caller_allocation_is_global|exact actual_three_step_reference_trace|exact actual_interleaved_events_cover_only_original_output_slots]. Qed.
Example actual_later_writes_are_disjoint_from_source_slot9:
 Forall(machine_event_disjoint_floating_slot trace_slot9)[MemoryEvent trace_scratch_event;MemoryEvent trace_last_event].
Proof.
 constructor.
 - unfold machine_event_disjoint_floating_slot,event_disjoint_floating_slot;intros _;left;vm_compute;discriminate.
 - constructor;[|constructor].
   unfold machine_event_disjoint_floating_slot,event_disjoint_floating_slot;intros _;right;left;vm_compute;congruence.
Qed.
