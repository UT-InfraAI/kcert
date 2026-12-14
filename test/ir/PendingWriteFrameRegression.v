(** Delayed publications discharge in either physical thread order. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext ThreadStep Barrier Interleaving AccessEvents Trace Ordering
 MemoryEquivalence AddressBinding OperationalMemory OperationalCommutation.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredReadWriteFramesRegression CollectiveInferredReadFramesRegression CoarsenedPhaseProgramRegression.
From Kcert.Analyses Require Import execution.PendingWriteFrame.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module C:=CollectiveInferredReadFramesRegression.
Module P:=CoarsenedPhaseProgramRegression.
Definition left_event:=access_event F.fusion_owner WriteAccess 1(F.fusion_allocation(WorkgroupDomain 0)1)0 Store32(Bits(Integer W32)28)[28;0;0;0].
Definition right_event:=I.io_scratch_event.
Definition pending_pair:=[left_event;right_event].
Definition write_left memory:=traced_runtime_memref_store Index64 F.fusion_config F.fusion_owner memory
 (MemrefBinding(F.fusion_view 1 WorkgroupSpace))[Bits Index 0](ScalarBinding(Bits(Integer W32)28)).
Definition write_right memory:=traced_runtime_memref_store Index64 F.fusion_config F.fusion_owner memory
 (MemrefBinding(F.fusion_view 1 WorkgroupSpace))[Bits Index 1](ScalarBinding(Bits(Integer W32)31)).
Definition stored_memory initial(result:execution_outcome(byte_memory*byte_access_event)):=match result with Returned(memory,_)=>memory|_=>initial end.
Definition left_memory:=stored_memory I.io_owned_memory(write_left I.io_owned_memory).
Definition pair_memory:=stored_memory left_memory(write_right left_memory).
Definition right_memory:=stored_memory I.io_owned_memory(write_right I.io_owned_memory).
Definition reversed_memory:=stored_memory right_memory(write_left right_memory).
Lemma actual_left_event:reference_event_step Index64 F.fusion_config I.io_owned_memory(MemoryEvent left_event)left_memory.
Proof.
 assert(Write:write_left I.io_owned_memory=Returned(left_memory,left_event))by(vm_compute;reflexivity).
 destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Write)as[Valid[Effect Rest]];eapply ReferenceWrite;[exact Valid|exact Effect].
Qed.
Lemma actual_right_event:reference_event_step Index64 F.fusion_config I.io_owned_memory(MemoryEvent right_event)right_memory.
Proof.
 assert(Write:write_right I.io_owned_memory=Returned(right_memory,right_event))by(vm_compute;reflexivity).
 destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Write)as[Valid[Effect Rest]];eapply ReferenceWrite;[exact Valid|exact Effect].
Qed.
Lemma actual_right_after_left:reference_event_step Index64 F.fusion_config left_memory(MemoryEvent right_event)pair_memory.
Proof.
 assert(Write:write_right left_memory=Returned(pair_memory,right_event))by(vm_compute;reflexivity).
 destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Write)as[Valid[Effect Rest]];eapply ReferenceWrite;[exact Valid|exact Effect].
Qed.
Lemma actual_left_after_right:reference_event_step Index64 F.fusion_config right_memory(MemoryEvent left_event)reversed_memory.
Proof.
 assert(Write:write_left right_memory=Returned(reversed_memory,left_event))by(vm_compute;reflexivity).
 destruct(traced_runtime_store_faithful _ _ _ _ _ _ _ _ _ Write)as[Valid[Effect Rest]];eapply ReferenceWrite;[exact Valid|exact Effect].
Qed.
Lemma actual_pending_pair:pending_write_frame Index64 F.fusion_config pending_pair I.io_owned_memory pair_memory.
Proof.
 split;[repeat constructor|exists pair_memory;split;[|apply byte_memory_equiv_refl]].
 econstructor;[exact actual_left_event|econstructor;[exact actual_right_after_left|constructor]].
Qed.
Example pending_stores_have_disjoint_byte_ranges:pending_access_independentb[left_event]right_event=true.
Proof. vm_compute;reflexivity. Qed.
Example delayed_pair_retains_all_headers:memory_headers_equal I.io_owned_memory pair_memory.
Proof. eapply pending_write_frame_headers;exact actual_pending_pair. Qed.
Example the_second_store_can_discharge_first:pending_write_frame Index64 F.fusion_config[left_event]right_memory pair_memory.
Proof.
 eapply pending_write_frame_discharge with(prefix:=[left_event])(suffix:=[])(event:=right_event).
 - exact actual_pending_pair.
 - apply pending_access_independentb_spec;exact pending_stores_have_disjoint_byte_ranges.
 - exact actual_right_event.
Qed.
Example completing_the_remaining_store_restores_whole_memory_equivalence:byte_memory_equiv reversed_memory pair_memory.
Proof.
 eapply pending_write_frame_empty with(iw:=Index64)(cfg:=F.fusion_config).
 eapply pending_write_frame_discharge with(prefix:=[])(suffix:=[])(event:=left_event).
 - exact the_second_store_can_discharge_first.
 - intros earlier Member;contradiction.
 - exact actual_left_after_right.
Qed.
Example overlapping_reads_cannot_cross_a_pending_publication:
 pending_access_independentb pending_pair
 (access_event F.fusion_owner ReadAccess 1(F.fusion_allocation(WorkgroupDomain 0)1)0 Store32(Bits(Integer W32)28)[28;0;0;0])=false.
Proof. vm_compute;reflexivity. Qed.
Definition input_event:=access_event F.fusion_owner ReadAccess 0(F.fusion_allocation GlobalDomain 7)0 Store32(Bits(Integer W32)7)[7;0;0;0].
Example input_reads_are_independent_of_all_pending_scratch:pending_access_independentb pending_pair input_event=true.
Proof. vm_compute;reflexivity. Qed.
Definition physical_input_thread:barrier_thread:={|
 collective_thread:={|thread_context:=P.planned_context C.origin_shape 0;
 thread_state:=ThreadRunning ReturnExit[](RegionDo(LoadInstruction 80 0[2]%nat)(RegionEnd ReturnExit[]))I.io_environment FinishThread|};
 collective_generation:=0;collective_wait:=None|}.
Definition ahead_input_step:=step_collective_thread C.origin_settings a100_barrier_capabilities physical_input_thread pair_memory.
Definition ahead_input_thread:=match ahead_input_step with Returned(thread,_)=>thread|_=>physical_input_thread end.
Example actual_later_phase_load_completes:
 ahead_input_step=Returned(ahead_input_thread,pair_memory).
Proof. vm_compute;reflexivity. Qed.
Example later_phase_load_replays_with_identical_control_and_observation:exists after,
 step_collective_thread C.origin_settings a100_barrier_capabilities physical_input_thread I.io_owned_memory=Returned(ahead_input_thread,after)/\
 collective_access C.origin_settings physical_input_thread I.io_owned_memory=Returned(Some input_event)/\
 pending_write_frame Index64 F.fusion_config pending_pair after pair_memory.
Proof.
 eapply pending_write_frame_collective_replay.
 - exact actual_pending_pair.
 - exact actual_later_phase_load_completes.
 - vm_compute;reflexivity.
 - intros earlier event Member Equal;injection Equal as <-.
   apply(proj1(pending_access_independentb_spec _ _)input_reads_are_independent_of_all_pending_scratch);exact Member.
Qed.
