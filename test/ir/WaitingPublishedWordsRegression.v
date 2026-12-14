(** Same-block other-lane writes and actual capacity waiting/release examples. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents LaunchContext ThreadStep Interleaving Barrier Trace Progress.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout Barrier.
From Kcert.Analyses Require Import publication.BlockWordPublication collective.BlockPoolConflicts collective.BlockPoolOrdering collective.SingleBarrierCollective publication.OwnedPublicationValueFrames publication.WaitingPublishedWords.
From Kcert.Test.ir Require Import CheckedBooleanCollectiveRegression.
Import ListNotations.
Definition two_lane_allocation:byte_allocation:={|allocation_domain:=WorkgroupDomain 0;allocation_base:=4096;allocation_size:=8;allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>Some 1|}.
Definition two_lane_memory:byte_memory:=fun id=>if Nat.eqb id 10 then Some two_lane_allocation else None.
Definition two_lane_view:memref_descriptor:={|view_allocation:=10;view_element:=Store32;view_space:=WorkgroupSpace;view_offset:=0;view_extents:=[2];view_strides:=[1]|}.
Definition actual_other_lane_store:=traced_memref_store Index64 a100_byte_memory_config{|context_block:=0;context_thread:=1|}two_lane_memory two_lane_view[Bits Index 1](Bits(Integer W32)123).
Example same_block_other_lane_store_completes:match actual_other_lane_store with Returned _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example first_lane_contains_original_exact_bits:initialized_word a100_byte_memory_config two_lane_memory 10 0 16843009.
Proof. exists two_lane_allocation;split;[reflexivity|vm_compute;reflexivity]. Qed.
Example shared_other_owner_adapter_preserves_exact_first_lane:forall final event,actual_other_lane_store=Returned(final,event)->initialized_word a100_byte_memory_config final 10 0 16843009.
Proof.
 intros final event Store;destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Store)as[Valid[Effect Rest]].
 change(initialized_word a100_byte_memory_config final 10(4*Z.of_N 0)16843009).
 eapply owned_other_write_preserves_exact_published_word with(memory:=two_lane_memory)(final:=final)(owner:={|context_block:=0;context_thread:=0|})(allocation:=two_lane_allocation)(inputs:=[])(output:=99%nat)(slot:=fun n=>Z.of_N n)(seen:=[]).
 - reflexivity.
 - reflexivity.
 - exact Valid.
 - revert Store;vm_compute;intros Store;inversion Store;right;repeat split;reflexivity.
 - exact Effect.
 - revert Store;vm_compute;intros Store;inversion Store;intro Same;inversion Same.
 - exact first_lane_contains_original_exact_bits.
Qed.
Example same_owner_store_replaces_first_lane_bits:match traced_memref_store Index64 a100_byte_memory_config{|context_block:=0;context_thread:=0|}two_lane_memory two_lane_view[Bits Index 0](Bits(Integer W32)123)with
 |Returned(memory,_)=>eval_memref_load Index64 a100_byte_memory_config{|context_block:=0;context_thread:=0|}memory two_lane_view[Bits Index 0]|_=>Exhausted end=Returned(Bits(Integer W32)123).
Proof. vm_compute;reflexivity. Qed.
Definition first_capacity_lane_wait:=bind_execution eight_initialized(run_trace(repeat(AdvanceThread 0)6)).
Example first_capacity_lane_reaches_actual_wait:match first_capacity_lane_wait with Returned(state,_)=>match nth_error(collective_threads state)0 with Some thread=>match collective_wait thread with Some _=>true|None=>false end|None=>false end|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example already_waiting_lane_cannot_advance:match bind_execution first_capacity_lane_wait(fun '(state,_)=>traced_action(AdvanceThread 0)state)with Blocked _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition remaining_capacity_schedule:=flat_map(fun lane=>repeat(AdvanceThread lane)6)(seq 1 7)++[ReleaseBlock 0]++map AdvanceThread(seq 0 8).
Definition capacity_suffix:=bind_execution first_capacity_lane_wait(fun '(state,_)=>run_trace remaining_capacity_schedule state).
Example later_capacity_lanes_and_release_keep_exact_zero_partial:match capacity_suffix with Returned(state,_)=>eight_load(collective_memory state)(FloatingMemrefBinding Binary32 eight_partial)0|_=>Exhausted end=Returned(FloatingBinding(FloatBits Binary32 0)).
Proof. vm_compute;reflexivity. Qed.
Example later_capacity_lanes_and_release_keep_exact_true_flag:match capacity_suffix with Returned(state,_)=>eight_load(collective_memory state)(MemrefBinding eight_flag)0|_=>Exhausted end=Returned(ScalarBinding(Bits(Integer W32)1)).
Proof. vm_compute;reflexivity. Qed.
Example full_capacity_suffix_finishes:match capacity_suffix with Returned(state,_)=>collective_finishedb state|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example full_capacity_suffix_has_one_complete_release:match capacity_suffix with Returned(state,_)=>map(fun p=>length(publication_participants p))(collective_publications state)|_=>[]end=[8%nat].
Proof. vm_compute;reflexivity. Qed.
