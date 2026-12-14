(** * Combined byte-trace checks retain invocation and publication obligations *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AccessEvents Barrier Trace Ordering AddressBinding ReadFrom ReferenceVisibility TraceValues TraceAdmission.
From Kcert.Spec.target Require Import Visibility.
From Kcert.Spec.profiles.a100_v0 Require Import Visibility.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression AddressBindingRegression OrderingRegression VisibilityRegression ReferenceVisibilityRegression TraceValuesRegression.
Import ListNotations BarrierRegression TraceRegression AddressBindingRegression OrderingRegression VisibilityRegression ReferenceVisibilityRegression TraceValuesRegression.
Open Scope Z_scope.
Definition check m trace := check_admissible_trace Index64 cfg m bindings trace.
Example actual_block_communication_passes_all_byte_checks : check memory communication_events = true.
Proof. vm_compute. reflexivity. Qed.
Example actual_mixed_width_execution_passes_all_byte_checks :
  bind_execution mixed_result (fun '(_,trace) => Returned (check memory trace)) = Returned true.
Proof. vm_compute. reflexivity. Qed.
Example ordered_mixed_width_trace_has_an_a100_witness :
  exists sources, admitted_visibility a100_visibility_contract initial mixed_trace sources.
Proof. eapply checked_trace_target_witness with (iw:=Index64) (cfg:=cfg) (mappings:=bindings). vm_compute. reflexivity. Qed.
Example every_checked_access_has_a_safe_native_address : forall trace i e,
  check initial trace=true -> nth_error trace i=Some (MemoryEvent e) -> exists address,
    native_event_address bindings e=Some address /\ 0 <= address < address_capacity cfg (event_domain e) /\
    address+Z.of_nat (storage_bytes (event_width e)) <= address_capacity cfg (event_domain e) /\
    address mod config_alignment cfg (event_width e)=0.
Proof. intros. eapply checked_native_access_bounds; eauto. Qed.
Definition altered e id domain base offset owner bytes : byte_access_event :=
  {| event_owner:=owner;event_mode:=event_mode e;event_allocation:=id;event_domain:=domain;event_base:=base;
     event_offset:=offset;event_width:=event_width e;event_value:=event_value e;event_bytes:=bytes |}.
Example unknown_access_allocations_are_rejected :
  check_access_event Index64 cfg initial (altered zero_read 99 GlobalDomain 0 0 (owner 0) [0]) = false.
Proof. vm_compute. reflexivity. Qed.
Example a_forged_allocation_base_is_rejected :
  check_access_event Index64 cfg initial (altered zero_read 9 GlobalDomain 8 0 (owner 0) [0]) = false.
Proof. vm_compute. reflexivity. Qed.
Example a_forged_memory_domain_is_rejected :
  check_access_event Index64 cfg initial (altered zero_read 9 (WorkgroupDomain 0) 0 0 (owner 0) [0]) = false.
Proof. vm_compute. reflexivity. Qed.
Example an_access_past_the_allocation_end_is_rejected :
  check_access_event Index64 cfg initial (altered zero_read 9 GlobalDomain 0 16 (owner 0) [0]) = false.
Proof. vm_compute. reflexivity. Qed.
Example a_misaligned_wide_access_is_rejected :
  check_access_event Index64 cfg initial (altered mixed_read 9 GlobalDomain 0 1 (owner 0) [1;9;3;4]) = false.
Proof. vm_compute. reflexivity. Qed.
Definition dead : byte_memory := replace_allocation initial 9 {| allocation_domain:=GlobalDomain;allocation_base:=0;
  allocation_size:=16;allocation_live:=false;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _ => Some 0 |}.
Example dead_allocation_accesses_are_rejected : check_access_event Index64 cfg dead zero_read = false.
Proof. vm_compute. reflexivity. Qed.
Definition readonly : byte_memory := replace_allocation initial 9 {| allocation_domain:=GlobalDomain;allocation_base:=0;
  allocation_size:=16;allocation_live:=true;allocation_readable:=true;allocation_writable:=false;allocation_cells:=fun _ => Some 0 |}.
Example writes_need_allocation_permission : check_access_event Index64 cfg readonly one_write = false.
Proof. vm_compute. reflexivity. Qed.
Definition shared_zero := altered (observed ReadAccess (owner 0) 0 Store32 [0;0;0;0]) 8 (WorkgroupDomain 0) 0 0 (owner 0) [0;0;0;0].
Example workgroup_memory_excludes_foreign_blocks :
  check_access_event Index64 cfg memory (altered shared_zero 8 (WorkgroupDomain 0) 0 0 {|context_block:=1;context_thread:=0|} [0;0;0;0]) = false.
Proof. vm_compute. reflexivity. Qed.
Example byte_lengths_are_checked : check initial [MemoryEvent short_read] = false.
Proof. vm_compute. reflexivity. Qed.
Example noncanonical_recorded_bytes_are_checked :
  check initial [MemoryEvent (claim (observed ReadAccess (owner 0) 0 Store8 [256]) (Bits (Integer W8) 0))] = false.
Proof. vm_compute. reflexivity. Qed.
Example poison_needs_the_value_consistency_check :
  check_access_event Index64 cfg initial (claim zero_read (Poison (Integer W8))) = true /\
  check initial [MemoryEvent (claim zero_read (Poison (Integer W8)))] = false.
Proof. vm_compute. auto. Qed.
Example false_recorded_values_are_rejected : check initial [MemoryEvent (claim zero_read (Bits (Integer W8) 9))] = false.
Proof. vm_compute. reflexivity. Qed.
Example out_of_range_scalar_values_are_rejected : check initial [MemoryEvent noncanonical_store] = false.
Proof. vm_compute. reflexivity. Qed.
Example uninitialized_reads_are_rejected_by_the_byte_witness : check memory [MemoryEvent shared_zero] = false.
Proof. vm_compute. reflexivity. Qed.
Example future_write_values_are_rejected : check initial future_trace = false.
Proof. vm_compute. reflexivity. Qed.
Example stale_partial_bytes_are_rejected : check initial stale_trace = false.
Proof. vm_compute. reflexivity. Qed.
Definition peer_read := observed ReadAccess (owner 1) 0 Store8 [7].
Example unordered_conflicts_are_rejected : check initial [MemoryEvent one_write;MemoryEvent peer_read] = false.
Proof. vm_compute. reflexivity. Qed.
Example a_missing_native_mapping_is_rejected :
  check_admissible_trace Index64 cfg initial [] [MemoryEvent zero_read] = false.
Proof. vm_compute. reflexivity. Qed.
Example duplicate_native_mappings_are_rejected :
  check_admissible_trace Index64 cfg initial [bind 9 4096;bind 9 8192] [MemoryEvent zero_read] = false.
Proof. vm_compute. reflexivity. Qed.
Definition raw_publication : barrier_publication := {| publication_block:=0;
  publication_occurrence:={| occurrence_site:=999;occurrence_loops:=[];occurrence_generation:=0 |};
  publication_participants:=[owner 0;owner 1] |}.
Example byte_checks_do_not_prove_publication_origins :
  check initial [MemoryEvent one_write;PublicationEvent raw_publication;MemoryEvent peer_read] = true.
Proof. vm_compute. reflexivity. Qed.
Example byte_checks_do_not_prove_launch_owner_coverage :
  check initial [MemoryEvent (observed ReadAccess {|context_block:=99;context_thread:=99|} 0 Store8 [0])] = true.
Proof. vm_compute. reflexivity. Qed.
Example unused_caller_allocations_still_need_a_coverage_premise :
  check_admissible_trace Index64 cfg initial [bind 9 4096] [MemoryEvent zero_read] = true /\
  ~ bindings_cover initial [bind 9 4096].
Proof.
  split; [vm_compute;reflexivity|]. intros H.
  destruct (H 8%nat (object (WorkgroupDomain 0)) eq_refl eq_refl) as [binding [[E|Hnone] Hid]]; [|contradiction].
  subst binding. cbn in Hid. discriminate.
Qed.
