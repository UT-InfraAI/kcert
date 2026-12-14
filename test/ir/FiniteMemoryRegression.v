(** * Complete finite caller tables, canonical mappings, and trace admission *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents AddressBinding Ordering Trace TraceAdmission FiniteMemory.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression AddressBindingRegression VisibilityRegression.
Import ListNotations BarrierRegression TraceRegression AddressBindingRegression VisibilityRegression.
Open Scope Z_scope.
Definition entry id allocation base : allocation_entry :=
  {|entry_identity:=id;entry_allocation:=allocation;entry_virtual_base:=base|}.
Definition caller := [entry 8 (object (WorkgroupDomain 0)) 0;entry 9 (object GlobalDomain) 4096].
Example listed_fixture_agrees_pointwise_with_existing_memory : forall id,
  listed_memory caller id=memory id.
Proof. intros id. reflexivity. Qed.
Example all_live_fixture_allocations_get_canonical_bindings : listed_bindings caller=bindings.
Proof. reflexivity. Qed.
Example selected_a100_caller_table_is_accepted : check_finite_memory a100_byte_memory_config caller=true.
Proof. vm_compute. reflexivity. Qed.
Example complete_caller_coverage_is_derived_without_a_separate_premise :
  bindings_cover (listed_memory caller) (listed_bindings caller).
Proof. apply listed_memory_bindings_cover. Qed.
Example an_unused_live_caller_allocation_still_gets_a_binding :
  lookup_mapping 8 (listed_bindings caller)=Some (bind 8 0).
Proof. reflexivity. Qed.
Example an_unknown_allocation_is_absent : listed_memory caller 99%nat=None.
Proof. reflexivity. Qed.
Example the_empty_table_is_valid : check_finite_memory a100_byte_memory_config []=true.
Proof. reflexivity. Qed.
Example an_empty_trace_does_not_hide_an_invalid_caller :
  check_finite_trace Index64 cfg [entry 9 (object GlobalDomain) 4096;entry 9 (object GlobalDomain) 8192] []=false.
Proof. vm_compute. reflexivity. Qed.
Example equal_duplicate_entries_are_rejected :
  check_finite_memory cfg [entry 9 (object GlobalDomain) 4096;entry 9 (object GlobalDomain) 4096]=false.
Proof. vm_compute. reflexivity. Qed.
Example distinct_identities_cannot_hide_physical_overlap :
  check_finite_memory cfg [entry 9 (object GlobalDomain) 4096;entry 10 (object GlobalDomain) 8192]=false.
Proof. vm_compute. reflexivity. Qed.
Definition adjacent := {|allocation_domain:=GlobalDomain;allocation_base:=16;allocation_size:=16;
  allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _ => None|}.
Example adjacent_ranges_are_allowed :
  check_finite_memory cfg [entry 9 (object GlobalDomain) 4096;entry 10 adjacent 4112]=true.
Proof. vm_compute. reflexivity. Qed.
Example native_overlap_is_rejected_with_disjoint_abstract_ranges :
  check_finite_memory cfg [entry 9 (object GlobalDomain) 4096;entry 10 adjacent 4104]=false.
Proof. vm_compute. reflexivity. Qed.
Example mapping_alignment_is_checked_even_with_an_empty_trace :
  check_finite_trace Index64 cfg [entry 9 (object GlobalDomain) 4097] []=false.
Proof. vm_compute. reflexivity. Qed.
Example a_mapping_that_exceeds_pointer_capacity_is_rejected :
  check_finite_memory cfg [entry 9 (object GlobalDomain) (2^64-8)]=false.
Proof. vm_compute. reflexivity. Qed.
Example the_exact_pointer_range_end_is_allowed :
  check_finite_memory cfg [entry 9 (object GlobalDomain) (2^64-16)]=true.
Proof. vm_compute. reflexivity. Qed.
Definition dead_entry := entry 11 {|allocation_domain:=GlobalDomain;allocation_base:=0;allocation_size:=16;
  allocation_live:=false;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _ => Some 0|} 4096.
Example dead_entries_remain_in_logical_memory :
  option_map allocation_live (listed_memory [dead_entry] 11%nat)=Some false.
Proof. reflexivity. Qed.
Example dead_entries_have_no_native_mapping : listed_bindings [dead_entry]=[].
Proof. reflexivity. Qed.
Example live_entries_can_reuse_a_dead_range :
  check_finite_memory cfg [dead_entry;entry 9 (object GlobalDomain) 4096]=true.
Proof. vm_compute. reflexivity. Qed.
Example dead_entries_do_not_allow_duplicate_identities :
  check_finite_memory cfg [dead_entry;dead_entry]=false.
Proof. vm_compute. reflexivity. Qed.
Example owned_namespaces_can_use_equal_numeric_addresses :
  check_finite_memory cfg [entry 8 (object (WorkgroupDomain 0)) 0;
    entry 9 (object (WorkgroupDomain 1)) 0;entry 10 (object (PrivateDomain 0 0)) 0;
    entry 11 (object (PrivateDomain 0 1)) 0]=true.
Proof. vm_compute. reflexivity. Qed.
Example actual_block_communication_is_accepted_with_complete_caller_coverage :
  check_finite_trace Index64 cfg caller communication_events=true.
Proof. vm_compute. reflexivity. Qed.
Example successful_reference_traces_have_checked_caller_admission : forall trace next,
  reference_trace Index64 cfg (listed_memory caller) trace next ->
  check_no_unordered_conflict trace=true -> check_finite_trace Index64 cfg caller trace=true.
Proof. intros. eapply finite_reference_trace_admission; [vm_compute;reflexivity|eassumption|eassumption]. Qed.
Example ordinary_descriptor_aliases_share_one_allocation_entry :
  bind_execution (traced_memref_store Index64 cfg (owner 0) (listed_memory caller)
    (view 9 GlobalDomain) [Bits Index 0] (Bits (Integer W32) 287454020))
    (fun '(after,w) => bind_execution (traced_memref_load Index64 cfg (owner 1) after half_view [Bits Index 1])
      (fun '(_,r) => Returned (option_map (fun address => address+2) (native_event_address (listed_bindings caller) w),
        native_event_address (listed_bindings caller) r)))=Returned (Some 4098,Some 4098).
Proof. vm_compute. reflexivity. Qed.
Example successful_stores_preserve_caller_bindings :
  bind_execution (traced_memref_store Index64 cfg (owner 0) (listed_memory caller)
    (view 9 GlobalDomain) [Bits Index 0] (Bits (Integer W32) 42))
    (fun '(after,_) => Returned (check_canonical_bindings cfg after (listed_bindings caller)))=Returned true.
Proof. vm_compute. reflexivity. Qed.
