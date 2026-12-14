(** * Scratch freshness, owned namespaces, actual stores, and retirement framing *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents AddressBinding Trace FiniteMemory StaticScratch.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression.
Import ListNotations BarrierRegression TraceRegression.
Open Scope Z_scope.
Definition reserve id owner abstract native size : scratch_reservation :=
  {|scratch_identity:=id;scratch_owner_id:=owner;scratch_abstract_base:=abstract;
    scratch_virtual_base:=native;scratch_byte_size:=size|}.
Definition caller := [{|entry_identity:=9;entry_allocation:=object GlobalDomain;entry_virtual_base:=4096|}].
Definition shared := reserve 8 (BlockScratch 0) 0 0 16.
Definition local := reserve 10 (ThreadScratch 0 1) 0 0 16.
Definition scratch := [shared;local].
Definition entered := listed_memory (extended_entries caller scratch).
Example fresh_owned_reservations_are_accepted : check_scratch_extension cfg caller scratch=true.
Proof. vm_compute. reflexivity. Qed.
Example the_supplied_global_caller_is_preserved : entered 9%nat=Some (object GlobalDomain).
Proof. reflexivity. Qed.
Example scratch_starts_with_no_initialized_byte : option_map (fun allocation => allocation_cells allocation 0) (entered 8%nat)=Some None.
Proof. reflexivity. Qed.
Example a_scratch_identity_cannot_equal_a_caller_identity :
  check_scratch_extension cfg caller [reserve 9 (BlockScratch 0) 0 0 16]=false.
Proof. vm_compute. reflexivity. Qed.
Example duplicate_scratch_identities_are_rejected : check_scratch_extension cfg caller [shared;shared]=false.
Proof. vm_compute. reflexivity. Qed.
Example different_identities_cannot_hide_overlap_within_one_block :
  check_scratch_extension cfg caller [shared;reserve 11 (BlockScratch 0) 0 64 16]=false.
Proof. vm_compute. reflexivity. Qed.
Example different_blocks_can_use_equal_numeric_ranges :
  check_scratch_extension cfg caller [shared;reserve 11 (BlockScratch 1) 0 0 16]=true.
Proof. vm_compute. reflexivity. Qed.
Example different_threads_can_use_equal_private_ranges :
  check_scratch_extension cfg caller [local;reserve 11 (ThreadScratch 0 0) 0 0 16]=true.
Proof. vm_compute. reflexivity. Qed.
Example a_negative_scratch_size_is_rejected : check_scratch_extension cfg caller [reserve 8 (BlockScratch 0) 0 0 (-1)]=false.
Proof. vm_compute. reflexivity. Qed.
Example an_unrepresentable_scratch_range_is_rejected :
  check_scratch_extension cfg caller [reserve 8 (BlockScratch 0) 0 (2^64-8) 16]=false.
Proof. vm_compute. reflexivity. Qed.
Example an_incompatible_native_alignment_is_rejected : check_scratch_extension cfg caller [reserve 8 (BlockScratch 0) 0 1 16]=false.
Proof. vm_compute. reflexivity. Qed.
Example zero_size_scratch_does_not_supply_readable_bytes :
  check_scratch_extension cfg caller [reserve 8 (BlockScratch 0) 0 0 0]=true /\
  bind_execution (eval_byte_load Index64 cfg (owner 0)
    (listed_memory (extended_entries caller [reserve 8 (BlockScratch 0) 0 0 0])) 8 0 Store8)
    (fun _ => Returned true)<>Returned true.
Proof. vm_compute. split;[reflexivity|discriminate]. Qed.
Definition written := eval_memref_store Index64 cfg (owner 0) entered (view 8 (WorkgroupDomain 0))
  [Bits Index 0] (Bits (Integer W32) 42).
Example an_uninitialized_scratch_load_fails :
  eval_memref_load Index64 cfg (owner 0) entered (view 8 (WorkgroupDomain 0)) [Bits Index 0]<>
    Returned (Bits (Integer W32) 0).
Proof. vm_compute. discriminate. Qed.
Example an_owner_can_store_then_load_its_scratch :
  bind_execution written (fun next => eval_memref_load Index64 cfg (owner 0) next
    (view 8 (WorkgroupDomain 0)) [Bits Index 0])=Returned (Bits (Integer W32) 42).
Proof. vm_compute. reflexivity. Qed.
Example another_block_cannot_write_the_scratch :
  eval_memref_store Index64 cfg {|context_block:=1;context_thread:=0|} entered (view 8 (WorkgroupDomain 0))
    [Bits Index 0] (Bits (Integer W32) 42)=Undefined "invalid byte write".
Proof. vm_compute. reflexivity. Qed.
Example another_thread_cannot_write_private_scratch :
  eval_memref_store Index64 cfg (owner 0) entered (view 10 (PrivateDomain 0 1))
    [Bits Index 0] (Bits (Integer W32) 42)=Undefined "invalid byte write".
Proof. vm_compute. reflexivity. Qed.
Example retirement_ends_both_owned_lifetimes :
  map (fun id => option_map allocation_live (retire_scratch entered scratch id)) [8;10]%nat=[Some false;Some false].
Proof. vm_compute. reflexivity. Qed.
Example retirement_keeps_the_caller_allocation_live :
  option_map allocation_live (retire_scratch entered scratch 9%nat)=Some true.
Proof. reflexivity. Qed.
Example retirement_prevents_a_later_initialized_load :
  bind_execution written (fun next => eval_memref_load Index64 cfg (owner 0) (retire_scratch next scratch)
    (view 8 (WorkgroupDomain 0)) [Bits Index 0])=Undefined "invalid byte read".
Proof. vm_compute. reflexivity. Qed.
Example every_checked_reservation_is_fresh : forall reservation,
  In reservation scratch -> ~ In (scratch_identity reservation) (map entry_identity caller).
Proof. intros. eapply checked_scratch_fresh with (cfg:=cfg) (reservations:=scratch);[vm_compute;reflexivity|exact H]. Qed.
Example successful_traces_preserve_scratch_lifetime : forall events next,
  reference_trace Index64 cfg entered events next -> exists allocation,
    next 8%nat=Some allocation /\ allocation_live allocation=true /\ allocation_domain allocation=WorkgroupDomain 0 /\
    allocation_base allocation=0 /\ allocation_size allocation=16.
Proof.
  intros. eapply checked_scratch_live_through_trace with (iw:=Index64) (cfg:=cfg) (reservation:=shared) (caller:=caller) (reservations:=scratch);
    [vm_compute;reflexivity|left;reflexivity|exact H].
Qed.
Example every_retirement_frames_every_caller_entry : forall memory entry,
  In entry caller -> retire_scratch memory scratch (entry_identity entry)=memory (entry_identity entry).
Proof. intros. eapply scratch_retirement_frames_caller with (cfg:=cfg) (caller:=caller);[vm_compute;reflexivity|exact H]. Qed.
