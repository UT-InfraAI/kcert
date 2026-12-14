(** * Canonical mappings preserve ordinary aliases and reject virtual alias admission *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref Barrier AccessEvents Ordering Trace AddressBinding.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression.
Import ListNotations BarrierRegression TraceRegression.
Open Scope Z_scope.

Definition bind (id : nat) (base : Z) := {| mapping_allocation:=id;mapping_virtual_base:=base |}.
Definition bindings := [bind 8 0;bind 9 4096].
Example owned_domains_can_use_equal_virtual_addresses : check_canonical_bindings cfg memory [bind 8 0;bind 9 0] = true.
Proof. vm_compute. reflexivity. Qed.

Example checked_bindings_cover_the_live_caller_memory : bindings_cover memory bindings.
Proof.
  intros id a H _. unfold memory in H.
  destruct (Nat.eqb id 8) eqn:E8; [apply Nat.eqb_eq in E8; subst id; exists (bind 8 0); cbn; auto|].
  destruct (Nat.eqb id 9) eqn:E9; [apply Nat.eqb_eq in E9; subst id; exists (bind 9 4096); cbn; auto|discriminate].
Qed.
Example checked_bindings_derive_allocation_disjointness : allocations_disjoint memory.
Proof.
  eapply canonical_bindings_allocations_disjoint with (cfg:=cfg) (mappings:=bindings).
  - apply check_canonical_bindings_spec. vm_compute. reflexivity.
  - apply checked_bindings_cover_the_live_caller_memory.
Qed.
Example actual_stores_keep_checked_bindings_valid :
  bind_execution (trace_written 42) (fun '(after,_) => Returned (check_canonical_bindings cfg after bindings)) = Returned true.
Proof. vm_compute. reflexivity. Qed.
Example actual_collective_communication_keeps_checked_bindings_valid :
  bind_execution (traced_complete communicate participants communicate_schedule)
    (fun '(next,_) => Returned (check_canonical_bindings cfg (collective_memory next) bindings)) = Returned true.
Proof. vm_compute. reflexivity. Qed.
Example canonical_mappings_are_checked : check_canonical_bindings cfg memory bindings = true.
Proof. vm_compute. reflexivity. Qed.
Example duplicate_mappings_for_an_allocation_are_rejected :
  check_canonical_bindings cfg memory [bind 8 0;bind 9 4096;bind 9 8192] = false.
Proof. vm_compute. reflexivity. Qed.
Example repeated_equal_mappings_are_rejected :
  check_canonical_bindings cfg memory [bind 9 4096;bind 9 4096] = false.
Proof. vm_compute. reflexivity. Qed.
Example unknown_allocations_are_rejected : check_canonical_bindings cfg memory [bind 10 4096] = false.
Proof. vm_compute. reflexivity. Qed.
Example negative_virtual_addresses_are_rejected : check_canonical_bindings cfg memory [bind 9 (-8)] = false.
Proof. vm_compute. reflexivity. Qed.
Example wrapped_virtual_ranges_are_rejected :
  check_canonical_bindings cfg memory [bind 9 (2^64-8)] = false.
Proof. vm_compute. reflexivity. Qed.
Example an_exact_address_end_is_allowed : check_canonical_bindings cfg memory [bind 9 (2^64-16)] = true.
Proof. vm_compute. reflexivity. Qed.
Example native_alignment_must_match_abstract_alignment : check_canonical_bindings cfg memory [bind 9 4097] = false.
Proof. vm_compute. reflexivity. Qed.
Definition closed_memory := replace_allocation memory 9
  {| allocation_domain:=GlobalDomain;allocation_base:=0;allocation_size:=16;allocation_live:=false;
     allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _ => None |}.
Example dead_allocations_are_rejected : check_canonical_bindings cfg closed_memory [bind 9 4096] = false.
Proof. vm_compute. reflexivity. Qed.
Definition zero_memory := replace_allocation memory 9
  {| allocation_domain:=GlobalDomain;allocation_base:=0;allocation_size:=0;allocation_live:=true;
     allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _ => None |}.
Example a_zero_size_mapping_still_needs_a_representable_pointer :
  check_canonical_bindings cfg zero_memory [bind 9 (2^64)] = false.
Proof. vm_compute. reflexivity. Qed.
Example a_zero_size_mapping_does_not_supply_initialized_bytes : check_canonical_bindings cfg zero_memory [bind 9 0] = true.
Proof. vm_compute. reflexivity. Qed.
Definition globals : byte_memory := fun id =>
  if Nat.eqb id 8 then Some (object GlobalDomain)
  else if Nat.eqb id 9 then Some
    {| allocation_domain:=GlobalDomain;allocation_base:=16;allocation_size:=16;allocation_live:=true;
       allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _ => None |} else None.
Example adjacent_canonical_ranges_are_allowed : check_canonical_bindings cfg globals [bind 8 4096;bind 9 4112] = true.
Proof. vm_compute. reflexivity. Qed.
Example overlapping_virtual_ranges_are_rejected : check_canonical_bindings cfg globals [bind 8 4096;bind 9 4104] = false.
Proof. vm_compute. reflexivity. Qed.
Example different_physical_allocations_cannot_share_a_native_address :
  check_canonical_bindings cfg globals [bind 8 4096;bind 9 4096] = false.
Proof. vm_compute. reflexivity. Qed.
Definition overlapping := replace_allocation globals 9 (object GlobalDomain).
Example different_native_addresses_cannot_hide_overlapping_allocations :
  check_canonical_bindings cfg overlapping [bind 8 4096;bind 9 8192] = false.
Proof. vm_compute. reflexivity. Qed.
Example missing_event_mapping_gives_no_address : native_event_address []
  (access_event (owner 0) WriteAccess 9 (object GlobalDomain) 0 Store32 (Bits (Integer W32) 42) [42;0;0;0]) = None.
Proof. reflexivity. Qed.
Example actual_store_uses_the_canonical_virtual_base :
  bind_execution (traced_memref_store Index64 cfg (owner 0) memory (view 9 GlobalDomain) [Bits Index 1] (Bits (Integer W32) 42))
    (fun '(_,event) => Returned (native_event_address bindings event)) = Returned (Some 4100).
Proof. vm_compute. reflexivity. Qed.
Example actual_load_and_store_aliases_use_the_same_canonical_mapping :
  bind_execution (trace_written 287454020) (fun '(m,w) =>
    bind_execution (traced_memref_load Index64 cfg (owner 1) m half_view [Bits Index 1]) (fun '(_,r) =>
      Returned (option_map (fun address => address+2) (native_event_address bindings w),native_event_address bindings r))) =
  Returned (Some 4098,Some 4098).
Proof. vm_compute. reflexivity. Qed.
