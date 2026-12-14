(** * Physical byte conflicts and synchronization order, including rejected races *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.profiles.a100_v0 Require Import Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref Interleaving Barrier AccessEvents Trace Ordering StableReads MemoryEquivalence.
From Kcert.Test.ir Require Import BarrierRegression TraceRegression.
Import ListNotations BarrierRegression TraceRegression.
Open Scope Z_scope.
Open Scope string_scope.

Definition event (mode : access_mode) (ctx : access_context) (id : nat) (domain : memory_domain)
    (base offset : Z) (width : storage_width) :=
  {| event_owner:=ctx;event_mode:=mode;event_allocation:=id;event_domain:=domain;
     event_base:=base;event_offset:=offset;event_width:=width;
     event_value:=Bits (storage_type width) 0;event_bytes:=repeat 0 (storage_bytes width) |}.
Definition write0 := event WriteAccess (owner 0) 9 GlobalDomain 0 0 Store32.
Definition write1 := event WriteAccess (owner 1) 9 GlobalDomain 0 0 Store32.
Definition read1 := event ReadAccess (owner 1) 9 GlobalDomain 0 0 Store32.
Definition publication := {| publication_block:=0;publication_occurrence:={| occurrence_site:=7;occurrence_loops:=[];occurrence_generation:=0 |};
  publication_participants:=[owner 0;owner 1] |}.
Definition check_run body schedule := bind_execution (traced_complete body participants schedule)
  (fun '(_,events) => Returned (check_no_unordered_conflict events)).

Example faithful_shared_communication_has_no_unordered_conflict :
  check_run communicate communicate_schedule = Returned true.
Proof. vm_compute. reflexivity. Qed.

Example repeated_barriers_keep_order : check_run loop_program loop_schedule = Returned true.
Proof. vm_compute. reflexivity. Qed.
Example nested_barriers_keep_order : check_run nested_loops nested_schedule = Returned true.
Proof. vm_compute. reflexivity. Qed.
Example faithful_conflicting_writes_are_rejected : check_run conflict (pairs 2) = Returned false.
Proof. vm_compute. reflexivity. Qed.
Definition checked_run body schedule := bind_execution
  (initialize_barriers settings a100_barrier_capabilities body participants memory) (execute_ordered_trace schedule).
Example ordered_execution_accepts_shared_communication :
  bind_execution (checked_run communicate communicate_schedule) (fun _ => Returned true) = Returned true.
Proof. vm_compute. reflexivity. Qed.
Example ordered_execution_rejects_an_actual_race :
  checked_run conflict (pairs 2) = Unsupported "unordered byte conflict".
Proof. vm_compute. reflexivity. Qed.
Example ordered_execution_does_not_turn_incomplete_schedules_into_deadlock :
  checked_run communicate [] = Exhausted.
Proof. vm_compute. reflexivity. Qed.
Example different_threads_conflicting_writes_without_barrier_are_rejected :
  check_no_unordered_conflict [MemoryEvent write0;MemoryEvent write1] = false.
Proof. reflexivity. Qed.
Example same_thread_conflicting_writes_have_program_order :
  check_no_unordered_conflict [MemoryEvent write0;MemoryEvent write0] = true.
Proof. reflexivity. Qed.
Example read_write_race_is_rejected :
  check_no_unordered_conflict [MemoryEvent write0;MemoryEvent read1] = false.
Proof. reflexivity. Qed.
Example write_read_race_is_rejected :
  check_no_unordered_conflict [MemoryEvent read1;MemoryEvent write0] = false.
Proof. reflexivity. Qed.
Example read_read_overlap_is_allowed :
  check_no_unordered_conflict [MemoryEvent read1;MemoryEvent read1] = true.
Proof. reflexivity. Qed.
Example adjacent_byte_ranges_do_not_conflict :
  byte_conflictb write0 (event WriteAccess (owner 1) 9 GlobalDomain 0 4 Store32) = false.
Proof. reflexivity. Qed.
Example partial_aliases_do_conflict :
  byte_conflictb write0 (event ReadAccess (owner 1) 9 GlobalDomain 0 2 Store16) = true.
Proof. reflexivity. Qed.
Example different_allocation_ids_cannot_hide_physical_overlap :
  byte_conflictb write0 (event ReadAccess (owner 1) 99 GlobalDomain 0 0 Store32) = true.
Proof. reflexivity. Qed.
Example allocation_bases_are_part_of_conflict_checks :
  byte_conflictb write0 (event ReadAccess (owner 1) 99 GlobalDomain 16 0 Store32) = false.
Proof. reflexivity. Qed.
Example different_workgroup_namespaces_are_disjoint :
  byte_conflictb (event WriteAccess (owner 0) 8 (WorkgroupDomain 0) 0 0 Store32)
    (event ReadAccess {| context_block:=1;context_thread:=0 |} 8 (WorkgroupDomain 1) 0 0 Store32) = false.
Proof. reflexivity. Qed.
Example private_thread_namespaces_are_disjoint :
  byte_conflictb (event WriteAccess (owner 0) 8 (PrivateDomain 0 0) 0 0 Store32)
    (event ReadAccess (owner 1) 8 (PrivateDomain 0 1) 0 0 Store32) = false.
Proof. reflexivity. Qed.
Example memory_domains_are_not_one_address_space :
  byte_conflictb write0 (event ReadAccess (owner 1) 8 (WorkgroupDomain 0) 0 0 Store32) = false.
Proof. reflexivity. Qed.
Example completed_publication_orders_conflicting_block_accesses :
  check_no_unordered_conflict [MemoryEvent write0;PublicationEvent publication;MemoryEvent read1] = true.
Proof. reflexivity. Qed.
Example publication_after_both_accesses_cannot_fix_a_race :
  check_no_unordered_conflict [MemoryEvent write0;MemoryEvent read1;PublicationEvent publication] = false.
Proof. reflexivity. Qed.
Example publication_before_both_accesses_cannot_fix_a_race :
  check_no_unordered_conflict [PublicationEvent publication;MemoryEvent write0;MemoryEvent read1] = false.
Proof. reflexivity. Qed.
Definition missing_thread := {| publication_block:=0;publication_occurrence:=publication_occurrence publication;publication_participants:=[owner 0] |}.
Example missing_participant_cannot_supply_order :
  check_no_unordered_conflict [MemoryEvent write0;PublicationEvent missing_thread;MemoryEvent read1] = false.
Proof. reflexivity. Qed.
Definition other_block := {| context_block:=1;context_thread:=0 |}.
Definition foreign_read := event ReadAccess other_block 9 GlobalDomain 0 0 Store32.
Definition malformed_publication := {| publication_block:=0;publication_occurrence:=publication_occurrence publication;publication_participants:=[owner 0;other_block] |}.
Example a_publication_cannot_order_different_blocks :
  check_no_unordered_conflict [MemoryEvent write0;PublicationEvent malformed_publication;MemoryEvent foreign_read] = false.
Proof. reflexivity. Qed.
Example cross_block_race_is_rejected :
  check_no_unordered_conflict [MemoryEvent write0;MemoryEvent foreign_read] = false.
Proof. reflexivity. Qed.
Example checker_derives_the_logical_order :
  happens_before [MemoryEvent write0;PublicationEvent publication;MemoryEvent read1] 0 2.
Proof.
  eapply check_no_unordered_conflict_sound; [reflexivity|lia|reflexivity|reflexivity|].
  apply byte_conflictb_spec. reflexivity.
Qed.
Example cross_block_order_is_impossible_even_with_a_malformed_publication :
  ~ happens_before [MemoryEvent write0;PublicationEvent malformed_publication;MemoryEvent foreign_read] 0 2.
Proof. eapply different_blocks_not_ordered; [reflexivity|reflexivity|discriminate]. Qed.
Example same_thread_order_is_strict : ~ happens_before [MemoryEvent write0] 0 0.
Proof. apply happens_before_irreflexive. Qed.

Definition initialized_memory : byte_memory := replace_allocation memory 9 (with_cells (object GlobalDomain) (fun _ => Some 0)).
Definition initial_read := traced_memref_load Index64 cfg (owner 1) initialized_memory (view 9 GlobalDomain) [Bits Index 1].
Definition unrelated_write := traced_memref_store Index64 cfg (owner 0) initialized_memory (view 9 GlobalDomain) [Bits Index 0] (Bits (Integer W32) 42).
Example actual_read_value_is_stable_across_a_disjoint_write :
  forall value r after w, initial_read = Returned (value,r) -> unrelated_write = Returned (after,w) ->
  event_valid Index64 cfg after r /\ read_event_effect Index64 cfg after r.
Proof.
  intros value r after w Hr Hw.
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Hr) as [Hrv [Hre _]].
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Hw) as [Hwv [Hwe _]].
  eapply nonconflicting_write_preserves_read; eauto.
  vm_compute in Hr,Hw. inversion Hr; inversion Hw; subst.
  intros H. apply (proj2 (byte_conflictb_spec _ _)) in H. discriminate.
Qed.
Example stable_read_keeps_the_actual_decoded_value :
  bind_execution unrelated_write (fun '(after,_) =>
    eval_memref_load Index64 cfg (owner 1) after (view 9 GlobalDomain) [Bits Index 1]) = Returned (Bits (Integer W32) 0).
Proof. vm_compute. reflexivity. Qed.

Definition event_at index value := bind_execution
  (traced_memref_store Index64 cfg (owner 0) initialized_memory (view 9 GlobalDomain) [Bits Index index] (Bits (Integer W32) value))
  (fun '(_,e) => Returned e).
Example actual_disjoint_writes_commute_in_one_allocation :
  forall after w other f,
  traced_memref_store Index64 cfg (owner 0) initialized_memory (view 9 GlobalDomain) [Bits Index 0] (Bits (Integer W32) 42) = Returned (after,w) ->
  traced_memref_store Index64 cfg (owner 1) initialized_memory (view 9 GlobalDomain) [Bits Index 1] (Bits (Integer W32) 43) = Returned (other,f) ->
  byte_memory_equiv (apply_event_write (apply_event_write initialized_memory w) f)
    (apply_event_write (apply_event_write initialized_memory f) w).
Proof.
  intros after w other f Hw Hf.
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Hw) as [Hwv [Hwe _]].
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Hf) as [Hfv [Hfe _]].
  eapply nonconflicting_writes_commute; [exact Hwv|exact Hfv|exact (proj1 Hwe)|exact (proj1 Hfe)|].
  vm_compute in Hw,Hf. inversion Hw; inversion Hf; subst.
  intros H. apply (proj2 (byte_conflictb_spec _ _)) in H. discriminate.
Qed.
Definition observed_bytes (m : byte_memory) := match m 9%nat with
  | None => [] | Some a => map (allocation_cells a) [0;1;2;3;4;5;6;7] end.
Example commuting_writes_keep_both_actual_values :
  bind_execution (event_at 0 42) (fun w => bind_execution (event_at 1 43) (fun f =>
    Returned (observed_bytes (apply_event_write (apply_event_write initialized_memory w) f),
      observed_bytes (apply_event_write (apply_event_write initialized_memory f) w)))) =
    Returned ([Some 42;Some 0;Some 0;Some 0;Some 43;Some 0;Some 0;Some 0],
      [Some 42;Some 0;Some 0;Some 0;Some 43;Some 0;Some 0;Some 0]).
Proof. vm_compute. reflexivity. Qed.
Example a_changed_byte_breaks_memory_equivalence : ~ byte_memory_equiv memory initialized_memory.
Proof.
  intros H. specialize (H 9%nat). cbn in H. destruct H as [_ Hcells]. specialize (Hcells 0). discriminate.
Qed.
Definition moved_allocation := replace_allocation initialized_memory 9
  {| allocation_domain:=GlobalDomain;allocation_base:=16;allocation_size:=16;allocation_live:=true;
     allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _ => Some 0 |}.
Example equal_bytes_with_different_addresses_are_not_equivalent : ~ byte_memory_equiv initialized_memory moved_allocation.
Proof. intros H. specialize (H 9%nat). cbn in H. destruct H as [Hheader _]. discriminate. Qed.
Definition alternate_memory := replace_allocation memory 9 (with_cells (object GlobalDomain)
  (fun address => if (address <? 8)%Z then Some 0 else Some 0)).
Example different_cell_functions_can_have_the_same_observations : byte_memory_equiv initialized_memory alternate_memory.
Proof.
  intros id. unfold initialized_memory,alternate_memory,replace_allocation.
  destruct (Nat.eqb id 9); [|destruct (memory id); auto using allocation_equiv_refl].
  split; [reflexivity|]. intros address. cbn. destruct (address <? 8)%Z; reflexivity.
Qed.
Example equivalent_memory_has_equal_load_outcomes :
  eval_byte_load Index64 cfg (owner 1) initialized_memory 9 4 Store32 =
  eval_byte_load Index64 cfg (owner 1) alternate_memory 9 4 Store32.
Proof. apply eval_byte_load_equiv. apply different_cell_functions_can_have_the_same_observations. Qed.

Definition readonly_allocation := replace_allocation initialized_memory 9
  {| allocation_domain:=GlobalDomain;allocation_base:=0;allocation_size:=16;allocation_live:=true;
     allocation_readable:=true;allocation_writable:=false;allocation_cells:=fun _ => Some 0 |}.
Example equal_bytes_with_different_permissions_are_not_equivalent : ~ byte_memory_equiv initialized_memory readonly_allocation.
Proof. intros H. specialize (H 9%nat). cbn in H. destruct H as [Hheader _]. discriminate. Qed.
